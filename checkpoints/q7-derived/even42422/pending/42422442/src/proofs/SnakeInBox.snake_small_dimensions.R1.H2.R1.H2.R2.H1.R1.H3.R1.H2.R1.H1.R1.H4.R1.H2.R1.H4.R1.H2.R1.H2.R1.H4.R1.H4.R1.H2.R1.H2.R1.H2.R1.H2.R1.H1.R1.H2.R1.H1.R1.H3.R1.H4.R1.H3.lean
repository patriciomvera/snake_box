import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s26882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864780748316999696) (lf 57349) (lf 57349)) (node (lf 104464276209806) (lf 6715398556030482104350) (lf 104464276209806) (lf 104464276209806)) (node (lf 4362592311) (lf 16510779510) (lf 4362592311) (lf 4362592311)) (lf 16443547845)) (node (node (lf 9740205143287027277828) (lf 864780749256523806) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7181017131) (lf 8265105220901695832128) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745223) (lf 1099008065410007120) (lf 57730333745223) (lf 57730333745223)) (lf 1108019665060905138)) (node (node (lf 44531361898509) (lf 8264825971336519286800) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751783057) (lf 1098987169856929800) (lf 106114751783057) (lf 106114751783057)) (lf 1712329) (lf 3522833)) (node (node (lf 118208171532435) (lf 7895981166252251250712) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 17181212708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709622395033) (lf 3424585))) (node (node (node (lf 7158066364012550996100) (lf 774708756306296856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 7896107270340352737310) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581121) (lf 1062957276011003972) (lf 1581121) (lf 1581121)) (lf 16040911015)) (node (node (lf 765696608578928779) (lf 1008900885470511148) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11068532865973856059404) (lf 12348489755) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 110514274869385) (lf 1112522164304265398)) (node (node (lf 1543675923) (lf 7895918111459421437968) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 11812323342) (lf 12282388627) (lf 12282388627)) (lf 1089988771729391762) (lf 3473695)) (node (node (lf 48932092846103) (lf 8265006119719660945432) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974297) (lf 1999024) (lf 101717107974297) (lf 101717107974297)) (lf 6510338135) (lf 3391835))) (node (node (node (lf 11074183301) (lf 1008913529116033048) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 7896071249239915102252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231119024) (lf 140751985311832) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1941613)) (node (node (lf 95117487743109) (lf 1008905283517022260) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 16376004763) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8560262142083443769480) (lf 17248936127)) (node (node (lf 86321931657363) (lf 7896017190651223769104) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 11812372500) (lf 134702591025301) (lf 134702591025301)) (lf 135804250415303) (lf 3457325)) (node (node (lf 828746454143238280) (lf 7379472334386467536924) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 127556503011396) (lf 417835) (lf 417835)) (lf 140752589652176) (lf 3457393))) (node (node (node (lf 10134560903) (lf 864776894858919964) (lf 10134560903) (lf 10134560903)) (node (lf 12416589989) (lf 8265042160611307880494) (lf 12416589989) (lf 12416589989)) (node (lf 12027736542807803314182) (lf 140753864425528) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449976937)) (node (node (lf 9731956875) (lf 963880277192015939) (lf 9731956875) (lf 9731956875)) (node (lf 131403519221903) (lf 127552476479496) (lf 131403519221903) (lf 131403519221903)) (lf 129757137731724) (lf 3416479)) (node (node (lf 47832447000599) (lf 7084252369413516525592) (lf 47832447000599) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 127553416003606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510288983) (lf 3522875)) (node (node (lf 103914386137229) (lf 7896026204447548293148) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 17181573200) (lf 4362575901) (lf 4362575901)) (lf 1925283) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 963849490866397200) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 8264925058224903012382) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 1107982276363206692) (lf 4228309023) (lf 4228309023)) (lf 7047274567)) (node (node (lf 10268778629) (lf 963857187447791646) (lf 10268778629) (lf 10268778629)) (node (lf 11611234443) (lf 10402988040) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 140753864687704) (lf 44535120437257) (lf 44535120437257)) (lf 134706416615604)) (node (node (lf 1225023080250851340) (lf 6641530507245635469328) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12953460881) (lf 8560262102494514708488) (lf 12953460881) (lf 12953460881)) (lf 14027399313) (lf 3408153)) (node (node (lf 118209782145159) (lf 7379481339386699038744) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813337) (lf 130853024677926) (lf 31339772813337) (lf 31339772813337)) (lf 1008925627905540248) (lf 3244369))) (node (node (node (lf 4630585349) (lf 810731499300347928) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 6715398563727063498796) (lf 15369347237) (lf 15369347237)) (node (lf 175926223028284) (lf 1062958375522631750) (lf 175926223028284) (lf 175926223028284)) (lf 1908841)) (node (node (lf 15944059559941) (lf 819750800632234030) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304007577771) (lf 13959913552) (lf 130304007577771) (lf 130304007577771)) (lf 119310502125705) (lf 7047159865)) (node (node (lf 12013707411) (lf 6715389541134645952528) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 118756785979406) (lf 1482805) (lf 1482805)) (lf 186922480205844) (lf 3195173)) (node (node (lf 48932092846089) (lf 6346391615862070296604) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526453) (lf 108863999754296) (lf 12953526453) (lf 12953526453)) (lf 53332690018385) (lf 3408225))) (node (node (node (lf 1105927) (lf 774708756574732316) (lf 1105927) (lf 1105927)) (node (lf 12282290311) (lf 8265105209906579554348) (lf 12282290311) (lf 12282290311)) (node (lf 614467) (lf 134156257722476) (lf 614467) (lf 614467)) (lf 15906726061)) (node (node (lf 11611021453) (lf 963870381587324982) (lf 11611021453) (lf 11611021453)) (node (lf 61026049777679) (lf 78074452492296) (lf 61026049777679) (lf 61026049777679)) (lf 15906513093) (lf 17181819070)) (node (node (lf 99516339658901) (lf 8264961079325340647440) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 127553281785876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 118211661586583) (lf 3506479)) (node (node (lf 972878684850667656) (lf 6715398554930970476572) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548459) (lf 17181474884) (lf 1548459) (lf 1548459)) (lf 106994141370981130044981282) (lf 3375481))) (node (node (node (lf 11208351879) (lf 900827138327379996) (lf 11208351879) (lf 11208351879)) (node (lf 15637881009) (lf 7379562419573154644020) (lf 15637881009) (lf 15637881009)) (node (lf 13490512007) (lf 7969930296323065118788) (lf 13490512007) (lf 13490512007)) (lf 1657385143260479568)) (node (node (lf 96217938927759) (lf 1008923975214694486) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 17180983304) (lf 131403384938639) (lf 131403384938639)) (lf 16040730767) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 6346391613663047041048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730988573316399126) (lf 17181098006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6510288969) (lf 3440961)) (node (node (lf 990895282651873428) (lf 8265006121918684200988) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499765) (lf 16376332376) (lf 499765) (lf 499765)) (lf 1876069) (lf 734170311808974864)))) (node (node (node (node (lf 1204359) (lf 1008885487811190800) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 7896017198347805163550) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 936849889374634040) (lf 12953575583) (lf 12953575583)) (lf 7986798631)) (node (node (lf 13490069641) (lf 810742501865848876) (lf 13490069641) (lf 13490069641)) (node (lf 8633859947400709554314) (lf 936833944040112140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 57730333810761) (lf 7986896951)) (node (node (lf 97316510998665) (lf 7895909104260166680592) (lf 97316510998665) (lf 97316510998665)) (node (lf 3557187603) (lf 101164465455116) (lf 3557187603) (lf 3557187603)) (lf 15101206673) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 7084360455804573614104) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 12349472824) (lf 3825655833) (lf 3825655833)) (lf 1558297153620230170) (lf 3391829))) (node (node (node (lf 4630683653) (lf 819738699561877528) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 6715425585324827770924) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 1044949474571255888) (lf 141300197744817) (lf 141300197744817)) (lf 15638257865)) (node (node (lf 9887652990688889487364) (lf 1008913530592428078) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 15838961772) (lf 103915728511117) (lf 103915728511117)) (lf 128107668906181) (lf 206715166064696)) (node (node (lf 14161436819) (lf 6641611572038928285712) (lf 14161436819) (lf 14161436819)) (node (lf 93089501971846011145191444) (lf 135249460641806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 65426780905495) (lf 3326245)) (node (node (lf 84122774184073) (lf 7084261378811794538524) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 129754720993336) (lf 864792845495992472) (lf 864792845495992472)) (lf 193520556769360) (lf 3514795))) (node (node (node (lf 4764803079) (lf 878297595318222876) (lf 4764803079) (lf 4764803079)) (node (lf 12416508069) (lf 8264952088618760306734) (lf 12416508069) (lf 12416508069)) (node (lf 1728707) (lf 140753998577782) (lf 1728707) (lf 1728707)) (lf 7449960495)) (node (node (lf 11611119757) (lf 900825483422752832) (lf 11611119757) (lf 11611119757)) (node (lf 11142328850567594852366) (lf 7674521149379438624776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 15906513037) (lf 3162371)) (node (node (lf 702645114753925252) (lf 7896107262643771342864) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1499191) (lf 134152230961172) (lf 1499191) (lf 1499191)) (lf 1108004270019068054) (lf 3424565)) (node (node (lf 1286299) (lf 8264925057125391384604) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 16376184902) (lf 1564827) (lf 1564827)) (lf 1876163) (lf 3539321))) (node (node (node (lf 13356032135) (lf 1008895937198424092) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432230564) (lf 8265042163909842763828) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1646665) (lf 7969930297422576746566) (lf 1646665) (lf 1646665)) (lf 202317388120144)) (node (node (lf 10671480971) (lf 5829855753602429288464) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715651726) (lf 7674674271766769500168) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 15973613710) (lf 3227913)) (node (node (lf 118207768879251) (lf 7084261376612771282968) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 1153040261929697302) (lf 135801968418983) (lf 135801968418983)) (lf 5973286937) (lf 3547567)) (node (node (lf 10551816850382935736334) (lf 6420241643651337650206) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 135255500439656) (lf 12953559221) (lf 12953559221)) (lf 6778560549) (lf 702640711203520528)))) (node (node (node (node (lf 1335435) (lf 878287699444989976) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 8264961087021922041886) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564855) (lf 134152768061496) (lf 1564855) (lf 1564855)) (lf 15638257863)) (node (node (lf 5033287691) (lf 900814494413422636) (lf 5033287691) (lf 5033287691)) (node (lf 59926403915789) (lf 10403102742) (lf 59926403915789) (lf 59926403915789)) (lf 99135754527527676485877828) (lf 135805995245751)) (node (node (lf 7674638247921714299016) (lf 6641539514444890226704) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 92487031301390908245950482) (lf 17181016076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 5839151123) (lf 3522845)) (node (node (lf 13745439023113) (lf 7084369463003828371480) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 14496956504) (lf 4362543129) (lf 4362543129)) (lf 14765670554) (lf 3359063))) (node (node (node (lf 13221568645) (lf 900827138058944536) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199943) (lf 7084369473998944649260) (lf 30239724199943) (lf 30239724199943)) (node (lf 869299194305118384) (lf 1044953872617767000) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040960235)) (node (node (lf 95118293049483) (lf 864790088998453300) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 2097179) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 128107668906121) (lf 25502253116)) (node (node (lf 1946361877) (lf 8264925050528321617936) (lf 1946361877) (lf 1946361877)) (node (lf 101716973740181) (lf 140749300678670) (lf 101716973740181) (lf 101716973740181)) (lf 103367511432038939215052822) (lf 3309863)) (node (node (lf 119309428007063) (lf 6420241642551826022428) (lf 119309428007063) (lf 119309428007063)) (node (lf 499739) (lf 17181376568) (lf 499739) (lf 499739)) (lf 141302345441489) (lf 3309923))) (node (node (node (lf 2617434119) (lf 819744752848519196) (lf 2617434119) (lf 2617434119)) (node (lf 11879637129) (lf 7379562416274619760686) (lf 11879637129) (lf 11879637129)) (node (lf 13490495621) (lf 8707836081472738623544) (lf 13490495621) (lf 13490495621)) (lf 1958119)) (node (node (lf 25840603750411) (lf 1008911876090232867) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015240155303) (lf 107761266884616) (lf 105015240155303) (lf 105015240155303)) (lf 15906611341) (lf 3227907)) (node (node (lf 810733705035423876) (lf 6346382606463792283672) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 65424767508503) (lf 101165136543766) (lf 65424767508503) (lf 65424767508503)) (lf 6510288983) (lf 3277113)) (node (node (lf 1286173) (lf 7896017197248293535772) (lf 1286173) (lf 1286173)) (node (lf 855787295240175770) (lf 127557308317776) (lf 855787295240175770) (lf 855787295240175770)) (lf 1892547) (lf 3391869))) (node (node (node (lf 79791760533807327459983364) (lf 810737553727979550) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044936280432214152) (lf 8265042165009354391606) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 40136939708425) (lf 1098997069622476870) (lf 40136939708425) (lf 40136939708425)) (lf 16443662515)) (node (node (lf 11745353871) (lf 6715299469142098378768) (lf 11745353871) (lf 11745353871)) (node (lf 106114751783085) (lf 1098986070345285640) (lf 106114751783085) (lf 106114751783085)) (lf 53331750363153) (lf 3244301)) (node (node (lf 100615582834823) (lf 6420241640352802766872) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 118758262374436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5973286937) (lf 3342661)) (node (node (lf 86441664369572064459407374) (lf 7379472335485979164702) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 17181802604) (lf 12685058205) (lf 12685058205)) (lf 15638241445) (lf 774708755769425936))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864770297789153296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 7084333437505344225310) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 2097396) (lf 4362592303) (lf 4362592303)) (lf 16443547813)) (node (node (lf 9731907719) (lf 864777994370547742) (lf 9731907719) (lf 9731907719)) (node (lf 3154468875) (lf 8265105225299742343240) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964745) (lf 1108019662711341136) (lf 48933166964745) (lf 48933166964745)) (lf 16443654372)) (node (node (lf 44531361898505) (lf 5829873768000938803216) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460909) (lf 7969930263337716285448) (lf 12953460909) (lf 12953460909)) (lf 1843409) (lf 3162391)) (node (node (lf 118209782145171) (lf 8264916047727113371672) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 101166210285606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123159866687688) (lf 3457353))) (node (node (node (lf 872488965) (lf 774702703288090648) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 8265042151815214858270) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 134153573367876) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577781959)) (node (node (lf 1155085) (lf 1008900880973979692) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856010252) (lf 12349300792) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 119311039013063) (lf 7986815065)) (node (node (lf 3422724115) (lf 8264852992934283558928) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 101164599672846) (lf 16308953267) (lf 16308953267)) (lf 5973254165) (lf 3490079)) (node (node (lf 31337759285257) (lf 7896107267041817853976) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526455) (lf 16510222454) (lf 12953526455) (lf 12953526455)) (lf 6510338079) (lf 3440987))) (node (node (node (lf 13221666949) (lf 734173611149213724) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 8265006130714777223212) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620096901296) (lf 1062977067220303976) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 893035)) (node (node (lf 9731940485) (lf 1008905279020490804) (lf 9731940485) (lf 9731940485)) (node (lf 8707709976289488437388) (lf 134152767889464) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8560262142083443753096) (lf 16577847487)) (node (node (lf 99516071190675) (lf 8264952072126085890064) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 101165002326036) (lf 134702322458773) (lf 134702322458773)) (lf 119311441649815) (lf 3359023)) (node (node (lf 972861642219094152) (lf 7895981168451274506268) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11584834534455200006170) (lf 129755526299716) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 140752589619408) (lf 3482023))) (node (node (node (lf 11208302727) (lf 878307490923020316) (lf 11208302727) (lf 11208302727)) (node (lf 11879620745) (lf 8265105211006091182126) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821732469624815622) (lf 7674737355146901635140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449976913)) (node (node (lf 87420906365063) (lf 963880284506996808) (lf 87420906365063) (lf 87420906365063)) (node (lf 96218744414351) (lf 129751499767816) (lf 96218744414351) (lf 96218744414351)) (lf 129757137633420) (lf 3449251)) (node (node (lf 30238650327047) (lf 7379400274593406222360) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855638) (lf 130851950936086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 53332287348761) (lf 3350935)) (node (node (lf 121506572181645) (lf 8264961085922410414108) (lf 121506572181645) (lf 121506572181645)) (node (lf 532541) (lf 127557845188696) (lf 532541) (lf 532541)) (lf 1990851) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 963877532305375248) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 6715425577628246376478) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 140749300858916) (lf 4228243487) (lf 4228243487)) (lf 7047274535)) (node (node (lf 110511187370117) (lf 963877533244899358) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772000427) (lf 936833943771676680) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 140753864851564) (lf 57730333745221) (lf 57730333745221)) (lf 16443539636)) (node (node (lf 1225023080250851336) (lf 6715317483540607893520) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 864788446912544912) (lf 1098997065461727240) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101206673) (lf 3424537)) (node (node (lf 6715326495144419672198) (lf 7895990173451506008088) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655861) (lf 16375922726) (lf 3825655861) (lf 3825655861)) (lf 123159866572952) (lf 3293521))) (node (node (node (lf 1409392645) (lf 810737553325326360) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 7084333445201925619756) (lf 12148056197) (lf 12148056197)) (node (lf 175926223028280) (lf 134153707585606) (lf 175926223028280) (lf 175926223028280)) (lf 860263)) (node (node (lf 24740152582149) (lf 864786796906020910) (lf 24740152582149) (lf 24740152582149)) (node (lf 130303739125901) (lf 14496235547) (lf 130303739125901) (lf 130303739125901)) (lf 128106595147913) (lf 206716105719896)) (node (node (lf 14161191059) (lf 7084324422609508073488) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 127552879132686) (lf 31339638579237) (lf 31339638579237)) (lf 186922882859028) (lf 3227941)) (node (node (lf 10330573028832560988180) (lf 6420178592157042720796) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288703129) (lf 114361557975096) (lf 106115288703129) (lf 106115288703129)) (lf 1585320401457315920) (lf 3440993))) (node (node (node (lf 1006706695) (lf 878296495806578716) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 6715425586424339398702) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 140753327489132) (lf 680003) (lf 680003)) (lf 15906676909)) (node (node (lf 95118293049477) (lf 1008906378532118582) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142112669538808283150) (lf 1098956383530893320) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 14027366541) (lf 16510730430)) (node (node (lf 99516071190661) (lf 7379562399781945344016) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 16375775252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135804116066455) (lf 3309875)) (node (node (lf 972878684850651272) (lf 7084333436405832597532) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548443) (lf 114362497499206) (lf 1548443) (lf 1548443)) (lf 1892581) (lf 3408249))) (node (node (node (lf 13355835527) (lf 963859940924637212) (lf 13355835527) (lf 13355835527)) (node (lf 15637815433) (lf 7896071253637961613364) (lf 15637815433) (lf 15637815433)) (node (lf 118210990497927) (lf 8560226106682844512324) (lf 118210990497927) (lf 118210990497927)) (lf 202317522370664)) (node (node (lf 10671497359) (lf 1008923970718318659) (lf 10671497359) (lf 10671497359)) (node (lf 7010555477762724118670) (lf 972874285662797832) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16040648847) (lf 3383707)) (node (node (lf 84023517546404981246148614) (lf 6420178589958019465240) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 7674674279463350894614) (lf 101717107957927) (lf 101717107957927)) (lf 794713) (lf 3473729)) (node (node (lf 990895282651873420) (lf 7896107269240841109532) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 135254426697816) (lf 4094009373) (lf 4094009373)) (lf 7047258181) (lf 684626312694005776)))) (node (node (node (node (lf 1335431) (lf 1008913528579162128) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 8264952079822667284510) (lf 1466531) (lf 1466531)) (node (lf 1581247) (lf 972878686393663544) (lf 1581247) (lf 1581247)) (lf 6912794663)) (node (node (lf 13490135177) (lf 810742495423397932) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 10403037198) (lf 1417261) (lf 1417261)) (lf 48933703852041) (lf 7986667575)) (node (node (lf 114910844559497) (lf 8264843985735028801552) (lf 114910844559497) (lf 114910844559497)) (node (lf 7717953587) (lf 129751768203276) (lf 7717953587) (lf 7717953587)) (lf 123709085524113) (lf 3440925)) (node (node (lf 7896026205551489900678) (lf 7379508360984463310872) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953542169) (lf 13154779204) (lf 35737953542169) (lf 35737953542169)) (lf 1810643) (lf 3424597))) (node (node (node (lf 4630814725) (lf 864774695634100248) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 7084360466799689891884) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171377) (lf 1062963873080770640) (lf 106115557171377) (lf 106115557171377)) (lf 15638241481)) (node (node (lf 86321394720907) (lf 819754099167117364) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812916909) (lf 1999003) (lf 130304812916909) (lf 130304812916909)) (lf 119310502109321) (lf 3113068)) (node (node (lf 7748434236364146507923) (lf 6715398548333900709904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464596172608782372) (lf 17181032462) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 103367511432038939215151174) (lf 3162407)) (node (node (lf 101715094462613) (lf 7379409283991684235292) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 130854232637496) (lf 516157) (lf 516157)) (lf 123709890961617) (lf 3539297))) (node (node (node (lf 1543626759) (lf 810737553593761820) (lf 1543626759) (lf 1543626759)) (node (lf 11208532105) (lf 7379517380278345973806) (lf 11208532105) (lf 11208532105)) (node (lf 1613893) (lf 7674728341350577111096) (lf 1613893) (lf 1613893)) (lf 7449927727)) (node (node (lf 6346382602072256233604) (lf 900827140743299136) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142328850567594819598) (lf 90169080578056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 15906611397) (lf 3187075)) (node (node (lf 810733705035423890) (lf 8265042144118633463824) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 31339772796967) (lf 1098992668220456980) (lf 31339772796967) (lf 31339772796967)) (lf 1108004270018969750) (lf 3359031)) (node (node (lf 1302683) (lf 6715425576528734748700) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 135253218738246) (lf 1466539) (lf 1466539)) (lf 1876131) (lf 3187075))) (node (node (node (lf 1122313) (lf 1008892084880957468) (lf 1122313) (lf 1122313)) (node (lf 1044931881714614408) (lf 8265105214304626065460) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120453701) (lf 8560226107782356140102) (lf 44535120453701) (lf 44535120453701)) (lf 1990771)) (node (node (lf 11745222795) (lf 6346364587667236257808) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 7305793433487435923464) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15973531790) (lf 3293449)) (node (node (lf 87421443301511) (lf 7379409281792660979736) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418967) (lf 11812503588) (lf 135801968418967) (lf 135801968418967)) (lf 729113) (lf 3178821)) (node (node (lf 10551960965571011592206) (lf 6641602572536254922782) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 17181769832) (lf 12953559213) (lf 12953559213)) (lf 15906709733) (lf 878287698908119056)))) (node (node (node (node (lf 1597579) (lf 734173610880778264) (lf 1597579) (lf 1597579)) (node (lf 10773132750418740527108) (lf 7379562407478526738462) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819226783) (lf 1107986675215024184) (lf 12819226783) (lf 12819226783)) (lf 15638257831)) (node (node (lf 9597722763) (lf 900827139401121836) (lf 9597722763) (lf 9597722763)) (node (lf 11068316684945203691532) (lf 11007123492) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 114912455614661) (lf 16577781975)) (node (node (lf 936845489248256140) (lf 6715326490739862650896) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12282405043) (lf 82472901722126) (lf 12282405043) (lf 12282405043)) (lf 16309215443) (lf 3359007)) (node (node (lf 31337759301653) (lf 8264961083723387158552) (lf 31337759301653) (lf 31337759301653)) (node (lf 11511056563710617616408) (lf 15570698344) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 1843421) (lf 3408215))) (node (node (node (lf 10000375941) (lf 963853888912908312) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 7896026213243641315372) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933595545776) (lf 1071975470382039128) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15906726059)) (node (node (lf 10537246859) (lf 963869287243235380) (lf 10537246859) (lf 10537246859)) (node (lf 8707709976289488486564) (lf 2097307) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769540) (lf 25502253116)) (node (node (lf 3556974613) (lf 6715425569931664982032) (lf 3556974613) (lf 3556974613)) (node (lf 134702322573477) (lf 1098986070747938830) (lf 134702322573477) (lf 134702322573477)) (lf 119311441748167) (lf 3326247)) (node (node (lf 119307280490633) (lf 6641602571436743295004) (lf 119307280490633) (lf 119307280490633)) (node (lf 516147) (lf 108864805060676) (lf 516147) (lf 516147)) (lf 1153045214430691536) (lf 3285391))) (node (node (node (lf 4764917767) (lf 819740898585133084) (lf 4764917767) (lf 4764917767)) (node (lf 15637815463) (lf 7896071250339426730030) (lf 15637815463) (lf 15637815463)) (node (lf 15369543813) (lf 1098997068682952760) (lf 15369543813) (lf 15369543813)) (lf 16040911023)) (node (node (lf 25840603750407) (lf 1008911880586788928) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524477583) (lf 108860778528776) (lf 97318524477583) (lf 97318524477583)) (lf 129757137731780) (lf 3293443)) (node (node (lf 1237015) (lf 6420169582758764707864) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 108861718052886) (lf 30239992635415) (lf 30239992635415)) (lf 729175) (lf 3359035)) (node (node (lf 10478020865789331144716) (lf 8264952078723155656732) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 129756331606096) (lf 1548349) (lf 1548349)) (lf 1892515) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 810734798842003486) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 8265105215404137693238) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1153040265150922822) (lf 48933703852103) (lf 48933703852103)) (lf 16577880275)) (node (node (lf 6420178585566483398790) (lf 7084234350616960499728) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524526737) (lf 7674737322161552801800) (lf 97318524526737) (lf 97318524526737)) (lf 5436416017) (lf 3375377)) (node (node (lf 118207768879239) (lf 6641602569237720039448) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 127554355527716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709622509769) (lf 3162439)) (node (node (lf 855771350710796430) (lf 7895981169550786134046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 16376512622) (lf 12684992669) (lf 12684992669)) (lf 16443613413) (lf 783715955024183312))))) (node (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 7379481342685233922078) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 17181884534) (lf 4362592287) (lf 4362592287)) (lf 15369543845)) (node (node (lf 10268778631) (lf 900806791725080606) (lf 10268778631) (lf 10268778631)) (node (lf 7181033515) (lf 698134917183275016) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 1099008065946878040) (lf 57729259986953) (lf 57729259986953)) (lf 134706416615604)) (node (node (lf 44531361882121) (lf 6346382602065745772560) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879686289) (lf 8560226073697495678984) (lf 11879686289) (lf 11879686289)) (lf 1712273) (lf 3277079)) (node (node (lf 118208171532423) (lf 6641611576436974796824) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515577) (lf 108862791794726) (lf 1515577) (lf 1515577)) (lf 123159866687640) (lf 3162443))) (node (node (node (lf 1409359877) (lf 783715955561054232) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 8265105202209998159902) (lf 12148121765) (lf 12148121765)) (node (lf 1441187619047702584) (lf 140750643134532) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577781927)) (node (node (lf 24740152582155) (lf 1008913530458210348) (lf 24740152582155) (lf 24740152582155)) (node (lf 97318390292645) (lf 13154607172) (lf 97318390292645) (lf 97318390292645)) (lf 128107132035271) (lf 7986815033)) (node (node (lf 3422740499) (lf 6420241635954756255760) (lf 3422740499) (lf 3422740499)) (node (lf 16308920467) (lf 108861181181966) (lf 16308920467) (lf 16308920467)) (lf 186922882973764) (lf 3522847)) (node (node (lf 48929945329673) (lf 8265042148516679974936) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 2097328) (lf 106115288719513) (lf 106115288719513)) (lf 6376054815) (lf 3318163))) (node (node (node (lf 13221798021) (lf 711654507528044572) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 7896107278036934131756) (lf 12282355879) (lf 12282355879)) (node (lf 565315) (lf 1108013063494090856) (lf 565315) (lf 565315)) (lf 893029)) (node (node (lf 95118293082253) (lf 1008913530995081268) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1044949473161969744) (lf 1433647) (lf 1433647)) (lf 1486246156182241290) (lf 17181884654)) (node (node (lf 99516339626131) (lf 7084369458605781860368) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 108861583835156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135804250415255) (lf 3408175)) (node (node (lf 972878684850667668) (lf 8264916049926136627228) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564861) (lf 16376168516) (lf 1564861) (lf 1564861)) (lf 843877) (lf 3539313))) (node (node (node (lf 13355786375) (lf 900809546141335580) (lf 13355786375) (lf 13355786375)) (node (lf 15637815461) (lf 7084369478396991160372) (lf 15637815461) (lf 15637815461)) (node (lf 12027736550504384708614) (lf 8560181070686570725444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7449944145)) (node (node (lf 96216999387271) (lf 1008916274136809539) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384971431) (lf 16375676936) (lf 131403384971431) (lf 131403384971431)) (lf 16040730823) (lf 3482023)) (node (node (lf 47830836371463) (lf 7895909108658213191704) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104703966975552176150) (lf 16375791638) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5973401673) (lf 3375425)) (node (node (lf 846763051944411276) (lf 7379562406379015110684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 129756868477016) (lf 4094074925) (lf 4094074925)) (lf 1990819) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 1008885487810928656) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 7084360459103108497438) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 972874287676063782) (lf 12953575607) (lf 12953575607)) (lf 7449927751)) (node (node (lf 10268844169) (lf 1008893184392585246) (lf 10268844169) (lf 10268844169)) (node (lf 11745452171) (lf 698136016963354636) (lf 11745452171) (lf 11745452171)) (lf 48933166948361) (lf 2023543)) (node (node (lf 79724190736521) (lf 7084252365015470014480) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 1153040260990173192) (lf 1466419) (lf 1466419)) (lf 15101206729) (lf 3490073)) (node (node (lf 7895918115861830975622) (lf 8264925054926368129048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558553) (lf 135251071254566) (lf 35737953558553) (lf 35737953558553)) (lf 778323) (lf 3342673))) (node (node (node (lf 2483134469) (lf 810731500307120152) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 7895990184446622285868) (lf 15369412773) (lf 15369412773)) (node (lf 175926223011896) (lf 140750777352262) (lf 175926223011896) (lf 175926223011896)) (lf 860261)) (node (node (lf 24740957921293) (lf 900827139535339566) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 14496784472) (lf 97318390243469) (lf 97318390243469)) (lf 119311039013061) (lf 206716105719864)) (node (node (lf 12013723795) (lf 7895981161854204739600) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 129751902421006) (lf 29140480991253) (lf 29140480991253)) (lf 1761367) (lf 3260709)) (node (node (lf 10330573028832560988168) (lf 6641539521041959993372) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416622745) (lf 118759604551736) (lf 12416622745) (lf 12416622745)) (lf 193520556818520) (lf 3473761))) (node (node (node (lf 1543577607) (lf 783715955829489692) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 7084360467899201519662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 135256306221174) (lf 1614019) (lf 1614019)) (lf 130307833233580)) (node (node (lf 10537246853) (lf 1008913531129298998) (lf 10537246853) (lf 10537246853)) (node (lf 11142328850567594852390) (lf 81372987424776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 15906611409) (lf 17248821441)) (node (node (lf 99516339626117) (lf 7896071233846752313360) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 135249863294996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108004270019068102) (lf 3375413)) (node (node (lf 237595) (lf 7379481341585722294300) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 118760544075846) (lf 1564851) (lf 1564851)) (lf 1925349) (lf 3424633))) (node (node (node (lf 11208417415) (lf 963856087936163868) (lf 11208417415) (lf 11208417415)) (node (lf 15637880969) (lf 8265006135112823734324) (lf 15637880969) (lf 15637880969)) (node (lf 14430036103) (lf 1098992671441682500) (lf 14430036103) (lf 14430036103)) (lf 202317522370640)) (node (node (lf 11745239183) (lf 1008923977362178134) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 134152230862856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15973613766) (lf 3178761)) (node (node (lf 87421443301523) (lf 6641539518842936737816) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957911) (lf 7969930271034297679894) (lf 101717107957911) (lf 101717107957911)) (lf 6510288921) (lf 3506497)) (node (node (lf 8117414155484147122316) (lf 8265042150715703230492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499757) (lf 17181638744) (lf 499757) (lf 499757)) (lf 7047258149) (lf 878285499884830736)))) (node (node (node (node (lf 1597575) (lf 734172511369134104) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 7379517371482252951582) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1044936280431722552) (lf 12819292335) (lf 12819292335)) (lf 16040927463)) (node (node (lf 7379382255801213173892) (lf 819749701120606252) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 936833944174329870) (lf 24741897609229) (lf 24741897609229)) (lf 57729796874249) (lf 16577880279)) (node (node (lf 792713258540826760) (lf 6346391609265000529936) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691405331) (lf 16375709708) (lf 3691405331) (lf 3691405331)) (lf 1728595) (lf 3473693)) (node (node (lf 7896026205551422750854) (lf 7896017195049270280216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 13288996934) (lf 4362543157) (lf 4362543157)) (lf 1810587) (lf 3473749))) (node (node (node (lf 9463472261) (lf 864780748853870616) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 7896017206044386557996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 134154378674256) (lf 141300197728433) (lf 141300197728433)) (lf 128108541542600)) (node (node (lf 95117487743115) (lf 864790088797028387) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 16509747227) (lf 130304007577741) (lf 130304007577741)) (lf 128107668971721) (lf 25502253116)) (node (node (lf 1220629) (lf 7084333429808762830864) (lf 1220629) (lf 1220629)) (node (lf 11363464596172608782356) (lf 972874286065451022) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 103366625961301253300994070) (lf 3211559)) (node (node (lf 119307280507029) (lf 7895918118056491204636) (lf 119307280507029) (lf 119307280507029)) (node (lf 499763) (lf 16376070200) (lf 499763) (lf 499763)) (lf 141302345474265) (lf 3162467))) (node (node (node (lf 2617368583) (lf 810733699330375708) (lf 2617368583) (lf 2617368583)) (node (lf 15637733541) (lf 7896026214343152943150) (lf 15637733541) (lf 15637733541)) (node (lf 11953940559313576148996) (lf 7969930289725995352120) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1958123)) (node (node (lf 1171471) (lf 963875884313002048) (lf 1171471) (lf 1171471)) (node (lf 97318524510375) (lf 11812274184) (lf 97318524510375) (lf 97318524510375)) (lf 14832672909) (lf 3195139)) (node (node (lf 810731505810817156) (lf 8265105194513416765456) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 91269531746326) (lf 31339772698647) (lf 31339772698647)) (lf 1108003719927611542) (lf 3408183)) (node (node (lf 1269907) (lf 7084360458003596869660) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 17181491270) (lf 1466523) (lf 1466523)) (lf 1925351) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 1008913529384468508) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279761125512) (lf 7379562420672666271798) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933166964805) (lf 1098992671575900230) (lf 48933166964805) (lf 48933166964805)) (lf 16577896691)) (node (node (lf 10671480967) (lf 6420151563962208682000) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 7674728314962298044424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1712209) (lf 3326217)) (node (node (lf 100615985504407) (lf 7895918115857467949080) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 101166076067876) (lf 135802505322663) (lf 135802505322663)) (lf 6510288969) (lf 3195205)) (node (node (lf 10551960982613777399830) (lf 6715389548831227346974) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 16376496236) (lf 12953559197) (lf 12953559197)) (lf 16443580645) (lf 734173610343907344)))) (node (node (node (node (lf 1335443) (lf 711652308504789016) (lf 1335443) (lf 1335443)) (node (lf 10773348927599370608674) (lf 7896071241543333707806) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1564847) (lf 140749837828152) (lf 1564847) (lf 1564847)) (lf 16577847527)) (node (node (lf 11476770955) (lf 963864889196724268) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 11141341222) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 119310502125765) (lf 16577781943)) (node (node (lf 936845489248256136) (lf 7084261372214724771856) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12148170899) (lf 90169483231246) (lf 12148170899) (lf 12148170899)) (lf 14430134419) (lf 3408159)) (node (node (lf 31337759301641) (lf 7379562404179991855128) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 15839133804) (lf 106115288719541) (lf 106115288719541)) (lf 15101304989) (lf 3424599))) (node (node (node (lf 11074117765) (lf 963877532842246168) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 8264961094718503436332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151800) (lf 134154915545176) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040943787)) (node (node (lf 11610988683) (lf 963869282075697204) (lf 11610988683) (lf 11610988683)) (node (lf 8707655931444491223180) (lf 134151425712164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 7969930299079227113608) (lf 17249001711)) (node (node (lf 1946329093) (lf 7084360451406527102992) (lf 1946329093) (lf 1946329093)) (node (lf 101716973625493) (lf 1098992667817803790) (lf 101716973625493) (lf 101716973625493)) (lf 135804250415315) (lf 3375405)) (node (node (lf 119309428007061) (lf 6715389547731715719196) (lf 119309428007061) (lf 119309428007061)) (node (lf 516139) (lf 114362363281476) (lf 516139) (lf 516139)) (lf 123709823844560) (lf 3375473))) (node (node (node (lf 4765048839) (lf 878301993364799516) (lf 4765048839) (lf 4765048839)) (node (lf 15637880999) (lf 8265006131814288850990) (lf 15637880999) (lf 15637880999)) (node (lf 1026930679425286276) (lf 1153040264211398712) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040911023)) (node (node (lf 87420906365067) (lf 1008911876090257472) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221927) (lf 114358336749576) (lf 131403519221927) (lf 131403519221927)) (lf 120960239304844) (lf 3326211)) (node (node (lf 30238650343447) (lf 6641530511643681980440) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258023) (lf 114359276273686) (lf 65424633258023) (lf 65424633258023)) (lf 5973401625) (lf 3391803)) (node (node (lf 1279055281468424212) (lf 7084369465202851627036) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362575925) (lf 16376266832) (lf 4362575925) (lf 4362575925)) (lf 1990891) (lf 3441021))) (node (node (node (lf 9740205143286557491204) (lf 819744752982736926) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154485291) (lf 7896107289032050409536) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 8560262142076933308496) (lf 57729796874311) (lf 57729796874311)) (lf 16577880243)) (node (node (lf 1187857) (lf 7379382255796850196496) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 7969885227341442498568) (lf 12953460911) (lf 12953460911)) (lf 6510223377) (lf 3408145)) (node (node (lf 118209782161559) (lf 7084324427007554584600) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 16375906340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709622509721) (lf 3211591)) (node (node (lf 87421510402190) (lf 8264916051025648255006) (lf 87421510402190) (lf 87421510402190)) (node (lf 864795044384964764) (lf 135255903092846) (lf 864795044384964764) (lf 864795044384964764)) (lf 15906676933) (lf 810737552788455440))))) (node (node (node (node (node (lf 1138821) (lf 963849490866135056) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 7895990176750040891422) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 828759099465728036) (lf 4228309039) (lf 4228309039)) (lf 7449944167)) (node (node (lf 110511187370119) (lf 900827138461597726) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468587) (lf 698136016694919176) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 1153051261475323992) (lf 57729796874309) (lf 57729796874309)) (lf 16443654324)) (node (node (lf 1224988445433233416) (lf 6420169578360718196752) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106114751766673) (lf 1098992667415150600) (lf 106114751766673) (lf 106114751766673)) (lf 15101206729) (lf 3375385)) (node (node (lf 118209782210711) (lf 7084333434206809341976) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 114360350015526) (lf 35737953558581) (lf 35737953558581)) (lf 119311374549144) (lf 3211601))) (node (node (node (lf 2483101701) (lf 783709902542848024) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 6641611587432091074604) (lf 11611185285) (lf 11611185285)) (node (lf 1441187619047702584) (lf 972886382975057990) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15503777959)) (node (node (lf 24740957888523) (lf 810743601377476654) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318390292621) (lf 13288824902) (lf 97318390292621) (lf 97318390292621)) (lf 128107668906183) (lf 7986683961)) (node (node (lf 10134659219) (lf 6641602564839673528336) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 114358739402766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 186922882973716) (lf 3178789)) (node (node (lf 48932092846101) (lf 8265105198911463276568) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416639129) (lf 107764488110136) (lf 12416639129) (lf 12416639129)) (lf 1843297) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 878288799225069596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 8265042159511796252716) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 140753059053672) (lf 581699) (lf 581699)) (lf 892973)) (node (node (lf 10537279629) (lf 864791194952532022) (lf 10537279629) (lf 10537279629)) (node (lf 25841409253391) (lf 140751985139800) (lf 25841409253391) (lf 25841409253391)) (lf 14832771269) (lf 17181884606)) (node (node (lf 86321931657349) (lf 7896026197850478526480) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 118757188632596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135804116164807) (lf 3457327)) (node (node (lf 7969822186296669536392) (lf 6641611578635998052380) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548467) (lf 135253084520516) (lf 1548467) (lf 1548467)) (lf 843843) (lf 3252619))) (node (node (node (lf 10134610055) (lf 900805692213452828) (lf 10134610055) (lf 10134610055)) (node (lf 12416589961) (lf 8264961099116549947444) (lf 12416589961) (lf 12416589961)) (node (lf 14430052551) (lf 1098987173883461700) (lf 14430052551) (lf 14430052551)) (lf 7315726417)) (node (node (lf 9731956871) (lf 1008916280780783688) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971407) (lf 135249057988616) (lf 131403384971407) (lf 131403384971407)) (lf 14027382927) (lf 3514795)) (node (node (lf 47832447049751) (lf 8264843990133075312664) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 135249997512726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5973401625) (lf 3408193)) (node (node (lf 990878240020267148) (lf 7896071240443822080028) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 130856380121176) (lf 4094074909) (lf 4094074909)) (lf 8929278100447367282850) (lf 684626310546522128)))) (node (node (node (node (lf 1138823) (lf 1008895936393117712) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 7379508364282998194206) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 1098992669428416550) (lf 12953575599) (lf 12953575599)) (lf 7449927719)) (node (node (lf 110511187435657) (lf 783720904101576748) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016811) (lf 10403020812) (lf 15772016811) (lf 15772016811)) (lf 57729259970569) (lf 7986896983)) (node (node (lf 97316511015053) (lf 7379400270195359711248) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691421747) (lf 11812306956) (lf 3691421747) (lf 3691421747)) (lf 14027399313) (lf 3375389)) (node (node (lf 7896026205551489900690) (lf 6715425574329711493144) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543159) (lf 17181229094) (lf 4362543159) (lf 4362543159)) (lf 778267) (lf 3375445))) (node (node (node (lf 2483200005) (lf 819744752580083736) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 8264925065921484406828) (lf 15369281669) (lf 15369281669)) (node (lf 106115691389105) (lf 972891880533196880) (lf 106115691389105) (lf 106115691389105)) (lf 860233)) (node (node (lf 9887580933094851559428) (lf 1008901984982138926) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130304007577765) (lf 15570526312) (lf 130304007577765) (lf 130304007577765)) (lf 128107132035269) (lf 206716105588792)) (node (node (lf 14161207443) (lf 8264916043329066860560) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 16375726094) (lf 31339638464533) (lf 31339638464533)) (lf 48934106488855) (lf 3309861)) (node (node (lf 10330573028832560971784) (lf 6715326497336932417564) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 127555697705016) (lf 12953526425) (lf 12953526425)) (lf 193520556818512) (lf 3490145))) (node (node (node (lf 2617319431) (lf 783712101566103580) (lf 2617319431) (lf 2617319431)) (node (lf 11879637157) (lf 7896017207143898185774) (lf 11879637157) (lf 11879637157)) (node (lf 1630403) (lf 17181868208) (lf 1630403) (lf 1630403)) (lf 1957999)) (node (node (lf 11610988677) (lf 900825489529700416) (lf 11610988677) (lf 11610988677)) (node (lf 11142328842320922066958) (lf 82472499068936) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 14832771213) (lf 17248813248)) (node (node (lf 6641530511650192507012) (lf 8265006115321614434320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 17181081620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 972895731106496662) (lf 3391797)) (node (node (lf 253979) (lf 7895990175650529263644) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 127556637229126) (lf 1564843) (lf 1564843)) (lf 1990885) (lf 3449251))) (node (node (node (lf 13355901063) (lf 963877533110681628) (lf 13355901063) (lf 13355901063)) (node (lf 828759099600830600) (lf 7896107282434980642868) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486466154191170060422) (lf 1098997069488259140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 202317522337872)) (node (node (lf 96217938911371) (lf 5756068777307456864272) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 140749300629512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 13960265870) (lf 3211529)) (node (node (lf 100615582834835) (lf 6715326495137909162008) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 1098992668354674710) (lf 135802102669463) (lf 135802102669463)) (lf 729161) (lf 3522881)) (node (node (lf 1302559) (lf 8265105201110486532124) (lf 1302559) (lf 1302559)) (node (lf 499741) (lf 16376463464) (lf 499741) (lf 499741)) (lf 7315693605) (lf 734172510832263184)))) (node (node (node (node (lf 1204363) (lf 702645109250031640) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 7896026205547059920926) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 1062950678941237304) (lf 12819292319) (lf 12819292319)) (lf 16577798375)) (node (node (lf 1006739467) (lf 864785697394393132) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723173) (lf 134150821675028) (lf 59927477723173) (lf 59927477723173)) (lf 57730333745161) (lf 16577880247)) (node (node (lf 936828446616682632) (lf 6420178585559972954128) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7717969971) (lf 135249326424076) (lf 7717969971) (lf 7717969971)) (lf 712787) (lf 3490077)) (node (node (lf 1253401) (lf 8264952076524132401176) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 13960085584) (lf 3825639449) (lf 3825639449)) (lf 1728667) (lf 3539285))) (node (node (node (lf 10000343173) (lf 864774695835664408) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 8264952087519248678956) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 140751448440912) (lf 141300197695665) (lf 141300197695665)) (lf 7449976939)) (node (node (lf 9731940491) (lf 864790095440904244) (lf 9731940491) (lf 9731940491)) (node (lf 130304812884109) (lf 16510050422) (lf 130304812884109) (lf 130304812884109)) (lf 119311039013001) (lf 3113020)) (node (node (lf 29139004497941) (lf 7895990169053459496976) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464596172608667668) (lf 134152230912014) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 103367511432038939215151126) (lf 3260711)) (node (node (lf 119307280507017) (lf 8264852999531353325596) (lf 119307280507017) (lf 119307280507017)) (node (lf 499755) (lf 135252279214136) (lf 499755) (lf 499755)) (lf 141302345474257) (lf 3195235))) (node (node (node (lf 4764852231) (lf 878300893853155356) (lf 4764852231) (lf 4764852231)) (node (lf 12416589991) (lf 8264961095818015064110) (lf 12416589991) (lf 12416589991)) (node (lf 15369576645) (lf 1098992670636376120) (lf 15369576645) (lf 15369576645)) (lf 16040943791)) (node (node (lf 25840603766799) (lf 963875879145463872) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510351) (lf 101164197019656) (lf 97318524510351) (lf 97318524510351)) (lf 15906414733) (lf 3219847)) (node (node (lf 810733704834072708) (lf 5829873772398985314328) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424767508519) (lf 11812388886) (lf 65424767508519) (lf 65424767508519)) (lf 1777753) (lf 3522871)) (node (node (lf 1269899) (lf 7379508363183486566428) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 118761215164496) (lf 1400987) (lf 1400987)) (lf 1990887) (lf 3375485))) (node (node (node (lf 9739988966106397196292) (lf 774708756708950046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432230536) (lf 8265006136212335362102) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259987013) (lf 8560262136579375169606) (lf 57729259987013) (lf 57729259987013)) (lf 16443662547)) (node (node (lf 11745222791) (lf 6641512492847125954576) (lf 11745222791) (lf 11745222791)) (node (lf 11879702701) (lf 8560172030501967134728) (lf 11879702701) (lf 11879702701)) (lf 6510223433) (lf 3178765)) (node (node (lf 118208171548823) (lf 8264852997332330070040) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 114360215797796) (lf 135801968320663) (lf 135801968320663)) (lf 6510288921) (lf 3293509)) (node (node (lf 10551960982613777399822) (lf 7084324430306089467934) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 135255768875116) (lf 12685058221) (lf 12685058221)) (lf 15638241477) (lf 711647910458277904)))) (node (node (node (node (lf 1597587) (lf 878288798956634136) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 8265006123018195828766) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564831) (lf 972885283463430212) (lf 1564831) (lf 1564831)) (lf 16040911047)) (node (node (lf 11476787339) (lf 1008900880973791267) (lf 11476787339) (lf 11476787339)) (node (lf 11068532857727317475340) (lf 1441947) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 128106595147973) (lf 16577650871)) (node (node (lf 936845489248239752) (lf 7379409277394614468624) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308936883) (lf 91268994875406) (lf 16308936883) (lf 16308936883)) (lf 16309182611) (lf 3440927)) (node (node (lf 48929945346057) (lf 7896071238244798824472) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639157) (lf 15973351534) (lf 12416639157) (lf 12416639157)) (lf 1810589) (lf 3359067))) (node (node (node (lf 13221601413) (lf 1008889885857701912) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109418018) (lf 7379562415175108132908) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231151792) (lf 1108004267401068632) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 130857723322538)) (node (node (lf 86321394720901) (lf 1008905279020367907) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486540) (lf 101166882185272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8560226109437932765320) (lf 17249001663)) (node (node (lf 3557007381) (lf 7379508356586416799760) (lf 3557007381) (lf 3557007381)) (node (lf 134702591025317) (lf 1098997065864380430) (lf 134702591025317) (lf 134702591025317)) (lf 119311441748119) (lf 3391789)) (node (node (lf 119309428007049) (lf 7084324429206577840156) (lf 119309428007049) (lf 119309428007049)) (node (lf 516123) (lf 118760409858116) (lf 516123) (lf 516123)) (lf 140752589652184) (lf 3408241))) (node (node (node (lf 9597689991) (lf 864780749122306076) (lf 9597689991) (lf 9597689991)) (node (lf 15637733513) (lf 7896107279136445759534) (lf 15637733513) (lf 15637733513)) (node (lf 1630279) (lf 1153051259327840312) (lf 1630279) (lf 1630279)) (lf 1958063)) (node (node (lf 96216999387275) (lf 1008913531800387648) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458762415) (lf 118756383326216) (lf 131404458762415) (lf 131404458762415)) (lf 129756332327052) (lf 3350935)) (node (node (lf 47830836387863) (lf 6715317487938654404632) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 118757322850326) (lf 65424633159703) (lf 65424633159703)) (lf 53332287348809) (lf 3473723)) (node (node (lf 1279055281468424204) (lf 7379517370382741323804) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362575917) (lf 135253889826896) (lf 4362575917) (lf 4362575917)) (lf 1925315) (lf 3473789))) (node (node (node (lf 9740205143287027277830) (lf 819741998096760862) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3020251147) (lf 8265042170506912530496) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453641) (lf 1098997070293565520) (lf 44535120453641) (lf 44535120453641)) (lf 16309182643)) (node (node (lf 9346855575561) (lf 7895891089861657165840) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702673) (lf 8560181037701221892104) (lf 11879702673) (lf 11879702673)) (lf 1513262256791027728) (lf 3457297)) (node (node (lf 100615985488019) (lf 7379472332187444281368) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 135250937036836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 119311441666201) (lf 3342663)) (node (node (lf 104464276209814) (lf 6641611579735509680158) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564735) (lf 17181818990) (lf 1564735) (lf 1564735)) (lf 15906676901) (lf 819744752043212816))))))
set_option maxRecDepth 524288 in
private def p26882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34ae20e8d2a9b570f8c1f68a3296871064363419383262d0c0d28bac8327068c0d48b46831f064c008818e8d1710142d18d508d0f1a2c2e786869b53005c05d8cc09b4f1f7c3a0c7c30e81369613e82d08fb30b443ec87db0e89368e04d80d29b4319d4342420187960f141004d9f81e20082126c417083609326cec41506f1366e093818c9b3317f4687421f840a00b414c821e9b2f049c0aa4d95813603ea6bbc3c31aee1f5a671c1d319c616626c9c20f1b2318941264d8f8b3616f2622c40f188934b6181843e8ec30f0c3b887609827106c69641eb83a207aa5cacb951825363610882890041359e0288d668ef7103c21c46d38dda1b4c3bd84609b17004c2f34d898c26118622384609b0f111c02e84629b0b0c6c1ec4d83808605426c0c20f0c42179a6bfc12f0a7e1482394c7291afb1f54377478b8f4a1e2a6b3c44708c201ec6b1c77b0fa61bb2698c525157f1f743c9c7cf0f251e1e32f80fb09dd1b5e22684b309b300e422e43d78bce19ec2cc433f8b4e1b3a157c5fb0c9a136426b86bd0d82358c6988d670b4e1a2c547862f07960f5c55b86a5055e0ae419f8abe855f0ca414982af15522a6c11187290dae1e1c27f81d703a603f4080810515262a24170805f01f5359e2fd864d09b2135c35e86c11ac634c41eb86cf0d16359c55b86a5154534c626984d70bf61a2c2fd8d310d9e16f434185d71af62aba698c3f707ae34c2111c205005a17b41114d7b896218d2698cd671a611b862d086e09acf0fcc19f8437057113662fd864d0d8213642ca8d6705660aa41ec86798cf21a0a6bcc391073229d26bbc7e50eb5359e2fd84d90d82359a6bac40308491b8635987d90dc21ea42d64d738fba1f3635786e38dc61f326b8c3e30d69359e26e859b1ace1b3a22ac44508a935be3e9877a8b2b165426e4d6d840a087a6b0c061012913662fd864d056a136454f8d609ad723fc47c816711e135a61f486b49acf32743454d65888a17ac24384548e571be43954d638bf6134c6b0c6831abf19dc2cc4d5d865e17b401782209ab70a1c04f80fa9ab3049c0a84d57883e1b2265cc417197135466a885ac9aab1a7c3634d4b8806352a6a9c5af1aa310a46a3c7af0f621db2697c1d303fd311614382f905e130fe3668c3988261b2260dc5a5039e057c0f984438a6e05663ce871e82a7054c00481588883110c1e284408dab000c36b86d4982b0be467b470b8f9e1c2a609cc39182a1a9c6224b95972a304c3528c3e972b1aa43518c1a970b107436546df809a013c028804b00921b7c5928b5b172a2e1416d825b179e34bc3128bd30d4a095c5d44d2f84b62f3c1078257049a2ea41bb86a517a52c9e2f6821e8dbf0414026804b0dbe2d742738b1a8dbf0414027804b00921b7c5cb8b27170e0b6c12d8d2904ae2f641bb8bab0d4a2f7a36fc105009e014402580491a5e351c31386df04ae139c12d8b2b16521aa459146df889e1b7a6a7c54108dd0b8e04f82e301f5353618d837a9a970f8c2144d49808605523acc7bb0eb1351e2738b1e9a7b131c2cc45498a921662398c7d50e511b7e2a184a308dd0b6636f87308143075c05042d585b20b541ec47258b36140c26e46e98e4a16bc37487b28e3734f438d4d45849a188431286ca9a87083c1264d418a1a16f264bc59d192d34fe14382f705e134f63f287a69a7717743424d3989d213ac5e54d379a3616ba69ac3af1a670fcc698c303087134be5cb8b2109ce2e52696c1d301f2080268bc1d11a2d34ae32f86c89a53083c313824c9a4f0fd421f4d258b36143426e46f98f8e1be268ac1d11a29348e33a86829a43166c26e4d1f8faa1dd23ccc7e50f31347638887a88e7f1f6c39f4d1b994a1ea268cc7990fca1f5a3cec6e30f39345e2cf8d1587ea07aa689c2fd08751dde3bb87a50e5d32662cf8c989a230fa435b4d0f8c721932686c2fd19e5342e3a887cf0fb9342614382ec9a0f185c31a4d05850e192c11482ba9a0717d434285d70c6934065da8be90d522fba67fc6e70fc133ae051864119d533f63ec86470dc21efc33847c199f6191c3ef866d0dcb1b943e04cfb87d6334a67ccca519e933de1f9843899eb0f9c35b4cf3875e10e2678c3ab193533be06681ea99db084410983d899d70a1c15f46eb8dd61d4c1b14cbb880232ea674c7670e231f6c3884ce7998e1092672c22507ee0ae2671c12f03fd1d3e3ed874e99c311442cc4cdf8ab6337628b852699b7145c29b4cd9819e08c41604ca7994e19c266bc6471761335632382a099a7191c35c4cd18636333e14383f707b107760e681dc999b0e54665c42519931ad4663cca50ecd331628a859899870fe40a481e8998307ac0f383f902a932fe201840114a532f616883c106c532ee18783629973074c0ba81fe996f180422e4cb58e4e1cce3e987329967035c590476f8dd21dba3dac6d30f6a17223a3c7c30e8d1d0e3f287429963049c0104caf83a60802656c22b04e932ae3368ca98d72329e3df8ca58fb61f62651c1cf080a10a40fb8ca18eca327e3f2871a8e471ec43914c9d8752326e1f88438993307440688c9787f607aa38bc40307c2073421480ad0eda077c373c6e70e2d32560e680ad03be324e0848c918e221f6c37e442d8bba17540e981ff02ee05d435041e983a207a2215c42d076610aa647c093039532361c684010855) (q (ReplayFast.packedGroup 6 0x3a162fe845c9d07339c35b4e818d5e392435b4e7f8192047a73ec30f1cef0fa473b407f80fe1df273cc3fb1cf11e5e38c87969cf7329435b4e798b3a391273bc3350ea21f7435b4e75994e1aca739c149069139c611283469cdf1b943374e6d8afa16fa735c57d0b7939a63f087630b55399e3238cfb1b4e0a72726c41b1c9939962b085b09cc704dc0ee4e61861e0fa468881371cbf342c19a4e5d994a344272dc439079e0aea72cc4130d9a10fa72bc7930a49395620782f09ca716746824e51861e1d6a727c13f03b539360748cae9c970ebc18484409c931b8c3ee4e478fba1b8c3584e45818a07aa64dc40d073a326a721c24505d539062ce8d149c7f16740f54e3d8dfe1c8271dc04f0906184c03e8d6308c5078e01d815703a2078c2cc4cb180ce32c271cc613048138de09483269c6b38941ec42e980d20ba2718c5ed004e1bbc37687310e661e841108dff07ca09f47184e3380fa1b7c0004e318c16013c6ff8243061e101c1e1c2d10e8e0f0a717c4b108b91b560ce83550735171e3ad873d054105a637687030e661bbc1038e0d06aa04842e3823d0daa05a2716c0770e5208826eec5f11bb938ae3cd85329c5310346784e2785220f62712c63d0521388e014807c9c4304ac290433d824e0cf40aa4e1f8a8612743e146058c0a011422e4e1d8a76166270dc2c91bfd32de0218cb69c33127c22e4e178bea18d270ac5f108a918363068023020a359a709c31b06f938460938d2e9c1f1b4437bc6f7016135860db8d60806300c419782209c1b01641aa82429c17032426f4e0982e204ca16cc77905b20882703cde70e4d1be630a863480071be40014e058e620e2c1104e03829238061fc859f03d137760198ddd044137fe30582409ba31bbc37687310e6608846b6824104860f94196827d080e1b643aa83629b9b013c6e842e985d218846a1419b804205fc07d41698242066c0b4405b80b6373231dc3a508710aae155863b1bed37f62d6874b0f5137ee18d8344851f0a3c2f34df98c7a37de04e82909beb104c21f4df3882210fa6f8c411195d37be2cf8d049bdb10641ec4deb8ed210aa1b6c36d0321353e02c8d4e9bd315dc2b088fe9bcf35bc6c44d7b8b36136a6a2c5f70dad34161fa81e899df0c740994cd58b3e079a660c5fd09c12c9e01c8065164d32ee36d8738992b187c2374b2788de172c22e47db8fb63622059c0b300411f966528cfa8f8f049c3e38d9a8fb71dfc39d82408fa7107c65747cf831a1f1e0c88417195d1f0e313846e8f73186423746d581b21b523d8c1d119811ebe1f58c94855f18e415747a5841e35123d1c3ed19a91e861028b268f3f17dc6bd41f1839e07c20fbc1cf03ed1e262cf8cee843b081410e421b840a086a110c2050441077e0e681de83b707340ed4785870e32ea0fcc1cf03f107d60e781f483e7073c0f9423d840e08f2231c44708c509061038240847f081c11f477185ee3412232c44708c91d5e3b887568e331dc438c47018ee21c023b1c7b10f5d1c363d8870c8dbb1d8c36e46f58ec61bd236dc7a50db51e0e3e187828dff1f0c37f47818f9e1e023a8c7cf0ea11d2e3ed874a8db31f6c36c475d8fca1d723a9c7e50ea51d7e3e38788898b1f4c26246d18fa61b422e4c7b90b9116463d185908ebb1e7c2c8474b8f421642262c78509890f0e3af83c28db31d741e143198e960c62001c6d900051b4636880028db71b6c00146dd8dba000a6dac5fb1b6937962ee864c9bc716742de4dc180ba3702126c20f0499087e2f7821e9aff11446bf4d8980ba362260ac40f18290b8e03482e2992f074464b413383aa04ca148c211052107960e881e483cf07440f341ed83a207b211ac20d046911be227846e864f084c193452188a214820fec1d303f907ee0e981fa9bc30fbc35b4dc78c46371a154c2110551355620c8d549a5301c46944ddf87a60f3c1bd42c382da008215ec2bd07920b0a15bc2b707b10e06254844f0a820e02668c41519a1377619481548e771d8c39d4ddb8c7213b26ecc43507b136a62cf8da88f231f6c3c84dd799d2108a6e6c4471b99375609585988487081c1214d4f840e182c6a742a98c760aa26c8c2dd06ed1b4e30486d286ef01b410783771b21374e30484609ba300940d2807c9b9f03cc0104dcd8a5e118a6e5c65f170937262cd85988f7701bc3dd4dc7889e01bc2a5846e869f01641a74dbf8bee36fa3adc7e50eb60f0a1bac61906e937160dd8037012936f62098c9c9b7701746e08dbb0e751176226845c8e071f4c3814d4f86aa090a3eac0511b7a01f20ffc1ff1b291eee30c844f094e1eea3dbc5d90bb6008226ac4d50b310dd62fb8dc485af113c30b84a71a9d0aa616b82a9013e0a42040c37106ea0f6203fc7d50f6e1722000c07f000202026e2c49f0c6936fe2268dbe9b8703b408e4d7d89d604723bacd7d0ee936fe0218dbe9b83081c30982429b7f12c422e4dbd8dea36ee3b1877f1b1136e620f8d2e854f0ac415383d89b6f14fc2cc4db58c9a177434144d9889e128426c4db38c021b5a65bc44d196d1c161af87049b6301f4379c7a50de50e06311806508dd0dfe1bf83cd070135761028d5c8e0b081c3824daf882633c23ddc54308dd1cde002818c8e0b182c02c8242869f081c090819b06aa090c0b587370f761c121a5c34f078e0d2a6d6c4670a99) (ReplayFast.packedGroup 6 0x115c3398fc18d06300a7dfcd2b1f6d3ef6664842a9f77329435c4fb982b60d8a7dbc30b17493ed604f82909f670e147d8c42b1f5f1d9c6528f509f5b107c3654fab8d2e179a7d2c6cf14da0f8c6958fa48c7f0a2c31f4fa98a02137a7d3c76f084d3e965288ee31a953e8e2d281f69f4314042704f9f81aa32ba7cec0d702ba07c27cdc41707b13e660b38f978b4a07d27cac76f1ee108b611682789f2733ec67f8f029f230f4c1604f8f8e861d927c6c3f903d105a602c81689ccf0fbc7334f879f0a3e1a7c5c3e319953ca60278f289c6700b47194da9800e36a27b4c5a11ed1118602884609d9b10647664eff87d23bfa78cc5a51e313c9e0128f269ce70fe47394e6387ce398a738c3f71ce1373624b8dcc9c37013c70d4e15805a38521b6c12d06d90c661058318898b1124262465b85ee196a7c4c3ef03bd35e62cd8d789c8b00cc70a4e3980ba38e270fc3fb1c8933360378e1e8f870f8c666478983a21e22038c0710f853e1e6ab8f67197218743504f8588223c3232dc41d0cb6091c6844f8382723e061f781dc9eff09146ce4f7d8a0613c27bdc41b01f207ea7bcc6230a8e11ba660ccc109b93dde3678d2a9eeb1b3c6ab4f738b4216b27b8c399085516ee2cd85030b753dbe18d83f71d19110e22181f49c7b07dc71e810a9edb16940af81f49ed703ac6574f698ab2336a721c4151c853d9e20f86c69ecb05d420b83789eaf0f4c1e3822505753d461f186b68df7104c7a88a7f083a296420f8a1b1296035c1ff8f650df629f42d281f70e421bfc7b48f570b8213d40844f579ed2107c2098a1b07fe107452c894b01ae1bec53e85a503ee1c8437f8f651eae1b047b34f6988263d947ab8f5114fe028c6bcc50309c11bee7b28f5708263d4453f841d14b2107c50d894b01ae106453a83ff1af21b0437d8f6701463b542dc84e08df71bec37e8c9f194a07c40ae8d11133a29a46f08edf13c93d9e52c8a1b1296035c08484f51e9a13826bccf6508263d4453f841d14b2107c50d894b01ae106453a83ff078a39b44ce815d03e21c7c38585bf0aae35e40d58135027207a44f24f6588263d442cd8a7e9ec7077c7b0c7191ebf1f8c35b4f5d87de077c7adc7191eb31f8c35d4f5788263d4453f841d083e166c2818f571d0a13747a686c10b813d367a684f09eaf140c2cd841d083e0f44003800501f613c427786c1192a3bf42dd4f5580863a127a9c59f03d53d46209894b09fa169c209841f129629fc50d85a307fe107452c80d71e9f1ba40fb4f4d9b2a01ac27644d38b32131c278436789a616621b2c36707760d926ffc04f1bfd37763988ddc9e971cc410f4a8f951e03fc5494f498a0213ba7a3caa5155a11d455347778be21dda7a2c095037e09c23edc05d0fb51dde01987769e8700cc2f88d6c9b1700546c5477788aa1ddc6b64db18062068c6d8872e8fb7184c3ed4703819e1932018c5f1006105ae393870302d53d0626b8ab09e7f17ac22a4d379a6e1ae279dc0691e753cb60218f2c9e7b1a7c1c14f3b83ae074c16d80fa9e731ca46ae4cb5996a35b2230c47908c13cde0eb81d301f60b842764e3b833a000254ac62308dd2a461f0868a951b0fbc35c4a8b9942109a543c7410ed52a165438a8501fe04045454a85950a040c5484a87950e2a340828a948c1b11fc306452f833e14bc71d4f35889e13b277fc13b1dfd1cae34f837c81631cac0584f338a0218d2778c0411de10d0e1a181569e6318e46c04f2f8a12047a796c1d503a20542795c23105713ca60d4807c8f6f07540eb87b69c6738cc10f4f27809a066403b4f25996a087a719c72f0de638ca791c5a31e093c8622784f29e3f142431a4f1d880a109a78dc6091acd3c660af81f29e2f0d741664f15830206140104ef186863bc2789c44d09b53c4620b81871a5d3c3e20b817503f53c360bb8d2e9e173c0c68e85ae9e1316c408487018e021eca783c0cd03d93c160fb82a38e3616b214fc2a3076e0a7a781c3eb015a077a635cc6b160a11e46394f0184920dfa77fc6bb157e3be277ece1d09dd3bee29e85989df3145c2ae85269db70f7c2028eda9def05241a54ef587be3a9a779c50509b934ee2fd8d3b0c993bc630182349ddf11b427942f38cbe0bbe17983cf05dd3b2e1fc8eca9ddb09141bf4ecd8d3e3b32775c17b03913ba61ca86ae9dcf10743644ee59c923a8a771ce7b0ecd3b866528de09dbf16746614edd818e079a76dc64719993b6620986cd1da134362078d0c9daf11b42774ed58a0616f2769c5930aa13b461f883ab08793b3e74e87dc9d9b05f41be4ecb82920792754c40f1d51171e13e85c69d9304ac763c67b0a413b166d386b89c6f19f471b4ec387e210f2760cd731bc13afe36685c09d7b1c8c3a44d0b9a160cca75dc3c9078a0f1c12282ed0d7a0dea75cc30f07160cca75bc3f508793ad63ef87411d4d3ace3a182d09d6315ac2d54eaf818e345a756c5730d5d3aae09a85269d530c046784ea784fa0a82752c08d075a072a751c55b0d5d3a8628b855b0a6d3a7e72e87669d3b1e4c2934e9b8d260d8a74cc15b0a6d092e1258d9c9d2f1b6c2e4463b881a18ea74ac0ed05d53a4e3f18de09d230e8c21c4e8b861e0e2c73b4d8f8a22363a060c0c11d153a3e14382fb01da197c20e82f09d1b08941a24e8b816a0082744c0e101413a1e182822504dd))) (q (q (ReplayFast.packedGroup 6 0x179c2fa8275006e115a837c3030d9e08746ab8f670c3a29dc0e983f707b20c7c3508bb91e1a41b61c889a0a0d7104c21e502387ee0f64811814b1b1941a61818c9ca0cf0c0c2204d9380c6364a10ec421043941761cc8b90843b4174143821d05ee0344672505d91620f8c35b87e30ede4172832c3e31d05336e2ae8cdaa0c7061c1be505f82ba0d8a7f9c64f05a13fae1cf8b909fab33941e983449f9f034465ec59f09c12d3e200838d084d08767bb821c88cb107c7f54339863a049c1a2421d91620a4c19486cf15762e941128b81197a2d0c7e7838504ae09a41cf826708562e3c5f98ae90eca1d9c2f6860b009e1d0c3a98ca5043a1c9c3998d6f0482090c19c8b4f0d8630143828b69031e14b42328bd509d61394599810317c12d3e5ff86611fa90ce65d283f70d921b1c327868d06720f64153827b163203fc1684339870a0c3419c8363169e06646f089669f9f2ee47ff8ff31a96355482f4cbd8d9e22c45d2822517020a4c1949063070a095c134839f04ce10ac5c78bf31f9e2ba43b285ed0c16013c3a18753043a1c9c39982410486107c6ab8f671a5e32bc327868d02b6035465e50638d9e2aec1fb8bb91ffe3fcc18d841708060f6413d8d4b0eca1d0c6ab8caf0c9e035416850618d3e1b2a82fc767194a1d9464f8de11ee941762158d4b1fe5416e1f083df13893e461fb8f91068941660b68d9ea0af18bc35850558d1a1b2a829cd57083e32bc2748be0a0a315fc827c4670979413606b835aa0971c74807504987be411e2d28ca29d331a3474c5045815a2c3a821c22b06894106115834aa07f04d40ee46518d1a372a142c2850ca20b4281ec0d7194540ee1228f64a0730354165503782960d12458c3ad116140d60dc8d2ea06340c44fe50338d9e2e92818cf93136d22c67bb88b0a05f3e4c4f1446b82f611ac2a9502d853608541a5502b84263f6269fc65f1a7d402e54f8cd09feb0a2c1ec435b839e327c3a1835b0eb50b0e0b982c2916322c41f18cb91fe93e3e3d189fc9163380c1f18fcf08521d9c45887111f1e402a80fc64704fa0a727f7cd9f195d3e3e07e830b0d9e0e3c60e48b19fde22c45a190249eeb3dd44e848b188320c6c1fb81d31eca05d480f8ced07b208dc0fe864f0512035407a8225068a3e3c0a1814b11620082814c0d103c9409e4db80d713a140961f18fec9f1f100c1698f8f1a953e7e20f8f9ea0470fdc1ec834504623632810cee10ece10a280fc3f708320c6c0e98fad02ea33b434b81fd044a39c41a281430296367c2e88682a03b406c7ba900f1e06292280dc9fd1e0626da80bca2f1e062742805d00b14793fa60fe8d9f81ea367a7d2cca103e93dd64db900f13dd0dde186875a85b30b647d28fd706ed3a3620581f686ef0ddc52186471eb6380c4f443779eea287c1bb8dcf19a21b3c55d4dcf86363b3454085a514ba035c20581f70e3a3a3477089e886ef3ddc1bb4ccf81ee373a3a4c1d5063a333a1bbcf75143e0fdc52e80d71fd2195432c8377044a1b3c36383cd068a04d40a489e90e470fbc74981dc86ef193c52e8a1f14ee102480b823706ee0b4c04987490e4607dc2d28a810afe07227f4cf75143e29dc52e80d708120fdc36786c9079a024c1128345026a05244f483ef03ba1c3c3898c9f0f2607dc0f8858d02b6149c2ab81c886d30b2c1e083689eeb32e47f4865f1ee93fa620f8f751fd2195432c901720331b3c7b3501791b6237c049822504ea18cc2f3831f0cea39c280ac23102960d2a740c5731d013c1e0a68f06a027159c808c5851759403e06b840b1f4540363a08714a0173c0c4f150098d060d1a746c3f70636052474650078ede352a802c6830691400e0a2814d0041151e0e8859f0a8e13b2800c68306953ffe1cc838f13353ff61e982ec99d333a42144ffb994210a27fcc40507322a2c7b64e739ce605241a286030d053fde65081f685b30f8c7eb8fa51eee1b3c16c8d571feb3fb45a1c403080a282216cc2d91fdd115e78a8d2e85b32d0c36186cf1fea0c2c7a887e30ede352c5178647189611c468785e90bfe115c16c4ff586362aec1f183f707b23dbc35b87e30ede352c214842b116210141cc8a09131a3d940a1814b049236327f9c39913193fc67d78d4a96871b3c5a18fef87c63f3c7f6cfaf08513fae3d28069195d3fa617487a500da07ea7f3c5210b313f964d3816712ed3f8e1e983c9068d3f866978ce303213f7e4cd8a7b02be28627eec31f0d010b666058c251c8a00cc16c470d8e1a1db27edc4e3095a138269fc41d01f234fa7ecc31d00413f5e1118fa486b70b2c1ad81f09d271c647494f5b87da3d6c7814fd587c63f546654fab8d3a3eaa33dc1450041151e5c285990c4619ec2a386a0851f33b414783d89fab10142008a18807b00f46d14fcf88063f3a7e9c23706c9356e6ad8d9519c93f463f1876f08553f3e2008a569f9b04145874fcb813633927e4c31f07b13f1e0b381f09f8b173c2e586a09f7f0f64676828b0bcd3ece11982bc8447088c3678fbe844711c47d986cf04462e9415a8267163204145744223844a0a4c5d28be117020ad4133825704d22c645748b8f17e6088c07f8727166635bc2738d8917a93f0e02f81fc9f670a4c7d988dd11b211c43678d2b14ba0e7c1128a77174a2fe45c082570c8a190c10e8777171e1c9c5e4823b0f6a) (ReplayFast.packedGroup 6 0x364c1a4471584fa02b478187150e821e8a387c03f1b450a6e01b829b1f26290a14dc1cd015200dc1f8873d1f1e0fac13e829b0e1e0c3418d827d205e101c3ad4f8f806e104c1f884390e7a02a445288a11b260d2c1a482150456098c18d81c10dfa28f4203815b20623fd40f88ee10e39364e09a87228e7b3e4c517470f815a0fac387873d207e40b214dc0ad07d60d1c1a48215053640fa054c0a91b2627a44e88403006e416c4e28f758c8e332666484289d6703f401b830b148622c482e89829b2702a401b90171f26290c5f2c3e117c935966638428980f36540028da297cb100c8104b7b998e378235ac31b20c5058e09c85730a5502a6054803702c61ad44e2864712ce15cc6da8bb117ca0e442c28f1113c51b7631786708d6b02a47c9803716e2260a0b1c0a9006e41bc209903101ae102c36e827d07da058c7ba86470d3e1ad436587d70c9e3aca36ec40b01ae00dc4c189c51bc21f5c3f08c9f0dce3e740f8901d147a056c34f8e1286771a4c28b855b02ce14da054c3f1006e02a40e984111f0a405c19d8ced06d334bc657816d04fa0fb47c988750c8e1ad43ef87410f46407c05182151b3e052c36e433b806e0fc40548411202e3e144e28a4907de37840e687d70fba1f843f187430ea61b8c373903f1f12028c65c8d2f195e28f40ad80d50d26101c1b4833b0ec20d4c751433b806e228445281d304f60f6419d86fd0dbb022402381cb08b2160a054c037202e301c054827d0dba408c80d900d1f1d1b7601b86dd202d1de618d8ecc8dbb058c141c31b1d9a3dd20b1c037181102a601b89c513fa02a418d8ecd1b2502a601b89fd0816035c1f7889f11460ca451e8de10fae1f743ef87e1193e0d6c3c986ff0dce07c40fb828303ba40fc7c4815b02c604842c680a90dba1b443bc8727043607040e2807304c609ac2ab810b16f635942924c07806e405c1f884132062301c18d8ecd1b263dd61f68f931eea191c7dd871c9b2700dc4e28a491dc2412a603c037202e40c46038c0984fa102c81383ed209a1f5c6694c078816035c01b8329138a228c44f8a3d07de37843eb87e1193e0d6c37381f104f60a0c0ee8f8902c6048405486d1153e1c9c1ec821b067619e460385f506b209e41388d9318110a6e806829aa0df00dc80b5059882233c2813d02f1479405e4e88e93202d408e4fe80ad136d3fd681380d7203627f41f78715015a09f43a0829a9fc70e6442046178c2a185a7dccfb91a5d1f363e6876888871a4c28b85a508853f5e14382f7057531760b981fc8a9f119c2a74c1587c21aee09c81dc849705e412542d9882210f210ec6c90d8e19547d54037806e107410e42238172028210ec03707fe087419480fd0826107c20c8a5d143e29dc16c83851fae29fc1d689a11f3a057411142d9843a00dc209841f083229dc1e683f7044a0d148378135043a00dc2098a5d083e287c06b83ff079e0fdc19480fd05b2052460a8a7f13d21c3c389871907de327c3c987e303ee1aec2c686410a52149c160848d0146317260ac13502923e044f44037982a3ddc01b4fd58cbe0bd27e5cb8f06ae2ee260ac3a918293f0e23b8afa982b305401b457986360de2111c71f00ea15e438581ac806f088c01b8ba49e7701847e140378d9e0ea401b4d5b9a5e019c6574cb387ee053406581e496532afc35946178c2e1b2a19cc46709d900de10e822307ee00dc7fa82490872297407e8cb307ee087421c8f11150232e44d085850ace2e6201bc2251fea0fdc21c8a5d006e09e430d8d4300d201b40fd9022806f0fdc21c8a77044a3fd452e88db11be03f40318b29134200dc50f8d5b01ae057458d8339031500de6978037044a0fdc19c8fe31e7632ba01bc22507ee00dc01a8fd49e773c546c68fca96533fd40318d9304be34a41fb843914ee297407e8089012629fc79d8a1f1ab6035c5928b3116562c8c1ac8481163606dc59450239642035c50f4ff587ee10e446d88df044a09bc138902314ee0c6c1bd83791ce20d1430b833900c219d42fa80370042179c0eb8ff4a0470fdc21c902313420e445c85055806a0252811c3f708722974112826f01fa02240428f3b1967287c6ad8cb29e77236c46f86fc88af035c58f422388ae087418182690d9e0ca407e8bf30c5e088c53f4dcf800e03ea6c8c64f20a932463eb8de098bb3e24648810696e337843d2c7e10dce3e0a37ecd2f20b232ba22bc21d065203f41818a5d08ae096c37e8a1f01ae2dc416c8dcf14fe1e94034862f16552dc6181821d14ba1bf450f845701ae0fdc07e89a116e20c6c62e83d90d9e0b8c5994c5d9e762a4a5b8ca5d01ae29dc0ae87a5161b01a40368b1a8dfb115c10e830311be1bf40e984651ede0c6c124814320451bf622b821d0606268412c84650d9e3d9c6ab8d551b222a042c2856718ba2dc40ce8b0c88af08741818a5d044a0fdc22b8a1f01ae1bf453b831b06f60de46e783450d3e366c367806716651bf610e8a5d143e035c112832901fa41bc16c8a7f09f641c44f48ee10dfa1efc085807304ea18a433786cf0c9e1b22838c3f7029240a2837c21d14ba287c20589a11f3a1c747708c9913d1115e10e830308ae0c6c1bc8f650d9e061c4d08a810b0a159c5f64fe380c2064222bc3030d9e087446d88df1ece355c837861d044a0fdc1e9828905163f8c1a286750d42)) (q (ReplayFast.packedGroup 6 0x368462f892e9a5b248c4898d2d125e302613e83e7039e1d36203830f0c8e1d6c3eb8d6885b330e432a8d2b1272203c4a4894307161d3416c8df28e9b250c48983e71a5624e461c8655101e2524203830f08261b1c346813f066a3ee43a6480f9026203c4a184130d8e0e8c7d58e95217632e448990b11a5a248c1f3892f081609f467d864718be1f7c60487411eb2407a62fc64718c217ec62f4e959aaa25541d1894308261b1c34689010ace3adc48083971d82244a50cc9b712ee398450c436188223daa163cc9f0ea61d6c0f882c706c10dc61228e9486d70f641b582ea85ab0dc416a4eff8c8e3bfa71bce3707b13f963438c4e9fbf3f947ef50c18be6343a85fc037214d3b0e2098ec2a17b19047e74db1805236c2171c2e3010142ee1fa906aa03b140426d4d8ba142362c2f34dcf80be373c04a4f8fa1723e3a7f2d01d1fc938d600b83211c6930de3338c36828f032c0a381e486e711c46dd412d86e604b216ccf6707ea0b6420f8d2f06de1f4c6ab81d1025a0f6418182e6887f104c21f50b9802e004407d4d8b9b16006c07d50b7864e0f62138c27104de024c31a4b51865e2d42096c12d216542d61d6822b011209ba859c67d064d393e1f38e4ea0cf0ebc83350b1839a073c4db41e78b3e051c0f34e2582de38923ecc27d0fb13b0e1d48ec2a0530fec814507382ba41ca857c4111a5d38f606b8e3ca15b33043264f5987ca0a541958f5885b73d9416d8f0e84ff09fc05282a08f0b056c3c250ab8c8e1f0a198c2150661079e06681e6a15329441c38a5698bb367c62e802087af188c1eb50a78d0e300a82fc27d07ca1b626f9c3f51be53eee187838920bd1d1e32383ed1f750a0e38e87210db21d1c1868283059542960e88ced0b3e1e246718716a133089c84c445b88b6137a851c4e90fa53fce7f98fac968304dc0a78b40a143006400980faa13f1a4c7514d2d87e634b284ec38906c5426e3438ba09ca3190415e42bb880e394200fcced07b20aec00f867d0452179a84cc0cf0571425e33f851d064d41de84b907714d9425e1ca838b14ed42561878332a1270bdc12284151a110c9619283d8803f178c00f8326a12304ec73b508f87c210a2748c40d1d21423623384c0a117412c67f8d10a11308341078270a0db0f04186906c9f731d4c7dc5087844e033c15e5085882233ca841c32106f910fe1f9843ea10340fc4cd507f8d3e372a0e3c093038d41f609b8b40a0c31064830507b881a0e8c21d5079827e0cd2774c55b1dd141de1c78a669c73091472182ef05cb0f4c1724cbb80ba32ec71c4ffd83e6056c7768f7f0d7a3ff283ac4050d2141ce2048753193e0d840f8823701aa0baa33dc67b0e2541c61ca84269c4b0c847bf42e785ce3892837c3a30881305e60c8d3b182d41b61bd9063846e0b327acc7611eb14176323905b973a34ec5d042d3880a10a2167c2d3077a0b3a826c64109bd40fe81f8cf4a0970f9c09f81dca08704fc73b4ceb87de1c446528cea9f3310247cc4ceb9f1233ac35c50418e22077281fc7e10dce398a7fac3ad1fe940de1a48041068d40be11590369fff3ffc817503188e2391201bd031006d40ee2b9856f134940c61d49031006f1b3c69580369fff3ffc8365031806e10741f882fd0871151e32f8546a05f3ffc53b502d8802108a813c5f90bea0d2a811c46709dd40760b0815d144917562ee85d50d411f462fd864c8eaf1d5c3e846258c4a1a82172c6bd05c9406e122827085cb0b941bd500d8baa19327fac31b207501fe1859032806f00dc07e807f061640cc03fc3a900fd389604f8e249e773cec04a4f078b3e0fe47834fef8e223c0a7cec9a10ace2a0244fc51d0b311cae1fc814d20851c5e6708fee8d230f7c214407f8e2e01fc367467b8e1606aa054c3f903a2167c70187891b5219ea03fc07f201a09f405486438c8e190a322c64704fa190e80b84638fbe1d0414d87a28477191c604407f8152104c01b900d07f2074439589fd0fa634bc7fa89830ae601fc18d8f1107b2161404f829117d2177411cc5cd0d0501fe4c18573113e228c2328a3d07222eb45da8b830b0a15142a1858b1b6a08e411d852d176e2ea42388bb10d22118c322864300fd1cae01b83f903a2035c2058e03130615cc80d901d1f3a28f418d872aa03b1c74390871f194a1d1c37186b305a2193c33086cb0d1a1aaa80dc40b006e09ec1db83d90d6e0c6c3eb8a3d193e3e7280bc3ed0d711cae20580d7201e07c4524815b0e5540360548037145e191c1f686b90fba1e4c0e88ff5131a15cc2cf8f8d026a33142934ff59c0602a233dc67b1f193be609a8ef89f6f07442cf8ce09f371f5c35b4717806e1c5c7cd4603868a180c1a44f9b81fa3eda759c41706f530261f68ec5054122c618d8f9a8e2f02a41fc906a86d30fb435b429b8146345a054c03701fa0a6c05489e911621c5c4b34283846e0dea054c29b006e27141f689d101520fc4141831b068e085480f87410fbe1ada141c29b01520a0c4b38ff513c50a0e01b829b138a2744438841305063e141b442838536274401b89c5136e0a0c01b8c0913891cf60a590408e2f0c2c82e429b853641bc38b829b08423aca14dc0370536297438a8a42853741bc38a83f101520a6c18d873c853700dc14d89830152409c7fac39117693a5e11d82391d2d3e3e033818a8e7b) (ReplayFast.packedGroup 6 0x207c2288b931e2616d42cc4f13889e2ab48814b9388a216de2db8598903f202c2278bd51e2611d441c8bec9017207c227844d17922eec552847b10162efa473c5a9089e11347a78aad11ce2eec5e084811726431c2d84b9391ce11342278bbb0b523d3c5568bc1090a2b645de908b1026044c5c948e78b523ea47a784751f863b843d485b111cd3f0e2d48f4f155a3ea423b847915c23f0c5ec41bf802a00340df80951f87044c5cd4fa98ba2178c341844f17a13d3e2d48f4f089e11347d48bbb08fa2f027d4c473090e2f3a7a7caad0b513c4e227844d179211cc5ea4aad88e217642e88634910f123c7e14841910e3e02402c40b1e9d16a62d488050ba2178c3418bdc900b33fc420908b1026142440248418b52210441cc8391552202c5f04841908216a4556910f17ae16dc5f64aad9082443c5568ce09e130c1411282bc99ff21042d48cff221e16c267fc805089a1ea43888ca51f122a3405186411f511fb628487ec908316a440f884111db37843f0876311a715ac2d8481f903e443422685b7154a3382420c5a9100a239c284881f8ba2178c226868318d9202e2da8ce08fdb113c07584ee8b53201477087a90f9617442f1868311a616a42ab84f5089e2dc4405857f108216b42d1881f09de03ac27e87ec90171c8c09a908b0b52155c27a844f089a202c67f88c511da12fc31486b10d560e1434686930696233412a84191a99202e40585ac99ff422c5b88813011e21022d4c5a909ea113422784bd0122234c473d08b1025234e27a859b1e25204e4098037118916a62d4888ba18e22b22d4c80b0b5213d4228844f0a9a0ce435e8bec901716842d184f5089e222c27780eb09fa202a456c56b0b59221e67f8a8c900b20142e885e3089a1a0c391910517d120162ab8804907316e455d9112900b438440284f51e12221c0e9911311ce16842d888e30f521ecc60987110ede22b47c08d4b0272234c7c288389e13168c28188e6900b0fbc227844d1e26166c47385a3110e13b427780eb0c9e035440284fd1956413478450e1a1c213d4888911321c6239a889c5b319c1444627a90e311ce16e455d50e1889a3c4c2cd88e721c216b2789c44d1e26137432080a31eb9443e2918722a21b11345e4510b81fe01da884c04b0206125403d5107809a009c0ce807ca207440c5f18bd708fa2f32882c5231789440e8818bd909022f2a881c49108f62f3a880c0c90235015e02b8dd2a1ff182423050fd80a200940d1807c87af1dcc6b78460867b01340ce8e228083010419e4343889e0f5a022c045068543ee011810500f5388e2478e22a1f3190435950f787ea079233dc1390cf61aea87ac40308520edc1684f4f89fa035c7a750f3880a168c6a950f187da191c69b4f4f8b463d3a877c38f205943b609c8f8121d7347486d50e9804e01ea6c3c6131b0d439e2bb85b0a1cb057420482a2a1c7431c2d550e18f521c446528f89151a4136051904ca1bf0c0c1f9863a9eeb0f8c7ba50dd8cda1b943d6507187ba41c286dc5a10ac216b2767cecf1a210cee2d2833a9b5307446d44fc788123f1a712c3a71c491cf61d6873c9ba3009c5bb4c3b805e37420cdc06703350c960ea8324981b150c8684b35966a30ec60650d9878a0df218ec1430639435e06b8d26a1ab10147b650d3826a0702746c0d71d194346037846e801f003c00280d28e371c6c2d750cf9a8e10aa866c12b02a11dee1f8877aa19701d40d648b183a622c2864d00303d1431e77087a8863b147418e50c582fa15e2861cca10d2142ee2b68559133d40ae1f68f0e86930fe48158349068e0834801508187c63c7283dc15b05451f9620f87e51a5d3f36106820f04e93eee1068fba8dd3168c37481f28fcb107c7d68f0d19723f343f240c381860082837c31b1c1310641bc431d863a382282fc56113694016003800501f53f667d6841f1b8e34ba7e6c5e50bb61a827dfc3f71f7d154628d86950aa13eee107826e98fb31c463e848516051c6e38d81f48547168c15181f49f7310147fb4ded863637b27b4c14b0286367a787ce7b0f512b565cb8fcd15a9175e23785d70a413c164d48b7112d13a5603380690af1398606b88aa8f9b1f342154e5187f207446768fd907b137d61f1868a98770b2461d4df38bae172c3414d2d841a084c6964da1818e3d4a696c5e50ba64022693c40b1e450d3e307834e9a33168c2028f0498c30d2433a860298bf16846a84c09871e23e2301c603200914ce2d0853294330e444a2480f87da28aa3f2c1770dfa178c2ec86a08eab34647b4470981d63c3a163c40b039e0b1a383c4171ed510ee07587d285b3102c7b641ab84fa0b3200fc413003e0c2469381ab070a11020d5c01f06c20c2472584130d8e1a3469582d91426265c52889db081610ec533815d027215cc0d587070e121d4c3888363076a1aea36cc3ef0e2232947c486b90146394221dcd5520f629cc1f98f6d146e1f9438e42d9803e0d841848e4b08261b1c695906f14321a348588df507e60b6452b89d11cc2263216cc40b05b2259c4f189c51f760c3c82f875485b34204604903f1305007e61c86590caa34ac85f89431272203c4a482d90716248c0e7880f1292101c4a1830f08261b1c3468d2d03a20fd41f4843b075e24047dd8755194a417c36c8d69125e09ec3208303003d10ee21d8c610606)))) (q (q (q (ReplayFast.packedGroup 6 0x32be657800d1a5d2f261cc83e31791375e6eb86ba9f6f0e543e648df827e237a79bc6590caa179a65ac027009e32d4121408b9e6e13ba043c08b010e00827d5c09b007600327d3ccaf078a07aa684c1991a1118e631c861f0bcd3e765ef8b3102062b9a7b4c3e305a53d5e22c80cd09b93d567c48a8d014619046bc4c8d87c61adc6638c8c9e9f166c28885c09e8f05bc0bc80be99631954278400d801a32c279ac00d21910d2600683489e6300347df4f21801a3da2728c00d1ca13c7e006900298bb003462e42c3801a0b0a78ac00d1fd102a600680a88dfb003437e421d801a0872667c00d199d367e0068d9e851f00341474ef7801a3eaa738c00d1e6138160068f1481830034060419b801a066a6c6c00d1b1936060068d808bcf00342f34021801a008239cc60b009e009c39c82431c0a0e4403e4e058bda38143774739809e17b401387350e721cc43798221072e01f272dc04f1c6233ca70ac1031acd06e60dc84ad0b0e131c6db4d138a2e3b3a684c027009a01f23bace150eea43ea679c04f21d133a62dc858a8c4f189c6064ce18256338c1e281e89887140c32f8b850a8e3df4276869d0d3e30a607b846e9073167406388391db923360e9859d1bc636dc697486f880a0f8467481de90bb0e4c5e448398a0a20662708f5509b9030e1e983c9068902fe00680b7018502ce00680bf0165204e85d8f9c8e6f002439b480b87c243ba006c80b001a20e2374c7651e3916a61cc84fd0b51178e1cc85a9a19e439a227c4fd0b6111361ee8393084d006e20c86c8801b006c209844d001a0c1c1f98cf28037178c227801b1f4d113e757800c8037113c40588130826178c00d88190aee439461480d50b521b2c34f885c8b531ba42d4886e889f006c22784f509d921463d390da8bc70d84006c44d1932202c006801b089e13b428088cd1cb5177e34680148bb3103442845d1873a353200ac4130d950036006844d07e6343422685d9002a437c6a1400d801a006c2268c210bbe17642e885e31b1630a600d8f209843103c17c8d0885932e345fe82c9166121762d4885c91370da4434c7e10ec6439a428c39d1c25153617e84bc889b113440588cd0a9a2144280889a90a3202c409854d09ea212e81588d28fe73fbc3d447e587563bda226cfb7089a33844058813001a3e9c3f985a9100a2142006c01b001a1f923f9c5a90fe51136226854d0bb21744799444d875e103c17e84bd0b52177c2e8864d0a9a113c226884b0c8e310c6108c2908ee14044344ce1875e0234184854d0bb217440068413193a08d478f827886ef1f5c1bb83d885df03b41774af39cd20da2473c5770b59211e1fa863a8fdb103c689454d80363cd2228c47d092a2bca0dfc51702763b3a00dc1bf1e9e338440981bf08a2006c7db87ec88a3338440981bf09ea15343f68451108d1536226854c88a3338440981bf09ea11442ab844f0cbe13bc7db80d511cd33860df84f50b363d1c6704cff8a0a2f820dfc1bf1f6e17442f186830bbe19345fa86470b52212a556c30910eb0ebc25e41bf9f6e06fa42bc303097920e62e885e30d9e3f020dfc839037e2e5a41cc305107106fe41c83051072142484788130bb2174431a8451037e204c3678aad10ad06fe227844d07e6104c21c88570c5e2f045e781bf21c1215e67f88689073114441c885690c70f8488b48578c9e114432f85a91026155c2e885e310a2218c2d887a9194a344442b8683060621d2431c8130fe6155c43185b10f4e1ecc3a1876f21ea035406b87d3108d39661f98e5890eb21d43208f57075239c2847c83908a1238e064872490eb43742d8483d811e04722a6c59f10e912f61fa843888a3153441e8501097a11445eb44bd9016204c227844d09ea238c25e809100363edc2d487ec91c7153441ecfb71cb5114640588130a9a113c226856117c21af4228883d11c6024c25e4ca1880a423a5e4d0d519423c7240cc5a91031006e27a801a955b11345568bc88f0f0f84879401b889e005400d878709d944662428af4919b11c44664d479a8e109a670ca9f19c1445e20184289fc716145f64fa78b52211a21ec39d087938f62058e3c907b15dc2b0883c9ce718a435848dfa0961e5c29348cd8b161532462c39507c6344473b87e307763e9a452c685174121d606384dc902716a443a88a507c60fa446f8eaf102522962d48875114a3abc46f85a910ea178c88b88c507f21adc3f1876f21de10ac46683851fc60c6c739511791be44561ca8e9f9d3e10aa452c813222a229419485df0ba2178c342864d0c8e2fd288ac5a9193221d2889c4210d9d4446282811e9ccf09f47334dbd861236f2887ccc71e39443618483a9088144162cf80c703d9440e20f8f0c9dbb167c76e50e188f22b82826c1351bdd339e1f48ce71a213f0e04781ca955b113c5ea8aad08ee2fca7d4cd1d0b6121be40c886f02be211a0dec34d037a0d1a7a3c5df0ba2113426d84dd056a1932789ce5d0f513b562cd8ed49cb716a44344e3987e6396a693c3ab0ef515362b7854c8b7f16742df454d8a9a2ab45f1454d8a9a11dc2268bbe9727106471c454d889e2f32228c44f08a215323f6c4f709fa21a43f687f28e37168c204871a91cf349c428481f8ada349a405c59b19c217442f18683156516a6227844d0b52239c405881f1e8e2a9c2398838903f) (ReplayFast.packedGroup 6 0x21aa432c5db0ba6083c0058013041a025431a82728a73107c67641e183c214e2417c2950eb502ae05588b3118e0e4c417484984fa35da374c4130ba6179443283f111490bae07482ea8dbf191c45045398a7220aa344c59b211d14e609f88148323083c009801d04260634759819088af2e045dc832f0e4511363238848869302347dd42ed8e2232947aa42038802100c45441f39a22331c22641e1827204ec42940ab81560e241c38834815720ac1c688b6814b02942e985e50d05029600c800b03e6004c07e80a5162a034c1a480ab176a080c0f0841521422cbc14783951cc22202147c87901ae229a0f0c2030032002c0098349015608345be8bb51566084410983d903c22d2c19788b710f208f62029024840700640058013069202ac1068b7d176a2acc10782110426105c7b283d903c22d2c19788b7073220aa0f9c5d30bca0e7c34283510746083c10881f3082a080c11e865f05d908f62f085d304d20b845f7864d17f619845fa4203841a2df4108820f171617842e982eb04d2099c5f78ae50c9a17b43058bf50c8e32d20f9c0fd03630c2c5d040ab83a244a2052c0a503e602b40d880a3003a179410980ab040621342cf8b790b320e9c76685208407028c0d880a503e602b407e82030fa608f41d183a708ae035c147445781fa1a2211ec7d30832028c1078013003a084c1bd837916461a7c07f80d7031a2b5c8968842840717842e9820d224e1064009801901f634bc2e9820d07460dbc7d6830b1a1e44ca055c0fd03a6428454f8aa3151e099c54440a5882a07cc0d8820f0422197c83f82f505da035417e8dcb0d1a304c05680a3003a179405280ab08ae080c11e88428407080c2d185a511d221ac28ccc430957160476a4457803a179442f823d83a2167c7f342039f7210aa055cc13103608f48248834814b304c16280ab015a0294051820f0406004c00e8197031a08f422b8f1902be1c7c5aa879d0ace057c2d28c1b0896146465d853888af304c147cb79108508f65bc886a83e706c40f9839f074e0e8c4488821112e0f7411e8c1310ee1ba464f90d520fe227211ec1b103e60e8c44b8419073e22441ee83a710420d44447840308461d943b487430e1608f4788889d0ace1f4c69780d502b60dbc86581ad0d9604143278d391b760b3a11ec88f01fa21dc85080d70d1107ce0d880fd03e6223c11e841710ee428406b8b22847b07cc0d88aa301fa33b45c8830b086a2ee20f9c20d03622dd41078b830bc2174c1098351058a10547bf837b03e61cd4398821f224907ce6e0823f047a2ea430586df1b8e2ebc2558ad6836317842e9864d070a083c10981b108320dea0d8c1b1070a083c1098ad31eca21dc0cb80a3041a2b8c44e85a503e611c4049826f08320de40ad828f05fa225c202839503ea224464f8ecb0eca3284424428f90ee03f4106888f2142035c5968b1d1c662b220f9c1b1070a083c1098ad31eca21dc571889d0b4a03f40f9828f111e428422b428f841e2a741c282131eca21dc2ed85d30bca10547bf828f2012056c1ed840511333fec0fa41f38026176c1c281b115a62b8c237820f04263d9410883511e4a10540f980d51fa907ce1c2821303620d441078ad31eca004c2ed8ae308de3c947bf815b113221dc44e85a50d1a07cc38f8c9f0f3a1d9454d8dc10aca14e254dc4150ba6002c39a873120122a6c10f8f4308ba2f0a804c3850ba6083c108889705fa422437c82ec9537083454d841519da0f6c1694f2590ee03f4106888f2142035c5968b25163a3c946e04ae384263b32569c1b110420e142e985e504260834569839711220fc48044ad390420e6444b41b183622b4c07e800b00262b8c04a8647070a176c5fa8e171f992b8e57190c2a2672e74898c29916e5430e323850117b52b8e05680a309ea041426f8b790c8e13f4571887109663b525bcc00b003a2d1e2cf87b095a717842e9864c90cb2a7c676468986162c820d8c385041e1a24432906f015a083c1098f65108603f4106815b02fa21ac2d28ad3068a06c47dd8b7901fe07cc38f879d168e0dec3468ea096f32a246768b47881a10541854ad3815a0fc442f8405218607d2432c689015a08344298ad30126219489881b102fa06dc435856516f20cbc5a35131870a382610782131c112b4e344838500160074569912f82ae0702569c689015a0834107838504ea3eec1098f65108617840ad817d10d616945698299225e2b943e88ae2a25f18a442180ff020a07cc39086e50ce12b4e056884301fa004c106801915a603fc58e81f301f6327c17e876520ea217a896c20f0426167c66a81eb03620f141bc468981463b2c2e985e50d1217841068b7d053244ae3268bf4a25310341fa8ceca24f2dd414c91258c9a2ec284ec30f2139089e044822704dd39c62b590e285e30bc473882eaa24700dc4a9512188ce3d22221c55b0885447e54581f4a23b1414270511b8cbe0bc2879c15f0ac60a8a0fdc41b01d207ea874c41f0fa6338c6cf50e18ede1a427cacf511f2a1f8a86ec5f51a45311632f8c44a193103c17e8c9c8e031c04085508f8a0617027f4c3f50b3a38fc7f481e8a0071a6c34a85e69fdf158c7b94fe9a15e3eac6f84e8d8b463a32664c3e319913f0620890a481e70a1c05c80f301413efe2b983990cf51c3636684130d8d06be0d7870d084d)) (q (ReplayFast.packedGroup 6 0x2e8c1358ae7004e17dc002806700d62d9c5e9852f1c5e2faa1a7cba31cb62fc41358ae704d22edc6f3847108fe124c5e98beb0f7213ac6df85430a5a2ff45a6834f16cd379e72d8bf1174609a45db826b15ce009c0278f4300fa1bb41ba8de717a53d0e0d481a317d636fc5a64e5b9cb62c5c26b866717ed396e06a8ab51e6a2b9c24a81050cca396a79ece6117d53cd65d18267176e1aa45f58f259b66300278ec4eb16613b8e26b8bf69d6713945ef4e9d89ca2ff274dc4c917ed3a5e1318ba29cff1aa45f54e6184ce1aa45db47758eea36c458b8e359f562d326b9cd731a2138c61cb8e4716c5375e1f68fbc9b3b0c1473f42e588320b9242ec59f1ead110e204844287bb0f7442e4887827e337a2e8c487110d0dc620a8370836710342e840418366010202bc47d00ad18fe324863e9a8f0a647ac4207840e3a5a696c40706b534066ad8fe099a7013c718436b882a0daa5ffc3bb20d91c5e0e987169767075471a4b8987f23cd21b8c2ff06e12d8e1f28cd2963b0fb480f4b13875a40ba10ec41904392a6e28284f09153400c36348a786461a0243ecd470b590c86190816f1b3921361c58e9a8e0b0844109841307b11b0e1fb81e08c230eb469640ff8d8e03fc362435784222aec10983d9041a0fd41f886e9109a229c219845685bf0ffc20e8419115622a415ac38f20c906560b38b68831703fc5ff818b08621ba20c5c41d031603fc1e28b9f19323684185418b81fe1afc5fe8419083e10741078b8907fe062c5d98357204a231a0c5c6cf070a083c5c48013003a02ac4558881118e217c1ae835f07de2d8c163818b0fae0eb4688855e81ff1b042f085d3041e06545f98ba508321b0c07f864d17f209a47308b1281ff083c5c782df0d8630143088419083e06545f9820d17020a4c07f8bf90bde09ac1348ae91cc232d207fc2b516321c145748305041e42841348b331cc203fc3ff4195974a08345c0820f171e0b7c209841f08321b0c602870515d2009c54d819501fa0c2c850829316661e84081872717c2379c2728bd48e0b083c38290a104ce2ccc73087ff1152035c43e4705841e17842e9830504ce19347308b1317f11a8e3528bb8832b08345c08611002600740278027153601ec6b386ed17aa1ccc38286a316d22fb42a181949537121424a8bd509ca2f82058c02d016235b2547c5db0ba642247dd80910c69230655d8cec82030f8420285a30f0e10a40808ff6917710741ec48b387be40f244ec57b1a8120ae46384071155157e0f088b6884f3a7442983f1112d0a3e2af8f7283c302ac1c183e103c223047a887e10fc61d8c3b790db115a43bc45d85a311662a6c43c41e1a1160e0a055c0ab051e07842e9800b003a179410681512001078605581e107050d360518724851f02ac1c181e101560e0c2e9800b003a1794109820d02a21a0c1a6838507ee21c45b8882081570e0c055828f084e0e141d0906507fe3c345474427870a0f84213908b07fe10147868878851f0a3c055857d1056002c00e889d04d6055c0e5489d8afa174c2f286851a0120ae2e985db041e0834138428f841e02ac69683c5218a3c345479024815702ac1c18b1d070a0e3c1ca882b051e0a4c44e4ca188063dd244ec4210bb6174c107820d04e20c2c0468fcd0c6a16046c98c8e851f20ac2ed85d3041e0834138828f111e227444888950806352c8378cb90eca056c43b8c9f1f2d0a3e1f083051d3a22ec45987fd19720a3c8238878905720ac6eb8ca09d3b0fdc4294dd78bb6174c107820d05ee09c2650c20f113a224444a906f1fea056c43b84050b4a3e94650482b90563dd47c984050fea32e43ff486b880a3dd2415c5db0ba6083c10682ff04e102ae1c180ab0a72375c74e839510560fdc410886b1f26100c3f48e4d10493a7658e83829c130bb43b34dd787062e2e1cc8b1d87c23b8c21540ab803a004c0c68421163a2e2c1c28e0901552e2e1f08f5f07c21dbc38c8f1d1f02206c09b8878963b37843f1876f08560074009818d041e0e148378853151e0fdc1cc886a90e33f4467d41e183c21c8a435cf751041216628b88de90a7084c10688159b260d121c1c38310d6205454d8dd6902b2c7440a839916fa210a1c1cb1d102a0f8c1c18ff910850e0e20f81d3070617842ed85d300161794109801910a63cc4326843b01a635e2429c8530806304c4264383963a20541cc8871070621ac86790da87072c74438881507320f8c10782131976216454d84190d3e210c1c1840502b62e2a730cfcb18092c7658e8dd7997621626bbc55b0f9932ee1c78b149717168c88f4b1d963a21ac0be8b8b1086101465d885390a6346e1ca90649977083c1d08579078a34b25fdc3e3072a2f0e8878d1097172c74788886a963b2c7465c8842963b2c741c28b7d880a41925bdcf51165b346c86d4b1d9c12056c2d2840507c62c744298395223d2c762e985e5041a1a0c28b8f510ab60d2c3ee81351d392c5620090649627191c44a4b0f8016006406988590ffe411444a4ae3a2662c4c569d131161d0bae2008403151e0bac45441f383e60eec8484ac9861e4242559c5a31159109e5bd84269547159c34986ae8a73074c29c444382ce110a54ec3e11bad2a6e20b820f0426061c79e4a8f880a100443e467b8b46239a20dc5730cf50bae107821108360baa474c8590d26) (ReplayFast.packedGroup 6 0x5461318b7f02a22ff46008023178e17ec68782930eed01e6022804100f22fc20a8c04117e201143328bdf00f312dc79e404d80822fc43038e9c808b01045f88023178e0114573802900ae2e8c39a86ef008a2b9c0118bc700822fc40268beb0d5230045db8c05196a10dc0278e230a46065c5a6834104ae0ec45c683510485013e0278204809b1bbc0118bc7008a2b9c0148c0500f2065c03e804f009a01445c68b670c4e2f4a03cc6ef00822fc4315815117a605a45fe866500f105a60118bc7008a2b9c014804117e213ac59891091d6505463be8023178e01142308ae6808b01145d1407999d22f7a022c04504b22e32022c04500bb3a5c5bf404580822fc45d1804517a6016c011873504ce39845db8beb1a9e2d9c2a181b70372162401a872480af347c79f40459746008c5e3803300822fc42f58267176e01143be877f0e621cec110838b1b8101160208bf100ba374a020c041008a2edc1348ba2808b1ed402280570dde016e68f80231c8a2f1a02bc637171a013c0118bc7008a36c45a68385005201cc794910700fa01ec5f58b67032e049c3dd8bd300ae2f7c7ce8775001606446ee852d0efa361a02bc637171a008c5e385f1096a381c11083291a063002022c023178e11c423c8bd30c32385c600402f88f243f2011c02f17e2008c020cae704d62e8a017c0231e6a2b9a011c02f16fe008c3398bf0805f00bc0118bf10bee010c0208e1917a501060208b8d004618dc5f84041805e008c5f885f7008601045ef84af08b90106013802f00462fc46df8beb0a5e184c5b387d51662019c1a7402380462e340b48bd300f211c4039804117be01145bf81a504a201a40368bb716623e745b380571ac638ea022c023171a05a45e98609004e1f5459880690349010603c8471005e12b426584c917d62c5c5fb804116fe38cc0cb824e8083131c2658079095a008c5c68073005e010c0d28251002201b40e487b102a1008e03c8471005e182c01180450dde1bb43988d6f038612b424d84cb09922fac5e98b1717ee016c10f8b6700822dfa0e1c023049a070c5bf424d97be011437687331bfe0b143778731004601cc01387a11cb62e8c1498667180a2fdc21b84d7022e0c2a022c04f00f211c4039802f008a2dfc0138cf300fa065c12684ad17d6093e0cf8b67024e010c26584c70f623562126cbdf1cb63e72022c1c3004701e4238802f176e1ce45d18b7f008a008c58b82ad1de23002022c02f0dda1ccc6a78b671802049c7788c990089008e011804f08e243ec7948bdf095a2faa0d2cba302d22f4c304820f00f211c40178ab7034a2ff431082dd04ae093c5db8b7f0d52009c5f584ad17be1f54598826101fa041458b8fab03fe09346ca4261804e3c6a0d2c1a517d609063548d3c834b01e4256866517bd05a60b48bb704ae2e8a0b4c079093a39fa03cc02f196e3002017cc01048205a45e9802f176e069403c8bf1169a36cc5738605090a43f479c8b7e848305a45e9802f176e069403c8bf1169a11c42598ae700a217120b4c1a5093a05a43028b7e82d306940b48f2515cd06e66b08c0d0226187c5ef816b8cca2ff20b4c16b005e2edc03c8bf102d22e34120873882d300bc5db8b4d00e601e45f88d5d0e5e1bcc0d2849d156e33340388b670a76441c79381691f3a1394269416b805e2edc0d28ba300f22fc45a686090c16181c5e98b8d17fa12741278ccd00e2096416e8b7f16ce14b45738d291aba01340cc812106a205aa017cba300f22fc465a8ba3040a3004164803f162e070c5bf826105322b9c02781a5169a2adc01790fb1a122f7c0dc8b66805f01e45f88b4d005e1bbc39887a1043e0a4c6da8bf68593070c5bf807917e2098414c8ae7009e2d3401781a5156a0b2458b8c010c02117424e84ad17a62f7c30687d519a643ea164c1c316fe0a645738c0100f22fc45a6802f034a180422e84cb093a2f7c5e98e5b0faa2cc214ccf25034909860e18b7f174609041338ae6848301e45f8804f090a12545e98bdf09922fdc120829909962c5a120c07917e22d3401782370f421c9c399824109ca139c16441c384c22e8a0d2cba30da62edc24f807917e22e8c3698bb7196a2fac0d28ae7169a009455a85ed1bce2e340278dcd18761bbc376815b0e621ccc0e1822104860ca41a883b1086e30126f3cba30da634f612b8bb6996b182c10246d380f239fc5f845c58da643f224fc26116fd081612b8b8c834b2fac5d180791cc22fc20b4c49509ce2f7a03ccba3034a2d341028079093e2f7c5988103004a012c134826504b62edc5bf8b8d1e860cbc03b86ef02d21cc45b382210f7617145e987d588fe385224fc4cb04d22c5c5db802b04d62b9c7a18265196a2dfa03cc079034b09ac573407997d608145988b4d00e6012c01281a504d209945db81cb16fe0cbc65a8bdf1f3a124c03c87d50dde2f4c398849f044223f42f78ee3022d32d6598804b09962c5c88586ef0e62087c74d47d5809601e43768d6f1b12096c5c64205840a01a45c68de70f69081610287b596fe19ce1328ba2840b2d341028b8d0c6f096c5d14205840a2f4c273834f17bd08165d1826b15ce00bc1028ab7088e184c1a78bdf09962c5c2748bfd1c5e1f542418beb04d22edc2648bf70bde0a6410f8637196a1c9c3da83550ce62d9c6bf8d3c9c5f068c1348bb69bcf))) (q (q (ReplayFast.packedGroup 6 0x2ac42f83ef014a028c7b140a58026083405283ad084e0d245698f5b1001029600985d30bca229200cc019014a217c46d88810b4606441c283a7075a231c45b830f2085064646d8013041e083413783490126200446784f90aea3c2c2d888970db21ea2052c0130bb6174c107820d04e20eb40f040198016004c2ed85d3041e17941068271070a0e9c00c91030d420294011414f87c2158462f40a591d20f8474140198bb61794463910311aa1a8434980228017064400980a5001610041758b0e8017004c374814f0016006444b885f118e10244408e4d0346034c822414f840620aa052c14f00261ba4052880110be002c00e8a8f074e0e7c41a8b41116d053e00980a50016007420281c310861fd454783a7073e206c0a7907d10f1070e20180a50a7232e40d188250732004c3748feb07f9068e00985e10ba6002c10680191c9a1fe4069864d15c5064600983ff0bb6174c2f28213153e3cc4452418b880a0e6483240ff80261ba202dc5771aa101561fc8da080970f44364401380b61a240258505032203f42f085d3041e0834182864d03722e3c5c08be117f21b7c33384f717e609a41358bb915d2004c679810f0dde3d2c58c4013841a2e0401385d30bc219345fc85ef17c2083c5c78abb00262ccc02a8663031633b407f83fd09de0ca416b8bed035238b20b5c56b1e45016e0258305009605ac0d181910096174c2f0864d0372016a0d1c1910096174c2f0864d0372069444b864703462a320dcc505018e32f20d2c38310bd068e3f1876f0322068c44b8d4b111d068e2e985e10c9a06441f681a31af21b3a0d1c7e30ede1f7c3a080a305423a9c1de8429115505ae076816a83230c24025416b841e084420e8fd482d3191c65541518856331c5b1407d8b4640f203cc4fd21e101767348d10809f15646a8404b80ba0bdc03c807d009e012c02dc0ab0d9d012e03c805d009e012c2ed85d30bca084c42f88ab00b6236c402888103a6107c798908b0abd016e027804b115601742f085db0ba617940b481511102362c06b805b05660ac46bc41518426074c0a8853882d301f42f085db0ba61794360841f1b163df20a8c2a7056635e203ec05d009e012c03c8689217e13f45f0807d05ee22ac40288812146355a03ec20d17022aec1078b8f0bb6174c2f2821307063fc416f8ced054e3cc41598b190abe2fe410f8457204a1c9c1c284010e6610ac11f876b0c16183c73740799932017602e804f061601e403e800b0422004c00c841d1ca222441ca8ce7077610042029091112a21dc65c882082270e541f187c31ad20eec72f407d8ba6013c02e85e504220064185841d0026002c72886850c8e1784895407980ba013c18585d30bc2193444b86470ba6002c10880130bca006420e8e510d0a2fd202ec04f0616012c02e80ab00f1017602e8079912e3e4c42f405d87063e4c45084fd0f0e0172027c04f07e60fd41f884350866174c2f0864d041a2fe4323844d08ae2242027c7050bc2174c0278ab106061932027c1d3009e191c181887680bb304c43b404f85fa07bc209804b0bc2176c2e985e51b16013c06b805b952633b202bc5811a81013e02788af09fa168c8788303111d013e36683568097012c0278801085e10cc21b88c0809f012c1c2804f0802100c20287ff0ff61fd43e98db905c20dbc5c2404f87c610943b38ca500ae0e0c67d804f0d861fe202bcc990ff201463238d70809f0f8c2128767194a35c43888211041a190432387f9058232640518f890705012e027880107c6014402b805b009610a432387670ff23b8464c87ee80b7101429c87f480af214c3f781d1204a0ffc6764051842200641e280130016013c02880571ca21ff43fc86470616174c2f0864d1002084c5d8804b070e0e4c20287ff0fd20b6c3fa40578ff2191c2e985e10c9a200405586cf17f10146027880105ee0fec3fd8be50705013e02784350bc2174c181864d0ff2191c5588704809f013c1f8906a809f17842e983030c9a1fe432385d30bca1a14645404d87f21842025c7c30ff901161f185770d1501062bd85bc8053048402986d0804701045f88023178e00a42478ae700ba01145db802900462f1c0208bf1090e2f7c23b8bd3009a122c5f5848f15ce012c0db81bb16ce2d346ae87270e6638345c682591745012e0228bb7005211c40118bc700822fc42438bdf08ee2f4c026848f15ce01942458beb174609640898b8d1b8a02545a680091aba1c9c3998e0d16ce150c27387ce808b01045f88023178e00a42478ae704ce2e8a014c023178e01045f8807915ce00a402280570ddd0116020802300f2011402584bf17be2b9c5f8804f02a205aa027c041008a008c03c804b097e130c573804f176e2f1c5f8833d16ce150c0148bdf22122cc403e90fb032e068c58b81911c69013e03c8ae70082012c5d1804f17be2fc43328bfd00a21bbc02d849e80a30104022802300f2012c25f8bc715ce00a403d84eb1f39012e5d1807915ce01140118bc700822fc402586ed0e6635bc87f8bd3094613942738beb17fa2cc470d82411719012e03c8ae7008a01045f88023178e014425184e708ce11a45f58b310096148c7118b4d032e067c3e38b6680a3008c5e3807915ce00a40208bf117a601446e980570ef905460258f1c80f32e8c0208bf102a22fdc03c866717bd) (ReplayFast.packedGroup 6 0x534475834f11ae104c1b788891ab60b7405488bc829b126c1b7853b0a9636e43e9814d01360334052414d8fa636e40c080c1029a43dc0f283f90a9d154e1cb82ac8a9f0d3c16e88b8829b11142238043029a1a1c637854318cd152e2a5834f1105152e75787f68a770d2424d4213842600643674213888e084a1a4c3490f2214ce3d4844e8427084c6dc4523883e1a7c35a44c78d9e1b1a24dc01906921e4c3ee83691932228a1dfc51d0302051467743b98b621e043d5433d803221cc19e884506df168c2a7433d81c60064439833d09ea13f427b87f110ce03ac1b784ee867b0cf443080e310da006443985b10f4e1ecc3a1876f0fa6035407c884f085643d43279061071e216a19ec1ef1be236e421080e310da006443984470a4613f469c80150a8a152c5e642139ece15142a58c7a81c700642258447077e21cc2d080e3108a36e40ad853509361e6c1dc8e7a81c70efc07188610826073c00c88730b420cf422584490936056c0b3885b074a084c3ae868d0fae384c688885489370efc00c88730b42126a071c3bf003221cc2d08553098e216c20c84050896111c15185ad0a76056c3d383850f3214cc34680e28aa70efc42283bf003221cc20f85a10896111c29d85ad070a1e9c3cc85330a6a1a340ad835910b6038e709839510a903767d380e301ba004a1dfc33d0aa616ac2d08c991c06079c1df82dd1172171443d43bf889611242d682dd1bfa1ecc44983bf21c1171620881a28b5716ac2a944c78896111c26345ab839e16462d0855f8892112c6fe45538032380c16e88c2867b0cf400c883f0b42154c29c854f1039154e00c883f0b42112c223853509361e740e787ab103a16ac21d84fd0fd5153e2258449039e37f229dc44b089216b429d87a707721d722a4cb2d1a2114ee225844910fa0efc6fe4341826a3b7219ec33d003214ec1a0888c8a7714b400c844b08920b742c2853b155616846fe453b8032230c00c8037087620421a0c5a10b5a0d043d4453982b636e200cc0190d1114be2c385c28427112c2238212893f13a46f840198d9a00621a0c7910691006676a8557088a112c1a085250f261f7424f801911a213ec4018de10d6e21841ed8da086833b542ab849f00322344222844b088e14943ca87830681148e3f8886106c2211224dc44b088e126a269c6170c6913263e984eb1fb1127e24f8ed4898f059c7cc81590a69130e6db8ed4896f166c0e98f7b01f23df4130865d0a924342251cf7d08c33254130435783ce107c0d142dd888a112c6988d1084270b7471540958072019404a40cb8b3a0fec64b80b903d2032c20f8212868318bc24c4177880a332200cc1770a260d5c1a08461069e156c2b98889096a0062230c43b02ef141c0bb445799ea0e547e8444d8b3a0fec64b824d03d105de2518357089a05dc22b8de3083e3c3440b8573069d05de1ab8177089a0d0425a81d3083e3c347a8908b16e21f8c7c9882d10461dbc6a5880b08c112d67a8908b16e21f8c43d881d0ede202c43f84ad86360e84766444d86ae0d0425b84b506ae12b47a8834f16e21f8c226876f1972202c46444ad895a0d5a00cc8450032207225ac3571bc612d225bc4ad111112d643684ad8ab60d3a22bc34108ae21120bbc3410fee128c1ab834f0ae6156c3f588090b7a05dc2c9854e89470d5c24fc557069d126e16e879b0a690d5e21385070936127c43084450896155c2c08357106d127e1a085070936220c2ce8de30082155c2c087d31b72235c41b81bf11720fe47c6824d1c7d126e2cd8ebe86af0d5c7c14461904e3344418433d8b4a073c22584490aba1d2c19e445f8732420222bc50d0b3a010219ec79b067911362ad883a88670fbc2258449085f1d747cd44278b3635021a0c3411da90ce619c86bd1b59109634f855287fb023c08b438388ce2f321b7c46710d90d5e72b8712869f11142258d311ea10d0e32f8f7c8683073c2ab857b0b020d0c41d85a506810d0e1a187910aae0d26222844b0a490d0e3e5857b0aae111422583430b4a14943c987dd1ea2235c38686cd08261a347568de1070a3adc43643438aae073c1a0c4450896112472b8590867b112c223815f0a690bae1f88d8483e70e540f942e19a2226b216fcdd51a910b76224844b0e950b6e22f8260859315b46888ecf0fc216343b188e685870e3c1c8838b13210b0603587b885630bdc72142ad86521a1c5da42a78b3e030414cc1d119c21662138c3f51f81098e7c1856d1f51098628184ee84af448c53842518a0613b2127c24f027604fc4b1424f93ae04e44c9400b801622a2126c00b1f55021e00580868487002c7a34241801618e211fc00b1e6d087e0059002843b002c8744213801632ba108c00b1fd102ce00580b2817f002c05f400d80160032107c00b171108360058f20840b002c78f420380160d0a0f0c00b18b9070e00582c2834b002c78a40a9801602a20d1c00b0df9066e00587168323002c10e40ff8016333a060c00b1b3d02ae0058ef6814b002c702404d80160302010c00b0335007600585e680270084005c00b009a004c063800b009a2de2009c0a50b3a0744009801d0bca219428680411fcd029607f80a4809b174c00585e5009a1a140098ba080331674735400b80261ba40d2801900160f8481040a5802640ca00cc019106a2dc442f40198032)) (q (ReplayFast.packedGroup 6 0x4ce1f6834880fb000c099807d1502269c01b8a7307260f8c5e18a2480fb04cc7bb807c896b100450b407d896a000c03e85910bb70f8c2d5c5a3069116460e18a5a896b28744ba8a07096a352c3b3871107c61aec64c89b4896b281c2018f7513f5083e4028a5a80fb267c4c583e300f90406080886e8267000c09989a7006e29cc107840f072e0dac81f83f3050e27bc0e883d9061a42421b5c0371492191c17e905a841f000c4d3803714e6083c524903f193227ba107ca630006054613e8f930c8627ba099c003096a0dac2c88c990b46000c0a8800305fa16440e885a3081e12f41078079026628ea2c8c5a30b220fcc17c84fd0b5e1ea46528ceb1a2227644b28c9b041e27822c8c5a300f2157c4e1444b8ad6112a226cd1113b10dae00184b512ea0dac17c844c896b000c25a859119320e0a2c8c5a3100a273c2afc4fd1ce112d64ba836b060611364ba8577089716145cc436b89fa226c4fd41338b4613f42d787a9194a1e9c64f807907ea0e74099828706d603540fb83b30d6d11261228b9301aa3ff21c1c5a3100a01e4516420f82ba13f438d41e18aee43920e1c0d7103d054603c8980826728d4789867a81df15cc7238de081c7394c2ce81d10e1a3b242cc40b99966330c76581490b2602e40e18d2f079a04cc0f040db881a0e8c25e400381b6253400184491221000e001892101b625341c180e311fe107c2ce844b1b721f4c6ad80ef089a083c0a8892c870712d448880031242036c1c1894c896b036c4a684b5126e100c7ba8c99125912d606d8f7684230fdc112831b1029036e001892101b609c448840db8006248460983ef01b6000c49084110b1e24dc5b888ff1972068c4a38407042224b467d827d0fae1d6c186830f12820fc458942118006248420881a3019e0fcc8458723128204d41d58231024340547c883450c9619e206dc0031242036c4aa8121122208442ce894d083e038c6dc87d31ab623fc226892d089603bc107815192820e4c0a8444b80062484108894d1b721f4c226892d083e356c49b8d4b0ece32940548b6312810486090894d0893000c490838381c60e0a1a7c399070d048606d80af12a9036e06d800312420d3c4a683e3182624dc20181211eea332427a90bd12590d3e001892104e2036a1a4c34f0d6d04862018d5281b7222c48840038006036c2d1895502420d24488412181b6168c4aa8121129a111e17687671ed1048606d85a30242255206dc00301b625542238349869225341818e58888f2444223894d080a112449b844b03ee126606a834288970fbc7fd44499c12352a223c911024304841c1cb7111fd048636690670005036e1c180db126e169c7bb80db126e000c1f982f919d6048206dc0db0707244464c800285c7014c092c0d90055036e20580030526201c6488c9f03ee07d406d80d9005604863d488ac80571c440154003925a0e0c090892d0c8e04944aa85a3000504962ce8e410d9a3afc2688bf88007000c49b892d0c8e0fb409083f503a207bc1b48d370fc213d427b876312a216b46e5865f10ba13c42a38de905c603fc1d28320800724b409081d9100e02bc4aa85a3000502be36686888007006413e840b07da073c1b487d70fbe327c3ad874103ee07d458e87a300a60364092802d000602ba090c92d02420e0e435894c8243244449683830242422c4a04383925a168c4aa859b187e140c32a86471eba028c8568d78824324441f58cfb0fae1f7c3f087410dce3e0409a8121126e0e0c4aa86cd1a550e0e67d834f8fc21d8c4564121993e0fc40e7840b04fa2c740fa875b042a0c341a283ab073a0d3a015c01907de3e040ef81210056383a1a7c94702ba23fa1a4cbfb12823b7c0c588fe8427056c2ec40e3997232ec4a34019803215ac00c80e30b420d241a788d704260e0a071c0e3003207342af443387c22d3a1c1c0190ad6038c219834911060e0c25a8888888b10641dcc69f098d0e0e0718019039a16421a4c4130692038c00c81cd088a112c22485ab1bfa16841c18f850fa603ac0d1880909fa0ee4470850108b22ef21c1c01901c6112c22481cd0b5637f42d083490866111c44483b9110a15fc1c143b980321114223862f09ee0ee424c43498b560d24071843316e220721a4c01906c20d240718b710fd5174e34f85d8886700642d180e3039a10ca2d5c56b0031153e67e8cfa8a971954005436f8c82447219ec3e102ce169488f418188321a5c36541638a363f7200cc01902c6204401b88c32116038a0b1c43b0032058c46e888d080a0cf42d288eb0302419219ec0e30892112c0e6875d0fae00640b18f5111b9058e07183ef0032111419e883f0d761e5c0b1433d81c60fbc00c844508961c8c84586b7026a230c3ee83ab006e1e4c40885250aae15bc7e188e481c700641b7833d06de0064071855b11d615cc41f9103111a06045be453b88ce1404276433d91ba0dbc00c80e30ade23942b9883f10e6155c19e88c302920eac647433d80320dbc439904d067914a636790be8937167c28781d1224221742cc80e101ce14740094085811238940428012819b02ec0668012870f191c6eb436f8ad6038a19ec4450896344455f852885bb079c0d140dd9dba031c2cf81e7028203720a6c3871629038e19e80e30299060600c8385071e0e541cc88cb11861de441f414d8032) (ReplayFast.packedGroup 6 0x29420f86cf098e355c34d8695047e13a4324845a81eb326437486dd0f661dbc33985a708560e143e9841f0ad603c407a8db9014a033c09084590a76140432c84df0c921a5426341218b16197207ac0f101ea0fdc18e820d002608c406781208dd31b743d9876f0f4e327c33985a71eee10ac1cc838f0dd212b44ad8e8d12ad1ba64d78e8d13911b7e80387b28dbb13f446946db8c7e087a369c69f06fd1b461c586ae8d8f17e431a46c38b4616b235ac40320e11aa60ea889e8d2313b4660823e884b05f421246378c6e02f4009468b850e22ea325c64b20511a1660488fa8d030e6450c467d91e2323448d46758b4e15ac32ec6cf17d9192e2cf80d110310b0e32582c30cb919ce34385a70cc31b3c601465d87320e544c7464b858626641cb8a648c93192c324801c8c6f18dc009464d850e0bdc15c46438e0216c231ccc6b0ba2446463142c982760b2231bcd8d014118ae28d868082e305ec0b84627879e356c6c6446b8afe11aa2efc64f0bbd05c60b88012877f15fc00980871dd5088e34f8f00834b1634767418587122b22094c3bf196606940608185014a36341114017802e04a471346258ad615cc4d3419b9c22066a308c70f09b5183e1cc839513290b76008846e843315ac7f14217842e086416e460b89e213cc2808f78896b01d457542039f8a175410144a3861e0e2c8214081810219f4312446382da34ba023c5cf1bc900a602380af005106d61f98303210903ce2cc867f0a4100a6023802901e606d4001444f880a113a0dacc13036a118c7c9861107c6197c17687670852424c25a446387c6146430789b4836b14644f38f931482166c20e865f1b96140c1288f7d00d6188c2378de121161f8453586e70e923e2407f85ed014611642ca40f3805206d4079444f9c1210a20dac4630ad103ce305800314b6279c1f780f3148202b467d86471d6903ce30589e701e6182c4f38003008e00a452d81b5143a035c76a858114fa128c27d85e30146113a0dac60b13ce000c0238029083e36e43e980d50c4e16040da903514fa13ec3178e75089e190405182251f21189e76a80468c43140c3438c348c1700a40238edf19320c2c84d40478c161084023460b9eee011c2b480470052118e65c90250806182a0d1c41f0346051e1fd814686d733ec6d387a2841f033468b4151875e215a023c04702a2000c107836b006e0be484d438389f61b72107c00308c60e0c27e80031826083c2d189fb1f2626d2107c5af218e083a30bc5a3026517b66e58ec70b310e0e1fa83828b930be4693446387e60e0e686802885bb17b42e4420f80f2270a0a8cf77008d03ce8458a6a808f00a41078047000603cc53181511492000c01b8a7307d2289453180d7193227bc67a87d70fba1f843a886e71f12028c86f83f314c629ec696830f071609ec199821506060ae2079c00301e60e0c50389fb04fa3e4c1b48463136903ce0018c990bc203ca117c3ef0b55011e0018047006e29cc138908b13dd011e014822f008e3e1c7b38675180508be65c846500060b74138841103461f4c1d7808904ee09bc30b803d045e3ccc56a42dd87e64212023c271082200a40d18cb908ca000c21b843506060b740d187d301aa13f43d7844f0146011c8458a34808f0224656820d0e7a08ac30b8e1708b2011a16ec9cf13c2270c13e8079080e0fb41b4858f0fae1d6c186830f16262762107c02900062a0410784fd143a107c16e88ed13cd187e2098d348c1305240e240f3939e20144da40298c1201f407983e30052304c30789748053262c2018d4b0ece0bb44b280291eea2602308c3e313f6183e2028fec8c133e5407946078db21d9a1afc35f004512d620284b48053352c3b38ca50a063f3c3208d708033006401442078032081a2e4c0190b9117b600c86da8ad3409421fc4050806281a079c0f300fa267c2cd80e312ca30fc3668ebf0c9e13d43e0843f130103ce2b480f28bc735e474287248947001480284a2887f0c0c21f444d9af211343924569815e01f2079c0f316e2279a227cc931f1103ce22780f28a4f193c7a6444f81c601f2226d0051d0903ce03e80f3089904c62f984d281e7140c22785030b3a074407985730fba1b8c621865f1b96151c2cc885d1efa1a3407f86af025e04c41c28f7e889f19043238fcf148103ce2818d110d7229ac1f68f07148203448148fcf01e61c941028e8501ee11a4130444d94b616740e885990a2a140c2b9844d148209f41b4823b0fba028c3c9872508a61492226d0291f9e04d43208b290a4d01f62f6844d00fa000c30485e3133e181c2018d4b19923dd43b6864113021d8c068844f0b3e3e842b489a28c17100452a45e3800613f42f1860a8c1b101c84e460b889a000c27e860b06d21f843b190bb0b61182e226860919322902304c44d00fa18244cf8ff10c0d182603e8c1300061134304800304c713f4131460993ce273c6a5876d0ec615b422746079826262a300c4030d21113622685ed934e000c2c28573006e179e3438be8889b01f422685e704e225922f3c0030bc313f4476444d84e2000c2f08b71089a13f443445e180062dc42bb84fd21ce1ea43d687ab194a1b9437183691386178434685e70bd71aac33086b28bcf19bc31789eb060617962808585185d17867d6864f0cde18a41d483030b0a2e522c8c743059d))))) (q (q (q (ReplayFast.packedGroup 6 0x169c0f5881b07224042131c2630a461f4c06a84fd0aee14cc40d83910752190c03a8bab0a02270240fc41f07e2429240ec56b0bc214cc4ac481b8a6626f22a2c5450433025c2d382188a8b151418585a7089515166dc830b083e169c2b58b990a8a131a40cc4f721e1205e1b488f2902b0da4482429188760a4219ac38f066915b62b68559131520461128dfa8a470e7c291465d860a05121aac65d00390b361aa82cc87fb141427780bf09e20ff464a42918522025c5bd8028852320441488421124a169c367830b1aae191c62586550fa2313a25acf3b0969204621088098b4e1b3c27e90528ca71bcc24dc5610ed90db63798926866b1a4c6bb429186220a42189c561005100d601a8da286231bcc027c4030b420f8c02742198d9e0862148c421067d085e3278da483d7074c1b6829107b103ae1f2840b065503761998335042a04d413c81eb03950166184805901d61f4c02cc0dd00b229b464c908b13d1016617f80dd14da287c5218a5d0c8e2364282881110122a6c06a805913d23b740dc80470b3e074424d859880b3102c13e8647039e0fa467d8f5d014e200c3eb87df0e3a1d143ad874103e23694165828506260c4458e80590ca6085a408c0a3018e3d744f44809a11627a42cf81b91b321372403c16f2105200e6528d6881bb10ec18280dc85c710146a587650ece327c0fb82e303e9037606e8a1310d628da400c6471995126e24d8e208b8f141474487cf022d037618285c71d3e0bfc1c9880101ba26346508982900320045178be5138920061c98ca1215232e44c645c785fe1ff2195c27d0c8e1fdc1958d470b8d1ffe22984dc8ffb2d0c68d47fb8b3e387a3fcc59f09351fde762829c8c4b2c1463e848115f50f3e0cb862486f30f3c1e983a706f107160e281c1011e160a026c17902de01323fac08f1e5d1fce183863a8fe3149422984da8fdf1aa405f47c18ae61ac2380c0910f811bae282811f0e0202fa1dac3b50dd518962b3862485bf141416f84dc8fdb10643a18799059a08dc8378e991a991fae75e8da481db03b43f5449b818e141424d88188fd7197c54d478187be1e023f4c43b1425056619d81591f8d0bc61e9831f05e11f3e07380128f83142408e47b981da142441e43e787ce41e23cbce4f0f2e221a3dac793110d07ee13d90631bbd05ce0fd80e902da05cc02687b4844f0bec1228e2505620e9c07280df044e004a3dac08d05fe04520a5c15b0391050e0a1814b00250ff628483fc843f087c0b1428985123a2219ec38f0679082e28b855b11bd0826104820b0eb5170e61f870d0d9a13a42a285c28f5b255c0b3895e8f430fbc1f689588f370fa41f7895c885f145c21747958462004a25dc57b09751e1e020857b0b260ce42e147818f023a9a3c1c5171d551e0654386c68e03039c380477f858213c20f5c5571ce505161128ce51b26030a059c3f91f1a051405981ea8bab103c18080ed223516fe17f8e4281c71b3438681d10b3a038c77d85be832b063c0ca42918baa0a423bcc6931ae51dde2d0834888930e8c2244579873e15e202dc3e300b518360b0860c8eeb0fcc1128771873a37ea2eac2e70ba9112620982fd08921fb210cc5a704310a9615280c28bab17547d6476d8b420482397c28d0e5d081618d839f044a3be41a24083818a0c141cf822519ca030c144820501060924743405b8b42100c02d476b9b2e420c0aa475d8612036a3a5c40b21e51d1e1cc88708e7740ac33d47398fe616c239ac091023d1cce12282748e5f10546c24371850e0dc2393ce471a211c6e27e889a8e2f13f442545338e8e14ca389c0a30e1f09f411d47058a12408a380c08302391bf61848c9c8c130f8c1a4454b8a7e152a19ec4090679091e1238c388abb0eac30442eb881a0baa0dfc55d037d015e2ce80568de7025c01446ed89422c9a04ac4a101290ac614382b08dd30e4455140a5814a34ba363c3df1ae90cfe185833f17491a8e1f48daa887b103421e467d82b6174a33ac5151d9d152e29e837f212d091e209854a834f0a1c3b89099048e069c07f41b38d3e06ca31bc19d16d918ae28d8690899f0fcc3154097812e0c0c1f984cf0c57104c21c45ff9a22271a2aac51b0d32229a13bc2770d8e09ba267c09707520c0c84d445b8bba1c0a192c6870c55069e192801c8327064c5668ad7034e2b7a15ac59705690f3674284dc863b0afc2ff82b8856b425c1ec4121a18e16b204bc6dd012e32642d382b5121a0fbc1a485a30242247215ac097193215ac22d84fd0b621e9c64f82b51d1a23b44e542b591da26c2119c8e71a3a3e0a0dec6ab06b21ac204bc33f1a56025a07ac3f719b102c62c984da812f169c19f86750aae03d46aa81210dd2025c06a8d19056a246a04bc33f157619d407a867305262ccc058853d0a821a542cc84ef09e608fc26785e904662c6404b8b8081630cfc33a80f50b4e355433981210cfa15fc01184c70d8a0f3432c831d0379025e04b80b0863b0c741198231047e18dc28d846d02f615520dec3f7037a385c1d686a317e519f62ab85a70b1619f489080d51a311ba6200840312651b6e35e86da81eb03d436ec5a71eed04062c688ac81eb03d4080845b07c219cc7d79117085210045c58a01095a25aa34dc659047e19763248fb288b7169c090c7d301e2048406780a51b7104863e98db901e2) (q (ReplayFast.packedGroup 6 0x15ac03e8121045500ae67d802a8457169c367840b1e46035438289e509ee33fa109c02100fa084c7f88a1c8427008403e807f00aa3fc44d882130ad60fbc28283490d6e23b42c687dd09ee1e4c50d85250afe023c229904e842726c45b8897082db141476b416ba242119c2cc8c070c5501fe2d38029012e01fa03ec021014e27fc2d1807d1116271a03ec0a7004227fc109822b02da01f41f987f31496102418380c5011a045406a816a8457029c01089ff0b461824526416d814e05b45134213814e084c51386f31932126c4e34213814e05b6010861713fd03d61b484f71cd1029e07a8dbd004201f407a80a704561bcc86d87a9012e0eac7708e0321b61ea43c885610b460fc41a4816d19ba0ecc18d813505463184109422b804201f407a80a70b4604cc49284fd1c0623b44dc40a7814e08ac4f883071b5d08ae05383ed0756068c1b489ab0fc21b9c3b181dd21b604d450381e1140a086627b88ec83c315fc7e140a7814e23b470189aa81eb008403e80f50b4618242b5802100fa03d42d185ad0f52329411c81492052086207aca0307c63d441a487e30b421dbc50390ef01e9068e1fc8149220905b64e78443139103d62568a0080fb01f44c2802113fe168c07a8a4f067e43ca07ac07d130a068c01089ff0b4614b439d8a270de63abc07a40a789fa245a03ec0210346029c03e8eaf0ad6256c010896b0243168c09040a780fa029c75785a30aee43942d687a902da3b841a483b321e60a8c33e89ce82db2dc44e440a79d5e0c5a03ec07d014e025c379856d0b42078447a816d12b50786115807d014e025c37981e1081a41a20f0c1e102be15b42d3818f12662d7c27e85890a022d72115c07d014e1bcc2d080970ada245c4d5816d89fa438a053c22b0b460c7c2bb867b0f523b840b6890680fb01f404b86f3205215b42d08135014d01f611585a300fa0c7e47a807912f101f62bb822b0b46169c87285ad063e1e9c64f832700fa3db419fc3b306910c9e0e882eb20c237e468b431f8e7628a2115c96b122e1c6c4f841a3804208ac0d1431796e226aa11ccde1139508ae2d386cf045608e42ed896a847301141f18399191a0d248328a011aaa168421f422b930e280c33d87a9194a08ac0648b7113961acc2cf836e845708641158405008a3dd44bc422b92d60d3c4f842199406168c40783488347086419f40218876008414881a3045629340da82910042068c1158a4d1f0a293c4988a270472271c8758f0284730a4401081a3045629341fa841108c6289c7c28a4f03a632e46dc80b914960f64349812d064e191c0238bf6845708ac7c28029036a1684701888b0b42241c18f89b88457380c4e583ef126a3e4c51587770de5068e1488021034608ac1b08a4c84570d844c3805516e2272a0d1c021034624c427e89850aee439c29987a9144e329464c8de10bfd068e2a28021034623d427e827111da256a0d1c3f10b4e068c03e85a10ac609c41158fef0f4e1ea43cc879121da145c66e802d026a1dd44e4422b8b4e01f41158239124908ae2d3807d0ac643b40b641a3812e3f042bb81a316e2241a0d1cb7102db14cc4dc40f58466271a010c43b00420a4407a816d034606d449e41a382da03d4010829103461bcc0da85a10abe27520b6c0f500420a44115893d0822249c13e81d319721f4c6dc8465127603540b6840706d21f5c3ef87430e8217141688b1d0c9e08547d68c3921660ebc04480b91bb209ba115c0f500420a4411583171f0a00a42f085a113760c7e2b084fd15e50c5e51989d509fa3e7c3d7422b86ae03d601080f5193208ac47b890921da1bca115c0f50042326437985a10456157c4ae422b81ea008464c88090de6168411986f31fde1ea46528563012e169c27e830321f2421c2f28589096a275a07ac021045603d447b8b71121103d6010822b01ea08ac010871b16e226ea115c021052208ac138893c84570a44010822b04e22642152c0290b4201e2115c27100420a4438d8a32841b01e44dd40f591ee25ec7c9895c8043107c7b5802081731f4c20f8fb505ce10b47d640218042107c11583f701720eac67887d30b8a08341189015054a0d1433c85fb01e902e611582910172008218ac3f7050b0e8440840b9a20600a405c8315121a32e41424315a20600a42b085a107ee169c27e8eb10f4e1ea43d58791194a1b8c28b841f0d9e131c6ab868d19ba1adc751864f0cb204d41db83b3070a1fb4350831f18c10a164a286930a720a12115c021062a0fc41d58cb90fa611942e2820d04560224589873d04ea0c7c8138682862b008465c91030616107c2d384c70d9e3f146918c4e804310ec01042858eaa3782131c9bf13ce08e659683688043107c2a29069004107ae09a81ea840f145c01641eb8b4215ac053c5ad0f521e4466f402d82c21a4c29b40218a8a074c3e98db901aa03c440f802103d608e447788f311f20da43d081cd04fa101c3eb87dd0fbe1d0c3ad86e30e820a141658317062a0d4c58e87a306ba00b405382070c5a1ab211cc81f03a61f4c6dc80f100422dc43e980d5120a205448583ed0fae101c1c887431b4a193c7d6868d1d0107ae2a2881f103a074c2a287d31b7203c4010881f07e2169c131807d0ac63fbc86381ea80430fc418d839d05d6008481b82e71f6a060411c41eb8fa603c420f8d5b1b72) (ReplayFast.packedGroup 6 0xc3c06e416f879a08cc0b743fd879a08ce2098aac82f30cfc2d6416f85220f34099816f074e04044da85a1038a08cc07a8135135e26cc1d28309011a1fd412181c082df118c2d1816f07d63c3c2d6416f8b4627641f686b7087a1f5c3ee808f193e1e643c9833b19ba274c09a83a501da070403e815b02f205bc20581f901aa0ff2231ca110c8e1b82225c3011b8510f640c89d6885b422c4d943cd826619ca1d3c5a307ca0d221b7c5a306ab0fa41a442399a222afc29540879b420f2476e814103ce031c2828e890b8e021c11c43539fe201f219fccf90f51055e0ab81d51ba90a461ab8290867304d476742918522304c0108101a0961c443d4856b0202237a148c3391f0a169c20f8133052227542b58d11098e11143ee868d13ba1b8c368429198260a4219ccc13004210ec189c54900510af61d38eec8467158411942638716427a119c38b0ef107162ac8d1281ff004432f80ff1ddd05a61f68168834703547e3413386520ce4010831f048e16841a981a31c0604cc4d441a386520ce41238561046607141948339014e0d4c12385a1063e16b43d487b3194a1dbc0d1852d057a180413142bd9ea226fa119c3290672091c296831306520ce40538247038a168486b8b7b057907161948339048e15841198329063e0ce4053840b048e168429685a70b5a0a8c3d4815b0f221e0c0e2423386520ce412382330a5a0c4a119c329063e0eac19c80a708160d4c12385a10a5a169c86b82a30466056c0a4855d067e024c2c1435386520ce4123856106520ce43b68246838b0eac0e2428d8ac2435a06fc2ff075a0c6c1228e25049642d400980df051a16fa19fc1cb0382155c83d4339a1921b720e3c57f038d0bc66f089b0824b0c6c125814301cb075c39740b780462d742988bca814310743a483f705f6028454f868a81430fdc14382fb0192028409282bf063a039400940a1851a037c05b80a081cb0394178431f8652013c69585a7063e0ca402782fd0d9d0c7e2b58329009e197c2d3844b173214ec2c54317a0821ea20f6c47f18ed00763188633003907ae1e98e5482cb1a34760412585f60a1c1fb8f2a809f01f4123804f03da0c7c01081250672102c1ce831b07e215ac151815b0bb207ac63041258b420cfc3d387a9193e0c5c1aa840b06a6403c0fa8fa305261f9c477816502490d567708956867f168429685ad067e39921a9c7a70f52327c652900f102d0c5e1ce831b07e216842b590db0f4e1ea464f8791062e102c0fa815b19ba176409a8c60867f13f46f4431f863e07b4027824700fa0084757833908160cfa193c3271f310cfe2b590db05461ea477087ac86733abc2d0888b12ad0c7e0f6824700fa008418f85a70a5a063c2c2856b16be35ac2f087ac863f0c5c18f8327993e214218fcf991d1a23e218bc5a111e213f42b080790b6225a43d490290f221e0a175c3f1087907b6123804f00fa00843a581ec855f1a7434b8354840f2da45ac843716ad07b62b183f10b423fbc3d487910266081c1ce8ee1040a0c6c4d48cdd03a2167c09a81ed1bd9081e7f787a70f32081c2b185a10a2e43b401689ae840f16842b18fef0f4e1e640998c99040e27d20f6c1ed0c0617746fb405b993226c2027c24700fa0084157805b009e14b42d389711066201418b82eb12c10c5e4b8880511f6102c29685a710260a8c0b380831331016e02d8c990e9643b44d842af848e01f401082ae85d7204c01542af855e1d2c15785a10a5a0bac2ac8df485d7169c4be83690fc21d8c40985ac855f0abc4b88ca112d10abe7f787a90f6632943b78d4b06d227da123c053024236f4014416b8cd63644355412180a636f4090816b1c06025c03e822f0b462014119c133120905ae090816b00a601f4205856b1d5e168c2d38f230b5a0a8c06a87a902b62a6c8908ca50ba6162c12382330f421ada119c5a321ca08cc4de881913bd091e18380c90aa21a6a0b5c05300fa025c20585a30ad6435c15185ad02b61ea42e98ca506d223cc87289288243014c010816b0241087e67e836882d736f40b541e18afe0784287808f0fea047410cc24d039105ae2b58e03012e05ac10c89150bc226a210cc1b31f26086448f41b38a66240a0b5c4131c06025c2bf850102d60ce4768416b8a02164c2cb816a8243014c03e8021062e04840d9824712d2032410f424782422dc40d9421f875219720d9ceaf1352255c18380c90a0a06cc27b89b30a76195434d85cf048e087c15780c91e1106ce2bb85b10f52329487c8f0882433abc282829303660fac2b5821302421c3c3eb87dd11da0d2405187430f2613dc2c689730a4a448429d845301aa193c17385951b4a0bac203896e84271e941b441b38526255c10987d70fc21d0c3b190e709ee26cc890853b01aa193c6d282cf080e08dc0d989ae862f025c18b8f050e2e23c45b88902862f025c193831712d224544fa84fd0aee0e442d887ab0dc60ea45d5850120ae27e218bc59f03a2166428a83ed0ad609f432383690a661f743ef87e111e21e4c3a087630542439c29280a309ea1ffa15ec133125508e62cf81b9018e0f32109c369135104864ab8cfb12d103666f98e1680ff032415e405380fe015410981210bb6168c44589e68057102c2d182a31e4616b402980d90f5232940154121842601fc02a85db024108ae43582e28243))) (q (q (ReplayFast.packedGroup 6 0x3760a780dd07ea04cc07a802b02ce05a438d89f30b4619ec2bb87a721ca327c2248a3081bb04cc07a816902e603744f94173862e0ce20b4c1670266246439d892682cf0174099897b11ee0c5c4b640f581ea053e609802a81eb03d40158577072e053a080c2fd07463aec74840f582023264080802b0a9200a40b384fd01ea168c17d416780ba23c447985a321e213d483f8546820300ac03c810102ce255c4788f9312d1059e08085a306520aa2080c02b00ba01e61f98413188a197c610863f02e500ae0158197009e04047578079004201f45b889ad081614142bb873b1e4626ec06a830722010406080802b05920082080c07900fa00ac0cb804f0202070c2bb84fd0a6616c44f987a90de61e442d081670f0640a20b3c57709fa438c4d6410192320a3c39d836c80f30b24015c02b06c200ac010818100f100ae03c816900563abc04b810102ce01f2080c07900563abc04b802902d2013c0808eaf012e0a34014402b82d20bc40b4804f00f200ac07e86f3020320142a4896c805705a4027810112ba25b4414856b0055040668887e10ec62acc080428d8a9223da0b4c07902d2104c0a8416980f205a403e80530303025c189416980f20a440c08053012e00a42d083f3051a152486d8561135a1e9c3d487ab07561d0c3cc8791194a1b8c28b86b719ba0edc1d9813502d226bc349909f1d4217ac166429180a601e40c089030816014c04b80290a9224241d583f30826436c19385610f52242c15187910636056c1be878318c10606029865300f105a618d87ed0c06193c0c04079855e09c4157805d00f2256c4bc8f9306c223d203cc2af06c20abc010805d05220abc010805d02661e6c323836904fa1f5c18f8f5b09fa01e40b4858f0b42193c15d8965002a1a7c4af431fa11623ba157c05d054a3abc17d82af12f20c5c47a42fb9d5e01744b4871711e10abe757805d02660dbc40288f6854b0a9415742f180fa422c4ad42af80ba04cc080896c85531e6c1a442a580ba04cc3cd85aa8523422c4ac41018202255a147c74b1231052e049814a851309f415d422f855242da0f2c64f17fd05e60b687ee82df0f1c86c41678a92262a0a7c6511ae50286027802112d9014e02e805301420bec3dc41218a12112a053c0a309ea047a005cee70cae002a050c0a100ba187c090807d00ba05bc1a98a0d034a436c3d487b3194a1dbc0b3405380ba3a3c02980a18b46222c050405380ba187c05380a100ba04840b7807d141e286c201814f00a5048608080a0814f0174747805d0c3e0284090832900a6029c14787a90f6632943b7822f02cf0174194816f014207641788863014104862ba80a101fa10ec0b38a91024201f445a802a824302842ba812082cf15d40b384f70b61059e3d48ca502ce33d450641678f661dbc19f8d4b00f9051e37190568243168c0bc40b5816a1f3a062c08d0a0a3672050c05d0c3e0174050808d018a0fec0f281470282017405a801301ce0c1408a40a1824210ec4d885a306aa048421d89b113aa017406480a100fa069420585050ab23c8c15180d502b6059c65889dd074210647098305055d04860908bfb051210ec7f889aa8243176c02e816f135a0a240d280a70242168420183e320be3542144ce8f00b904961d08124805b159c0164247872e1f0207fc00501fd0836283878683c315ac81d41218a5a04820b6c0e702d906ce03e8a50834f065c18f404f8652013a0d2c329048d029e19480a6816b02d4144417385ee069a040c3d30101005e0ea801682df05cc01040f59e2616ba06ec5a3034901762b583cd00ba0fd406e81d10b3e07a42cc81350ce9037607a816f01ba04cc1e6805d07ea249c4028d0d00f903761fe805d82de168c1aa80f502de01742d181331376157c493405d82de03d40d9908b079a05bc2d180f50ad60fa4688805d0fba13dc3a887930dc627040478309075e03740f087f5137a270c12190d319b906ce2d18133034b222c4dd416f852203d409989f3079a05bc1fa81a5122a13f42b5820c834b0f34757816f852203d409989f3020226a207ac61705220f340b781b302660fb435b80f50fc21d8c1d383bf0d0e13f432382a50afe15ac0d28c7f190a04d42668d04877f0fd468b8d0d01461c3c48b43a7923213f40b48eb10c9e168429d8a10838b079c68b80bb077d06ce30b80f502de0a4409981c50672422c2b581b286733e4c4d641c5920624642b5813f038a069411c8093000613d4229905081eb1c5c07a43178b4601e2119c647190106960d2805c841b01742cf858d067207a207ac16f052204cc07a891f074e24fa07ac13302de15ac1e6820d052210f448c80f50b1a08668268ece841b15ac1488133041a0fb42d58316841b086427c873902de0a4409982330b460174106423389f21ce40d9421982de0a44099842d08c60fac23285a304660862232c91901ea04fc0d24463920610f62d180f4885b243c48f893f07d608ce09f8232862f10b45074219903224fa0e5c219039505be2b583cd08262ab41e6816f05220c241d7843d1a221f843b186c31a221f7c37287dd0dc6191c18b81e1085910f60b783cd075e0c2409984630b4608bc0f0843c88c70f341d7830907da05bc14881330d6e191c3ee87df0dc61b9418b81e1141d0c5e31784f70d56177c33442338b460c5c2d640dd8716) (ReplayFast.packedGroup 6 0x7021b6c03707ad020e0cb849b07320e5c18b8419006e13e436786c90d9e35541b68567032e16145638c8909fa020c1fc82e31bda191c31e87d1190d13f65b882de89f30e641eb44f787563ae414c44cf806e1c8c15e4307860e133a03fc0c909be181403f44cd83660a9421683dd085d00860108b4280b3008402c42578042095a263c0211fbd12d601090be895f008485844ab804241da24dc0211ffd11be010897688cb00844c1446380422032225c021129111260108938887b0084517442f80422822216c02113190ff601084fe87af00844a743cd8042295a1e1c02113c50efe0108a668757008453c43a7804229da1bec02114910de60108a8286df00844f7436d80422a021abc02114450d5601089b686a7008450943498042287a1a0c02112450cfe01089a0867b008453f4339804228da193c02112850c7e0108996862f008453643138042269a188c02113350c2e010896685f700844d242f9804224ba17ac02114790bc601089fc85c7008452142e18042271216fc02113d10b3601089ec859300844ed42bd8042244a157c02112010aa601089d0854f008453142a580422972151c02112a50a660108a70852f008453042918042291a147c59d19860862100c0430bc507a66f183570b0e0d5c2ce885d054e07f41008f4900de1f1c0f4424b85323bf41e2878901810416032846e81b32b5c5ba8027170609d4309824b174e041459187d501b104165ba8ad7020a03665d584af01b1041606a8613004e2a8423f8d891ace1f6c6dd877d020a101c3988b1109ae2ec42f78d6d044209f414b830f0cc60f0a125c61308f20f5c72240d981b22ed2113c59d1f1905ae010804d13d22a04010820b14d9051e064911081d7073c075404d828e013421d816b08ae21ac508416b851e27620a3c04d028e10ec0b5845700420e5412589b682d700844358a12828f10ec026816b08ae01340b5839509563b6c4d9814705c105ae1ef859b0a2212ac2de855710d6283c35b862f0c8e0cd43ee87df14161b8c372841902d50136113804d0876115c147cbfb1369089e026820b009a10ec113428d866a26f2113cbfb05c226a43f183350ede26bc35a82271355051e3ee8565028d0a266dc86930f090a163da87dc84971014673404d809a08f421d8a10809b008402689db0fd2008451b88bf01fa169419e82e314ce089c0d9404d8876142c026823d13e501361f1823d03020cd435b813514161f8c3b78e8f13fe35d41c2808d060a047c02681c0844b00846888a368433017401481b10afa3b520e1c64713e906c63438660834f05f436941a58d7e1a7c71b41738042250c1ca894e82b30084767894281430084688894280bb028428c805c826316940e7842e81bb105412282bd06f21af417a40a1814201741fa8d0c81433ddc02ec0dd01c6028406e805d1dbe29341ab823d13fd017606e80e306ae017406e859d1dbe02840b98159034e12ac1858131078a06920accedf141a299406b815880bb037476f80a1083205cc02e81a709560c2c098c3e300fa27cc50786470c5e13ec2818c33026230c20d3c59d07f606960f481350303156c0998f5080bb05cc06e8edf01423264255830b00ba29a20b9c0dd1dbe028449e83e302e6249c0f384ab127e191c31785e301463bd439f87bf0ce219ac27a852682e703742ce83fb02d307a40b3c13502a31adc2ad8133957e337206ec021014203740d98037127103761ab80dc806f008401b40dd81ba02847f881331c0600843228a36826700847018a6c81bb02840998021083203747f8815114d903761fd80dc826704cc0a7c021006e248c2218948826700845338443142502861ab80a0824b3b9468840f5804214a2050c0f5024a028402b83951a363d442ad84030fba051c502412580421ff405040f597f6028605080e301420ca434381b10b3a0fec0f480e5826a03d2050c02101ca42fc05086ce81eb145c2ad8ece81cb00844a780a18a2e156c10c408188062a2c807407d8b4a40f202ec4fb0c41007e010801e80a70e8c80d404f83ae03ea022c3f7044a196c3248fd680570fdc1d080e5024a0c6c6fd824b0f290086010802b0db90086040802100fa03d4201805d00a6013c02280a11eea352c4f987670e2232940a78c1505c10116040807d01ea0174029804f008a04ca0a7c59f2052074406482de8267168c02980fd080620a47ba8cc905c619040dc895c80bb03d4040802100ba069c09985a9123104ce02e804501e90176040807d01ea04cc050831100b904ce04080f500fa04cc37990db0dbe01f2099c5a3026601744bd88b311ed03d6040807d004200ac2d380f500a6013c50689910aee1d2c8728a6b088a299207ac08100fa008401580f5034e28340e1893c81eb053c2d0888b01e9053e040802b034a1bcc02e899081eb020403e8021005603d44d88805121903d604080211932059a06ec1490509025e3fc8edc81030b240408c99012e4454015908b12c1025e02981810103025c06e808106822312040cd110fae152404b83e900ba00ac4be899f01da00ac2d380f512e23c443678ab9010103d60e784450101025e02e802b0b4e0ca42a48029088a025a06ec2a508760a9402e832900560c4c788809787620b0c1564081930e0a244cc402b805603b406e802b012e0be41f98dcb0cbe308454f80810d15)) (q (ReplayFast.packedGroup 6 0x1d8410a830d01e105161d48303028905d615e8137068211240c381750e45061e15e82af219240fc193417587de112420481cd075e05d40c38327061e0e2c67a87d70fba1f843ad87510dce0ccc7c4821501460a5432682f8830f0ebc09a812d089210242e482f919f61f5c3ee8c9f0dc63e64001818703e203546e5865f03d631820c3c13502b6071c151862f0ade06f20bac3f307e210d417c83270c8e0e2c60b4137982602e41eb8449080604dc17c8187057a0f8406e84230ece1c441f08c15209607741578327026a0c5209bc187026e02e406e8175055e3c44809800282eb061c0ba8137017203741eb82bd0fa603546098449080609f436387650ece1d0c38882cb209608dc8378326830f02e41eb82bd07c203746dc815b030e106c1574187857a02e4225910300061a4c06e83b4826f02e41eb82bd030e0f8406e83ad026d061e05c8187057a0ec488183d708960c9c40587650ea60a24001418799720af405c83d707c2037409bc2af1b72056c20d413387e21dc205cc2bd01720abc09c8c13026e0ea409b82bd01720abc0c3844b0a46000c2b381331bc1061e15e80b9055e04dc0c38fad0d1a0fbc1c88e80830f0fc420884390fa6035422481d30c9e061c225840704e60c0c17c42738fb233ea0c3c3f11bda41a41734137857a02e41578327026e0e5c67a8e770fae39f41e083bb0e8636e43e9844b030e035407c80030892159c760868d1fe502e66dc815b1972112c7c28003082209cc19383f120b204b420381b5058a0fbc0e981cd05f202e413e837719f509ce1f78693061e0e2c67a87d70fba3b043a987510dc615941b18365212a1ab41518407046e08543148093025a09ca029c12d089218a40294325889204b43bd43238d320c8c1924491879a0e2c0d9447b8812073c3ad827b20e511061848e288867444c25a417f882e22c4697817f0c4d0ed62ad8ec0874f0e840a441ed892e11ec0f6849115f906665ad819916890d76323833886030e8c1808e911d7611021a2c1530d0e04ec5a542319cba1c72078c3a90689036606c8ba8814b029413880f501e1029678880a52206422c1858185078504a60b9842c814b0294164910316e20c7a078c43b014a0c9c88182af207e0af40e9859f027615cc6628ece814b00dc078836104e202942919103057a0abc22582f9039a0fbc1c88cfb0fae1f743a186e318261124203827d1d5a1d6c1ae90391be103c6052852322060e9c01b843b055e112c1da82f8814b02942a4841f1939029609485490fa603c421d8523083e440c1d38037055e112c15e80a5086608c43034549825210ec2918d3f220600dc157844b08920af42038303074e0e3454e4547857a112c251c4a3064d0e9e21d83d71e220e9c881833f006e061418b45458a1e1cd229bc39f1edd12861828cf680ff0c1428280c909de046470584a100fd124e5b58af1033e3152248c47b08fa2c2223dc49703da124423d8afe83db125424981ec892f189463e8497090631ca299c47f07f91406020845c88a3140431c85d108a114ae2a0849d152914a65b081991691149e70e85d68a3306a45af43b387663a02284c9cb14b6082c52645018c721404244847315fd140657b847f18c913fe7698e6a89fb0f8435b83e1080a359227cc3f7040912b628e815489571b346aa449b87f238fc11387d3049a36e20fec4e703fa371c2728fac88c7312c61b8c4688c336d439e43b58c8e0fb4200838d19950e0e1f08fbe85c3296419a8a52851b3a041da87c8824b0b8414686cd024a3b0c4dd412585c20e0c4d4828d0e1a1a341f48461024a3e147408958824b270c23082e1051a1c34346812488c30e0c4d483970716256465c89bc851b26fc1468f9512b10a361c189a9083e3c344e18cb905190e0e17083830d9a08f44df438f821a072a1c1c68905c10c867c9830a85ab075419082d5100d0ab66538a8c834b40fc01b81b2825b0bf41818309015e112425a8431086e10d421e864708920dfc14d843d089212d4323837f03a2191c224803703662d8c3ef823b0dca09ec1c183d9052e04b436580230c9e19ac35282ac825b112401b81b3025a06942a9842c834b074402e8093054e06940e0437f9eb60aa21b6c5030b3618446bc42c1801e118214ec5cb2019013e0e9804e84a7102c06b87eb201d08ae1608ac483f7422c19c41f583ea0abc1fa8c9905f20c9c1f4844b061e09c41a08409039e2d8c3eb8d0d0eb609f422441f5864e061422541b19c8e1aca0b9c3cd030a06ca074c585079e179a061c7d70e8607ea041c0dd01060cfc1ca831f00aa0374041833f070a0e5418f830b0936030c11e846e818705cc23283e30c8e33ec7ba88410fbe0ef420181350e820a74216821501d2030c2df4173860a03240a240dd810603741bf833e81bb0e3c06e81b1095a00dc014805d057903761b6838f07c212ac27e869f0052037401b8463068216940b9822b089105ce712802b10d60be206ec02906da0e3c0b984f9096a10142d2903d04a610a43b28c9f1f4607d406a815b01b913f66e584ab06da0f841c78419070a008427e84ad006e384c014834102b6169444c44fd81ea05ca27cc39506a512ae65c838e86db0db40d8438f89560db4255838f006e112a1bfc2af072a00dc18f4253872a06ca0a4c31b00ba05241fc80291bf631840be837f04a6) (ReplayFast.packedGroup 6 0x9f458e875b042a0cb40998298808b011407180451d5e095c06f82fb01fe06140b940ff81fe0114757825701be154c17d40ff8746011206fc0451d5e167c02e81e706f2345468280bb0282004c0b880df02e60e9411140df808a167c68281351d5e3a2c12b40458056011441c833c808b00ac19e85030c9628fc0e88dc90a2a065450d894b051e267437d80450ace033452c80d704a6364460d40cd8a06197c6e5825109e203dc7bc404580560cf4281864b147e07446e48515051e26742cf8a7d0d5215cc1b487dd0f26149422987250146033438780ff14b100ae06f83e30056100c21481f50ecd00ae06f8051008a10ec0158187027d037e09f8839008b3fc40158421027e01144c4828f00a2037c0c3c4471409037e0158421008a262420f8cb91e1a037a022c02b027e08f45028b8b032a0142015c02b080a3dd4022402b808a304c0c3813f1eea100428881730056071c0d28972830f011409f8c130842247c0c381b4808b304c022823d13f101161088c13008a014411e8421027e03f414781b59f2a25ca022c41d050e304c27e81b507ee0bdc0228a9f1f910846609813f042208f448f8e7913f1084602883e1182607d43b3821105a6247a108cc1304223a3c4fc421180a2111c09f41f580a20bb409f41eb873e08420f4c50306da13841608f7c838f166c73541958a06065209fc1c7027e32ec0b9413f827e08f41ab413f8e120bec1f1843b06ae07ac0f482fb02e610041c6813f05f605cc1c683e3205a1d9c6528d710c8206e20f5cff906f107a620c84210771071e21080f5054506566f1859d03a2065412581e8832b140c46681e8827f2a7402840df85c2297a03ec07d061604fc18f407d827604e4164405181be01444f282cd00fa26cc6f88195032e1b3461f84e90a5d065602889e5059a06544eb8ed912c5065606f89eb032a06fc4b1419587d201f44d980df13d632e40b986b71c92098a03ec2cd038e05cc0ca807d1da9065602889e5059a07bc06f89eb038e05cc3668194838f01444f282cd0d9a429c02889e5059a1b3417540df859a071c2be89630aae037c4d9805113ca1c34255868d02e610240ae81dd87220a3435741c79daa0b3206fc2cd00a2279485785c31be101460289025080210140b98f11136501464f580511f2a258a028c2cd01be01444d98cb9066a05ca015c173087600aa06fccbb02e6037c65c823d136506f634f90610afa05f421284e509fd037e65d817312c60e6406f8f1116fa26ca06fc96313d62f2421d89b280fb15f422189ea805708f401540518b4a0f8c487807d194612644e6402b80a2288406f802b1cf20172015c0df00a226cc01581b588ae283a015c3e307420fdc77087671a9610a450283ff20160b5401540df80a227e40da80df1942281206fc42113f2061c06f891e836b283c1ca8386830f03f41478f93136501460c389731ee21d9c65281b500a227e20dac9731ee21d9c3a78711036a3fc450241b585ee0a1c20a8973036a0f8c1c98e631366074481483fb01a204d41ec82b9061a0cc20dad00b141d06960d289b30e8e27e40da87671a960dc450241b5834a26cc3a389f907c61c4473181dd141e04d429b41a59cf20d3c4fc4187888e061c0d2845f080a1d9464f90d513d639e452280550c8e1f0c53741a5880a258c02a8e79132642ac4bf418787c600a42d28bc911fa328c03e80d5068626220b9c17314ea02bc1d54173875640942028cbf096e28520a6cb7113c904a60ec824f1f010086194814f004204a426682a7088a0532094c021065205cc094414d829e0a940a683cc82e73c44010842d037e0a9a010c14f054a3d443ee86e30042440c65c82a704c60f32010c14f054a008468d414f82e610b403c843d0652053c248812d075e05d20b9c32902e6053e0c3814f0859061e0c3903f0eba0aa20c3c449029e10b40d282a90746104c09684bc82eb0a4c3238c16829f04b42098079075e12f421e8647029e0dfc00f414f875e04b420984bd055201e421e8cfb0fba1d4437e81b3029e0f34248830f07cd053e20986fd036604b41d78439078e12f41548079087a33ec3ee87931d9a221c1534145867240fc23240ab83ea007a03cc0790156053c1d28c99036a031400f814506aa0aa411880d7201e00a468881a720c21f5c11b864f0b21051684580ab829e0e9464c81b5095e104c0a280c5003e0fcc16483530366035c181840b01563e8c01481a720c20c8c7668687049219546c083d3166e365418e40ab87de1c743888ca50db2077c35c82290146190415f827b051602ac141414f993206d42098145018a0fcc1d78303029e0f0c84583be829f007c0a782c906a606cc06b840907de1a1c5608de118322cdc3eb90b9193e0d6c0f8827b06b20f648598c4c829f0e2c3438c18828b32640628137806e007e0a280f11d86151c00f80f11aa9007e0018137003e0c9c0ba814e803f05140788329003d05d60a280f105d505161eb8137028a0d02078c137068203c41eb814581ba2df2078c2bd01e2112c0a2844902ea0c9c105907f000505d60a2812d01e2326c2254145857a05148458326828b03c422582bd07de133c35b81350fbe04cc3a08215163a14dc17c40f1857a128c15e8e93057a04dc1a083ef02ea10247c48f81014604d435b87df0fc61d041f883ef039a051417c827d163a)))) (q (q (q (ReplayFast.packedGroup 6 0x12a401181730d4a419201ec0af12e200f47f8896a807b039405780290cbe11bc1288dcb0a1a166c4b885bd094e1a342378f7d01ee0944286859b0b7a155c1c0849d066a35dc392896f1f6e0e14849896d0e6602a401e40e5834a039432f88f103fa0694237859b0a0603347be825104561662072c8f103fa11bc057896b0a0603943278f7d1e9a1132072c9710cde1ef43e287430ede43d2057c11b015e0c4c0728eaf06c20c2c237844304160c440f5831e81cb02bc08d8313008a0c7c105830b01ca40a208dc0af08ca0a9c21681691d5e0c2c1b0846f0a0a0c4c67d82970fae1f740518c9f0f26046c443831e82370c2464d811b03460c42153c0ed02d10a96190801e82d302bc1898465054a11941fa859f07da05a2152c0af003e0c4c18580ad0f2e04dc18f42a38b0e166c22c85210e4a40742e7845a817309c425a80b8853314f47e2429784fa0daa14acef319821b5c08f429185260f946d5428d95d606d460f428b82aa43da144c5dd1bee3f22141c05d005108465ec8211177909d658081a9160d06ce5e28bd1035e2fba0a7c14f036509ce567853115b5098e25a8505003d095e00086f10ebe088a104c6cf181507de0d2866a827304e40a8419f95ae2eb40cf8b58827b167409e41438d0e2b9209ec05d1cda00a204cc50708ce12ea00cc5a5080a073c1f18de102a204c43eb87e1027a327c10486e71f2e07dc7c4809900321bda02cc30505060164323814280b30a0c182805902870c241714059850609cc21d805908160c241a4405984e60c1412b824f0d721f7c3a08ea701462c7410a87e10dce1f5c3a18283061209f402c82630a0a03861d6808d022e035407380e105a20b2c0a1864f046e3a940e084ed0f7609d2141cff104e710ec09682731eee10ba139c23d025a03b4152426385be1aec19f425780aa0162129c0831771093e1f783ed0249092e2d2815f193e1e6478c853501aa0b6a102c57d009907660ec8bcf17c606ac5e041d9849607641028bba84972f340d78bbe848f3ddc154423188ce1092114c1ff1879089603c822480f711c403d422388e20ff210cc47108a900062388000800f12340034211891e001a102c48b000d07fe2b7800683fb13ec00341f58912001a0f6c487000d079e2b2800683bf121400341dd8906001a0ecc481000d073623f8006838f11f400341b588f2001a0d7c477000d06ae23a8006835311cc00341a7892a001a0d2c62f000d00ae138802a8207040c299408b81162a7a01ac10d0069068625281fc83130fb4195418787da1fda027c04f03fd008601081b2830b0fbc4248cfa827f04fc24941838ae2001a0b9cae117b2040c5954163896a007a0acc50f0a1a007a03ac075000d05362cd8500827f04fc0d4863681e303c45cd4149973a2e6c3338b96827f2c0c0d08ad0826717f436b4129818a007a06fce93006e07640cb807d1f01030e20281ae81571a0434240a1898207b40034051897e11440034045806e007e0288045003e014402282af0156148c1e780a101ba0f5c3e6868d203102ae05080dd07ae2df41a0401f874e007a050c04500a20e7400f8149014200a400f827106820114028839d06360fe40e88ded1aaa1a7c83085d305ca193c0c4818308921cac6c6840b05f2030c1b440a1803e09c41a082af008a01441fc80a10f1e1f5c102836905f102860af85a5193e1e6416c8cdb0ca21122028c05107ae112c20080dd20c9014602283a9003e09c41a0844b01420abc0ae840900a61a3400a864f039e014405582f907da0da413e87d70eb61d0c78b40ab8826215c00f40a1803e380c02240538ae60772028c325008b0c9c022801f07ae08640f982ae808b007c022802904e20d04055832720c21a7c050864f0fae1f743a187510dc601441578c99108e0e940d382f9025a08dc20581aa80a30fa420683970276091c8488337042a0e8c5ff8052808b0c9c00f805d0a2e156c157813b02b100ae01590c9085d00ae32282f0800f037c0158045000e05344ce400781be00ac003894b025229f419e857d1b1d001e01580df008a0cf40948a7d01fa1bec281859b00a23e4c51f83ef029a422c35b899d14d21f842be8f0d0dce16ec0ef80a30e4a33042f180390db6001c0028dcb0d9603ec11f8a851abe058a094c02b01be0cf4022805101ff3b542ab83ef0d6e145c3ee87e10f261b9c29281df08a60d32078cb970cca2e7a06fc0f1026604fc07f80df008a04a4028413f81e21b348868185008a014407f8f81026a0fc4078813f02e60c6c1ce8c610e1904fe022805101fe3e2405180f101be061c47e870d187e3c0c221861d12fe04fc4d14187808a014407f8f82827f1a5409f418581fe037c02280511f0625ca09fc6491af104ce6f890af0b8630fc36680df093e14ba07fc7190fc601146f0805081e3011402880df16e20bea06fc0f11db2037c85340f181be03c425a82a281e3392c06fc1330d9a011402883ef1f0a037c0b980ff08760de43238cfb01e21f5c3ef80ad0ea61d0475382a1025a0ef41e090591b720a640ad884c8267037c0b9804500a20fbc366835701fe10243238cfb1f263d743eb87dd05461d4420986fd02e6011402881cd053213dc187882e81ff01e414840df8d9a0114028807905220fac0e68cfb1f26191c65c87d70fbe0a8c42083570e820c0409a82970816) (ReplayFast.packedGroup 6 0x6242c0859b1cd60c144e781b903220cd44e484190486384a0f5c30501c20f8c02c81eb089e04920f5c18703cf09f4323830500b2062409185810a220644051810f0f4613c439f864f0f7e07da0c8c5e308c235e2070c0590a22048c0c382ff0b3639ac18483050322290452d89e704fa33ec14b8e67081603820c8c305049e01640c48123011a155c288859b060a145c35b87dd03221e4c6da87f081c31f5c05182150e8603820c3c123011a0bfc02c81890b3614447358309060a081428485570b3639ac2c081870d0e1a8c0c8c581034a155c28b86b702a21f7409a87930dc614943588453070a35ec0a981c1053a30320c3ca4114d6191c0d280eb0361048e0768059061210ec0c88971060a25f4323859b130e06242ab8123133e15ec0b686a9034a02fc6bc8725036236d43028201070a03ac1a5899082470c2421d819112e201642cd85110b8206e4182897d130e09f420581cf031203f429681e70d1e1a4c4cc84190d96193c2c3864707da0da40a887d7030e32ac3ad832d0446048c3c5831883cf016434480230373062402c86bd04a23df4035810f0a561c920d6c30500b2074476e87f9037237240238e20832306441828059035a079c223812483cf0644202830500aa346c4bd41ad90d60646182843b12d2191c17f896b08061f0c4b68055032106a67a7805883230c1421d896912ae0c244b88cfb0fc61dbc30080ed12d5062676a805882a7054c63a8b07036a31b2019cb771ba200cc57a415382a6319c0e68af882a707d413a411b842e1b2a080c1df15b903e62858058818b084456e408187321f3203fc11b00fe2f040d48bce80ff07b40e38bba809b03e421d8081024a03e4062830b009a054c1aa80b905be0f0c1c6840107c640b43b28767193e32940f886b901aa190403f404d81f2020409280c5017204041aa830b088a03e4040812501720b7c1b7804d21aa0b2438e879109f1040638380f981720b7c07c8355080a007c01b8d1b059103e607c80b901b903e605c87d3003e00dc16482df01f20aa42018ce6810302e404082c9008a091c05c82df08060f7c08083851001040604082c90c8e016405c81010786106414986cf183a312c041808d0d920644860822c82bb01d40d64081810202e416f843b1db60d52040c0b905be0e5404087d301aa10ac3b287690e861b8c0c482a90806369432780a502ba3eb20c4cc130103007c05c82df072a04041e1835520ea1d943b487430dc602041548dcb20fe05763468ee906dd020605c82df080a04041e183df0102035c0f38da4809b0ca405c82df06de01341ee830a820302e465d82de817304041e180b9003e01640f58125040e0aa4609835503f20b24754830b02ba0e441138409193e1d4c0f880d51b96062417941f982020f0c18780b9003e081c1548c1306aa103c0f5824f024a01641c581f9061611ec11741f982020f0c05c801f00b20e2c0fc420782020f0c10382c903d6049413e824f045612bc3a6422f8fae2d8a115c0b906c2007a103c413040d089e3eb8368840f0fc405c801f00b20ea421c41eb8172007c1b080b9003e07ac74782a883d7040403c830b02a60d541e18391040e0b2418783e9058e07aa103c3a9017206be183801e83131a347e940b9806e0b2405c8189035e01e4162812d02020f0c187830b07120a1c1aa840f20e607ae3eb8d10831302e4162812d006e06220d7cc130171062682e8124817300dc03e80fd03120d5405c81af086e10d420881d3006e0b240808079024a191c2e28df1001207ac5d88047045d07ae080838b078506be15480fd03120d5401b82c902020f0c1c581f9061607ac0d741f9875e2e420f5c6930c1a1d5c37441af814a00a20c4c2a901ae07bc01b82c901fa04041e184b50716052c09280790616054c1038f8f164210dc591414b87d22d8c13e8d2d0fad04060a582a90602007c08084b48297052c0c480fd096a01141648397035e10dc5da8303024a34ec66b41af831203f40a5804505920e5c1d18b908313007c20683a3031212840924189874601640d7840d03121bf416441898c8e0a4c1aa840b095e0ca40c48c16829706bc1aa84af061601e41d28125029601641808e2905520b2420581891721052e00f84b502960404154414b826e0b240a5801e83cf193c830836e829701e409281af06aa035c2058647074a12bc206818910061c743a287cb1b4a193c83086cb06de1a342d286af03f2155c0a581e6835f0e8c20681af1a6632e405281250c8e0c2c1b785670b0a316c6da8c58835f32e41858361003e0e5c01b82c8815b12b42cc402b85e2191c17880ad025a00ac38a835480570bc413e802b06a60f9415087410fbe00ac1a98b6305e102b6056829b06a9054e1e1815d06a9037e06f82c880fb01f40a986871695068e6128c2d036a2bba08dcbcb177a06bc5ec40f781ee02bc08d80f502d310ec00f411b81ee107c0e9859b1b923b543e98ce30546030207bc0a50b36074c2618db881cb0694337403d815e23c407281a503fa00f4327866f0f7e32947a88970807b00f406a8f7d08dd039601e80af12e200a407280f7080225bc4b883e308de03544788f5102a21f843f181350dce1dbc2158395056225b44b482271e06255a07bc0af204a25c2072c0d511e225c4237896b080609847be850d0b3617042de86bd094e)) (q (ReplayFast.packedGroup 6 0x24545e488f3051e0064092407180e2249c04b83e3003e126c092813911e5025e65c8335125101c602e801f00e20a3c0df88f280bb025c479805d00e1025e1cb8567003e038c3868165024901c61058124806b1eec16b816e8067024c8974031847e016468780c911c611646e481190a3e02d2017c0070df1005e13883030055003e0188729005d001e00385f51805001e003800f0b72025c2fa8bdc801f001c28186330bea025c01940078c66030c04b85f70be617d40078071003e005c01a8007186a104c135812d01b2132401580d7016204fc0e4823308c902c66e386cb09d62cf201ac01700e2007c0078034800f0374003826b182100d604b863301ea0c0c03c81e1185d005e038801f018617e42f98017022203d200bc633001e17d41148071003e18cc00b80f50b3e013400780970bee17d413580350342038200bc0710c66003c06185f90bee17cc2fa85cd0d9e104c27180b10076005c64e84bd02ad005e01d801f04d604b417e84350336005c01580d7006e00ec0aa81cb021d02c6058826b01f102c61a58b73189230645a8835c80e3003c04b85f50c661414019c1ff18fd003e01985050d9e030c04b85f90bee17cc2fa863300e2138c00781d707aa07441e58ab1068e04441ae80d300762b0c54b832f157901c62cf804d0222160c0528035026e3124845835c806b007c096802b01ae01143d781fa801f18cc3678413018617e42fb85f30bea17342cc84e3001e03441fa80351bee0f64038858b097a1f9412d854a80e30a0c2c4403588261532007c6330bee17cc27185990d9e030c2fc85cb0222003c038865f1b960bf43058299006a091413b40718c6617dc2f984e30bf2030c3678111001e166403886bd05ae14f414c84f30b1232e460340718be61b3c2fb84e30146104c04b86290d96193c33787bf0e223e2402640338d9e025c2fa803304d630d2019c097018617d462b85f9012e17dc019841308422ddc31985f30bea17342f48b0702a61eec5b7807106520cbc5a98c3506060bf421a80170162078c26f4071833a088439687590daa0e6c607835900e215046414111860638e2003cc5318aa001c578410f966e2cfc59d826b000e2b2a07ccbc515ca001c5f440e181c203e457c81ab160103e60ee800718cd03866378c79036a2c2a06cc0d918d22bd40ee8c6281b3036400381b518e1036657d81ab1605030e1348097172e09a413685f70c66036427380e10186068c36783af0b1503860ff828d184d036628180d907520ebc134825d04da17dc31982f3029e162c0ff8b3515d6307c27281b5184d036606c86cf04c503660618269012e2e5a061c0c304d216e45d240c384d217d431982288167060c39340978c6617dc2fa80b3012e01640ff8c3d1846162c0fa808d15d902ce31981fd003e025e27a85f70be635ea03fc07f0b72076202ac43b01c6167470f80590a2236840638edd00aa363c1ed811f026a155c0dd8073012e183c05989fb01862602059c60f0c8e02cc0618113132902ce0898a10812f01645208a6b133e38c42a281a480b3043c1828097061203e452083ed0d6e1f5c3a180b301c23a043468059032e06242c385130876287406c82ff0122296c205870f014638fc08b83c501aa046a06cc2ff024610ec04b810f087e038418281111eea0362091c10f012e0c244f3810f060a025c1848191148103e6087809705fe10ec2b440d9953a049204bc059012e363a062c0c501b22b640f68ae081b3069c091409780b215ec059809704d203e4132825b04d6069406c837502da2b5c0fa8ba681f301642dc8bb8812f025c02c857b030e03e40d280e1032e048c0d68d831e5a06e428e84d48373080402c41ad97b214a40e68543179d061e02c857b034a02cc5d7826700b215ec0d28ae082db2eac1348bd8816703840cb830907320e5c05982c3021e0c24535816d00b214442cd83050d5202fc2708cc11b6a1554348824120c102ce0708399021e0c2418280b3148201544f383eb0d76043c1848305148201540c389e6816702cc070839107320c240d6805513b906b618483051472064610980e0830f1c643f18cfa816710640594123978207d410840b3863603841c2830500b21a7c830837b04b2092412d812301662dc409240b38b3a02ca091c05907da191c654864f0cda19ac27a81a50af64232088c39901c1043e08780e108760c241828123022226c40b3c24f02710446091810f01c20e6421d811120ca100c17f89aa824703845e4810f060a0c2412780e102be16940e78123024a06fc1b489d50fae1d0c3cc82ff06763a844e589dd0d1a102c13e8419073e1b2c0f2875a8247043c182824f02720382088cb8b01c1043e08781671db9043e18480550522043c02a80e106120c140888bc91465043e02a80e108760c1408781bf13e5043e02a810f0876044409182ff13fd048e32380e10732100c7c54111837e0382087c05501c210ec184830513ee3bfc50640e1835a10ec02c8189024603842c08511060a061c07681910146043c08883ad09e213bc32c8c0d038204d40d4812503ce26aa0d4c3ef1ec2076a0c3c0590b36144409181ad087606240708e6b0aae0c241028a0d143a21644d840e18246021c02c8123035206242c0830505fe061c1d680e107c607ac0dc82d30ece1c447c480a3032106e602c85110246) (ReplayFast.packedGroup 6 0x9a00bc0011daa005c392801f021a32547be4027800214442cd80411a4213840158e84804312a400fc0010b363bcc0868260802f0004288859b00b21bb4130810d0529004e0008013002a144402c811f1a8a00043928013800214442cd85bd0026000402c8511023a166c07380c3017e07542c384b1094e407412885f3006100566c78000802700040098d8f097200ba009c001021a3df2008cd790001003e2e080008017038c000c001001601aa000c04d16e2000400780130ff6007a007c01108ca191c007833f002e11bc20280831f1500460008013010e007a007c0010017004c757801e800300440358057002e0004237800b001e102c0a74011800201ac02b831f002e11bc009801f070a0e2c022831108ca0c04075814e801f01ac209800100ae02bc005814f00220c44830869f0c9e003c0358057029e0004026831f19ea1f5c3a183a317fd003e0098001009a01ac02b831f19ea1f743a887d707de005c257801f00b21d6c00783328023004c000804d00d6015c18f8cf50fba1d443eb83ef002e12bc00f8059061e0aec75c800f830a09ec10a846507e6032415c400b802603b400f40018026007c02c800b1b5e002c0008013003e34341e485d4800301340058013003e000402c814f001e02341d78279042a104c21c83db1cce01e417a8339044a0c3c1c58d0a801f002c05a814f009a01e4008800b0026007c02c8001074a023413c82151cce0132005c0370026007c367800100b2311c0d2808f02b23f9423183ad045a011c3418c4e80030054005800f04ba0004009801f00b2104c010400f80ae002e00a825d00ba000600a861b0002001e00386348003002c009801f00b2000442383a5081a10e4220801504aa013c30d824916e61c043fa838f014600d43cf8687184600cc60c8aed001e30aa008c37d06720a141124001802a0974009801f0d9e095402781970c3601641048aef183a009c00086ef1a3e313c0088c250f3e310486e86a718a100462f882188017005412f861b000e18d4009801f001601642098cf104ba2ab400881211a8500ce0d4804c80230044002806d0065002e7bb800b002a095412f81970c3618a4009801f00b234a46a1804900d22dcc01d804d02d60ca43678013003e01645778c2d1672009c03b86ef0de21cc43af821b0206153a005c015000e186c009801f00b2002c31a86cf1a8611ac86e8c4e8077004c00f8059018e0452005c6cf0015008625e807c802b0084009801f00761b3c00380910df202c400a404f8026023400f40218026007c0358eaf00d6013c037802100f20ea403e4021809a008431480730026007c02c8647052e029c156407387520ebc0a2402187520082005c41d001501be009801f00b2197c177404f8026007c02c826f0026007c02c8147009e015c035c6cf00750176367825280af004c6de801e809f17e4009801f00b208d400486ea808b004c0d7403b8026007c02c8ba4806f004c094402b80b200e402e401782d2004e07a80170056004c2098874805700ec0264017802e00dc194807c802f3264015846501ea02bc052846f006e0ca407e804501ae0a94075814b002e05d41d18310808b00ac07a80af085a04b432f8dcb0a7602c40d28b9a8077422c01bc03708660c5c015831f00f20ce47c9803b017100ae01b80f5005600ee00b909a8057065c01b834501bd005e07180168027005c7298e410076167407e83f503a204f476f82831cd6050402b8437086215f42db80b309960ad404e817100260724032826b00fd005e181804f006e03f40968017081609c4015816308620b14069804503e2056c0354045808a1c8437f810b03fa024c0a1404f84e20c0c0158045009e1c8437f829b020d013e00b812d081609c4181802b01fa058c0f8815b009d011607e827100e6038c0228283015e01d405680bb01b204b4069819301a2049c39b80370516005c0c7835101ae01ba06cc04501fa0a0c13880db031e03641d480e301d202ba06cc0ad01fa011414180d1015d02ee05680e301fa011414180af00e609c40ad819d098e0e8c0cf406f9b360934586806f163e0dcc59240ad81c603f402282830b09011607e80e3008a1a1c5d0868701c602b4096801701ae2cba056c0d501c603f41fa8037015a34341d7909b02c610c405d806a815b038c01b83f503a2167c6f787890159034e21b816281a301cc0cf819d0a3100ae09680d7005502ee68b8def0f1202ec0938d97002605ec141406b850636e400f80370d0e2cbc85c8d17038a083c0fe807100d62f7426581b2809f10d402c801f0606005c0278059003e04b406b803701a21194188814b063d034602c801f006e07446f7859f0f12166425680e8809f016400f812d002e0c0c6dc8437058a10d4218835101a2013c0af80290da641841248bb3041d034605785d30d3e37bc3c4876a809f016400f8037025a005c06b840b058a2c6c0f890b9200a1c8414586ff0146013c084806900d607f45aa837316b5026e04d8d248187166c0bc40b5816615fc11840b3837a02cc02280b3003e111403c83a5220605f484d812d0056035c0fe90610da6193c11b82cf0e861ef407240b3888a0e9402c863b078e3b32058c0071a0d025e1cb80b280bb00fc08f4019803224ac02e8927003e038c76c812502ce23ca038c00709a5006600f842100e2))) (q (q (ReplayFast.packedGroup 6 0x2f242b3801700b2145c053878f0fae0092008c0790021008e0d28bf3034a2f8c0198022800b006401380050cbe14ec008c0370022008a002c019004e02f401d80410052197c6e5823d12c200142ad804d21ba2fa2013c03112b60104205902512c100962218cdf06d234444ee8135024a14dc4ea4007853a134403c8007004706940248bd8803300f4004c03703de00c40158051003200bc004806f004e00dc0d280468013008c2758008803300ac01b807300ba0064012804280a3197c6e5807300ba188c2a08c288097033c22c804e807b01e404e802880730a04262804b053d009e0138051009d000601c80008027004c01e404983fa0002023c173000100fe03a8000805b38f40004029802600a2013c0130129009600990048047004c6e7401b84fe000200cc0131e99003e036901712f9000e31480990349000601580170002011400181d31b6e36e2001c0130002011401b80050006075c1e8807100fe2abc554854108da069c0f686671b9603ec0418f411549000e0098045006e001400b80871c3a3bf40528dcf0109000600980370032011c0028027005a372c00084ef093a02fc320800302ee00f2001c4211fe2014a000c013003200b40118dcb006e005c00780470006001485c803f00e61b04012808b01f636540c6808701e6000404f8091016e02cc25983d91b32006c1598257033214c45ab4025806e009c024806700be02dc00d82230f1a1bd403d8025030100fe009900508d23654021402d8026005c01b8019001e011c00180050aae009c34686bd09e203541f19047010200f200cc00501ee14e400980470006005c10e8013182602bc0138459009e02fc05180cf0c820064009839907061e044834027804e01e4009802d0082009c83f80b511f610640d2803f00de025c49e8523073e3a548028d9500ed00fe016841900e20694013801700562abc70e40278056004c0168041004e001447d8003014206fc486893d03a20fe418d839f010e38843014027802600b4020800511f6000c20c86971b96009c02280a1037e243449e81d11932023c5a383f9051100b602080130156000c05c891d0b4a25142048031031e23ec0b08f6d15321c7c3ce803f005902e60558031083e005c680401d87220072055c079002600c405588fb034a060c01b80ef03622434323864b125502ce2c980c281430fbc09c4093825e02ca048c0171fb5023e01d885c804f0754013406b8cee3882032c0130082024a029c01301710146009806520a900fe28a80868043002401f8050803b0ecc029401b80360084011401b8026024400d8a89005200dc050801704e6166405e808d1afd006e0358073006e024405e802b0962023c2f98a89010e376c00e867f004e013c00b85ed0d82006c68740bd808a00aa048c02b010b00dc0238084811b17742e78005025e00dc27780670166030422c808f0e06013a041c01300ba01bc01b801709c213746608241012a2a2428d8598807f00fc041406d8c8e25f200acdcb1395004e00a801300d9009e28f808680370aac15b40138026005600a801b004d022605d80c880ff2a9c55781c7155101365f18be70cca2f5a025c773206101160028586806b001401a4043809e127403b403983060572018c0050055006e00a8005808a0014008c02f013601ca002c0050022013427280330035004600280330022011401c8ae8800b00c40228011009a002406280051552069c5444031808a00440268aaf00120014062402180d61af40394011836e004200dc01b00660084272803080732fcc0ef8bd480631b14025820280230234020809300d600c40198045009a36e4021807f00721bb4099860500de01dc04880730022017c6ca82f705d23d12021c033008a0134017804280ff0114035807f008a01340468db900d604140328c9501121edc02280310066017426e8087014a3652020c04100d5015602a8028816714fc0c6408581660026037807300122f640808d388023017c00b84e1012202f40428d948013031c0e681a7179d001600b801106ce3a1400480050a4d010e3bf8072807f00fc0218cd48193005c00740c795c2071c56d4027804e161a009c045002502ce05980068187010c09587b1219902fe00b803709b500460088087007e11742e785cb05ba148205dc03300d5014602880071be6054a05cc917031624d2059c61500e5026e30c8006810717dc041400181360002057c195000102b6065800080ab015400040998132000203fc07f0001029e1258000814b0334000409d81fe0002049c28f000102460f48000811f35ec00040879b920002041c14d000101f644e800080f3083400040778bc60002039c251000101be130800080db109c000406b8d120002034cd41000101767be800080b33afc0004057987e0002027c725000101362be8000808f15ec00040458b020002020c6cd000100ee2838000806f140c00040358b7a0002019c5b9000100c62da8000804316cc000401f8b3a000200bc59b0001004e00080130a2201640788001002e004c28880590291005e00085110b36016400f8cc11de6047c00085110072136413080e71b1e05342598016803f000426b80210062007c03280c3002d00c6000801309ae016428880308043000400984d7005601642888021006335f4028402b9daa0002013c0010186) (ReplayFast.packedGroup 4 0x2dc400480071f6226c2003cc99000d0026002800700022dc41cc805a800f00140008b71000e04941a789b0800f00ac1fc80bb011202a47008f53026a00340308063000e10642bc4007800a028c00085730016015403c80070092008c5ed8b87001202c41af81c2801b0fe47a980a31c0204d405d85730016015403c80210136008a005c0050002002c0c0823b13ed002e1db8150800302bc5b88001024a0d3c5b88001024a002c2b983690fba1e4c03c80290a2e14942298c13009e1c4c4e5400b8092069410f400180160e64006800f0a720002007c70b1bd5003600b804b0439002e2b9800b00f20032005c0ad16e200a400781bf082e0054022800a802b27541fb804b02fd003e5b889dd0d26058400e400d883e01c4011400b834a060c0388be280132d7c0198b5c800b07bc002801f03a20194004800b001e057c034800d002a021c0498d7f08d20232006c0651b52023c0af852d03a207bc006808700d62d92006cd9b001a11a403740159c021a1c5b2400f803e003a005c009000a007c005800f80fa0152005c23d000a01940058009193225f41f6806d03a2021c28a800f0ab604c43ee87df0f261d04292801b08a6013c05180390541001600c8005002200940148183004602c4017803f009216945e4802d00ae0052012c03b0052)) (q (ReplayFast.packedGroup 1 0x4018801100250006020800500022dc40038003135a07cc4d840039f2a001400080070ae628340df8397027608e4393805508a6000a003c0050002) (ReplayFast.packedGroup 0 0x5c01b80350006000407b4003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26882 : (runProg 6 (evenMask 217) (s26882,get4 s26882 0) p26882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h102 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s26882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z5223,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1554 29),(R (R (R Z7486 u16 16) u58 58) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z167 u20 20),Z4210,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1051 29),Z5738,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1826,(R Z7809 u58 58),Z1826,Z1826⟩,(R Z2942 u125 125)⟩,⟨⟨Z357,Z4746,Z357,Z357⟩,⟨Z1235,(R Z6853 u58 58),Z1235,Z1235⟩,(R u103 (R u102 Z2057 102) 103),Z3399⟩,⟨⟨Z551,Z4960,Z551,Z551⟩,⟨Z1411,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1411,Z1411⟩,Z2286,Z3654⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4062,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z907 u20 20),Z5271,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1606,(R Z7647 u24 24),Z1606,Z1606⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z244 u101 101),Z4350,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1119 u24 24),(R (R Z6305 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1848,(R Z3049 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4778,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2133 u106 106),Z3464⟩,⟨⟨Z575,Z5007,Z575,Z575⟩,⟨Z1442,(R (R (R (R Z7431 u16 16) u24 24) u58 58) u80 80),Z1442,Z1442⟩,(R u45 Z2383 45),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4104,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u20 20),Z5458,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1657 u80 80),(R (R Z7672 u24 24) u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2734⟩,⟨⟨Z285,Z4450,Z285,Z285⟩,⟨Z1146,(R (R Z6482 u24 24) u58 58),Z1146,Z1146⟩,Z1869,(R u127 Z3246 127)⟩,⟨⟨Z486,Z4832,Z486,Z486⟩,⟨Z1349,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1349,Z1349⟩,Z2223,Z3531⟩,⟨⟨(R Z612 u80 80),Z5092,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2485 u80 80) u111 111),Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4147,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1026 84),Z5546,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1788 u39 39),(R (R Z7731 u58 58) u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u56 Z2841 56)⟩,⟨⟨(R u103 Z330 103),Z4567,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1184,(R (R Z6787 u16 16) u80 80),Z1184,Z1184⟩,(R u102 (R Z1974 u101 101) 102),Z3331⟩,⟨⟨Z522,Z4910,Z522,Z522⟩,⟨Z1381,(R (R Z7301 u16 16) u80 80),Z1381,Z1381⟩,(R u60 Z2248 60),Z3596⟩,⟨⟨Z714,Z5132,Z714,Z714⟩,⟨(R u29 Z1503 29),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2517 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5230,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R Z7510 u24 24),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u84 Z181 84),Z4231,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1076 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,(R (R Z7831 u58 58) u64 64),Z1831,Z1831⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4755,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u84 Z1244 84),Z6863,(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u103 Z2063 103),Z3433⟩,⟨⟨Z558,Z4969,Z558,Z558⟩,⟨Z1416,(R (R Z7419 u16 16) u80 80),Z1416,Z1416⟩,(R Z2293 u124 124),Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z922 84),Z5419,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7655 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2628⟩,⟨⟨Z258,Z4374,Z258,Z258⟩,⟨Z1125,(R (R Z6318 u16 16) u80 80),Z1125,Z1125⟩,Z1853,(R u60 Z3072 60)⟩,⟨⟨(R u65 Z440 65),Z4801,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,(R (R Z7075 u16 16) u80 80),Z1307,Z1307⟩,(R (R (R u42 Z2161 42) u46 46) u58 58),Z3489⟩,⟨⟨Z585,Z5058,Z585,Z585⟩,⟨(R u84 Z1450 84),(R (R Z7435 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,Z2440,Z3759⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,⟨(R u84 Z970 84),Z5494,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7679 u24 24) u58 58),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u102 Z2770 102)⟩,⟨⟨(R u102 Z289 102),Z4491,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1167,(R (R Z6733 u16 16) u80 80),Z1167,Z1167⟩,(R u102 Z1962 102),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z497,Z4844,Z497,Z497⟩,⟨Z1356,(R (R Z7196 u16 16) u80 80),Z1356,Z1356⟩,Z2230,Z3542⟩,⟨⟨(R Z616 u80 80),Z5103,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2505 49),Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4152,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1033 84),Z5598,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u103 Z1798 103),Z7741,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z334,Z4674,Z334,Z334⟩,⟨Z1193,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1193,Z1193⟩,(R u103 Z2013 103),Z3339⟩,⟨⟨Z533,Z4922,Z533,Z533⟩,⟨Z1386,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1386,Z1386⟩,(R u42 Z2253 42),Z3616⟩,⟨⟨(R Z720 u80 80),Z5143,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z7471 u16 16) u58 58) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2522,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5241,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R Z7635 u24 24),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u84 Z186 84),Z4318,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1091,Z6070,Z1091,Z1091⟩,Z1835,(R u60 Z3003 60)⟩,⟨⟨Z391,Z4762,Z391,Z391⟩,⟨(R u29 Z1260 29),(R (R Z6935 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u102 Z2071 102),Z3452⟩,⟨⟨Z562,Z4980,Z562,Z562⟩,⟨(R u60 Z1423 60),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4075,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,Z5431,Z926,Z926⟩,⟨Z1641,(R Z7661 u24 24),Z1641,Z1641⟩,(R u84 Z2664 84)⟩,⟨⟨(R Z270 u38 38),Z4404,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1135,(R (R Z6330 u16 16) u80 80),Z1135,Z1135⟩,Z1858,(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4813,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1328,(R (R Z7080 u16 16) u80 80),Z1328,Z1328⟩,Z2209,Z3496⟩,⟨⟨Z593,Z5062,Z593,Z593⟩,⟨(R Z1462 u124 124),(R (R Z7439 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1017 84),Z5516,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7687 u24 24) u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u56 Z2791 56)⟩,⟨⟨(R u102 Z293 102),Z4515,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1172 u24 24),Z6771,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u102 Z1966 102),Z3317⟩,⟨⟨(R Z507 u106 106),Z4862,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1360,(R (R Z7235 u24 24) u58 58),Z1360,Z1360⟩,(R Z2238 u111 111),Z3566⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5110,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R (R (R Z7458 u16 16) u58 58) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2509 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4170,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1037 84),Z5612,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1818,Z7769,Z1818,Z1818⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨(R u103 Z341 103),Z4734,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1198,Z6831,Z1198,Z1198⟩,(R (R u103 (R Z2027 u101 101) 103) u111 111),Z3353⟩,⟨⟨Z542,Z4926,Z542,Z542⟩,⟨Z1401,(R Z7382 u64 64),Z1401,Z1401⟩,(R u42 Z2257 42),Z3620⟩,⟨⟨(R Z745 u16 16),Z5208,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2532 49),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4052,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z901,Z5253,Z901,Z901⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7640 u24 24) u58 58),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u1 Z207 1),Z4330,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1114,(R (R Z6234 u16 16) u80 80),Z1114,Z1114⟩,Z1839,Z3041⟩,⟨⟨Z402,Z4771,Z402,Z402⟩,⟨Z1278,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1278,Z1278⟩,(R u45 Z2096 45),Z3458⟩,⟨⟨Z567,Z4991,Z567,Z567⟩,⟨(R u60 Z1432 60),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4084,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z953,Z5443,Z953,Z953⟩,⟨(R Z1653 u80 80),(R Z7667 u24 24),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2708 113)⟩,⟨⟨Z281,Z4427,Z281,Z281⟩,⟨Z1142,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1142,Z1142⟩,Z1864,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u42 Z472 42),Z4821,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1336,(R (R Z7117 u24 24) u64 64),Z1336,Z1336⟩,Z2214,Z3505⟩,⟨⟨Z601,Z5088,Z601,Z601⟩,⟨(R u29 Z1471 29),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2478,Z3773⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4142,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1021 84),Z5532,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z1751 102),Z7713,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z314,Z4533,Z314,Z314⟩,⟨Z1179,(R (R Z6783 u16 16) u80 80),Z1179,Z1179⟩,(R u102 Z1970 102),Z3321⟩,⟨⟨(R Z511 u106 106),Z4906,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1370,(R (R Z7296 u16 16) u80 80),Z1370,Z1370⟩,(R u42 Z2243 42),Z3585⟩,⟨⟨Z671,Z5121,Z671,Z671⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7462 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2513 113),Z3874⟩⟩,⟨⟨⟨Z163,Z4202,Z163,Z163⟩,⟨(R u84 Z1041 84),Z5667,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1822,(R Z7779 u58 58),Z1822,Z1822⟩,(R u113 Z2928 113)⟩,⟨⟨(R u103 Z346 103),Z4739,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1229,(R Z6845 u58 58),Z1229,Z1229⟩,Z2048,Z3375⟩,⟨⟨Z546,Z4952,Z546,Z546⟩,⟨Z1407,(R (R Z7404 u16 16) u80 80),Z1407,Z1407⟩,(R u60 Z2262 60),Z3641⟩,⟨⟨Z750,Z5212,Z750,Z750⟩,⟨(R u93 Z1532 93),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2552 113),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4007,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z830,Z5224,Z830,Z830⟩,⟨(R u29 Z1555 29),(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u84 Z173 84),Z4211,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u29 Z1056 29),Z5774,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1827,(R Z7815 u58 58),Z1827,Z1827⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z360,Z4751,Z360,Z360⟩,⟨(R u84 Z1238 84),Z6856,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u103 (R u102 Z2058 102) 103),Z3422⟩,⟨⟨Z554,Z4961,Z554,Z554⟩,⟨Z1412,(R (R Z7412 u16 16) u80 80),Z1412,Z1412⟩,(R (R Z2289 u106 106) u124 124),Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4063,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z5272,Z908,Z908⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7649 u24 24) u58 58),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2615 113)⟩,⟨⟨Z247,Z4351,Z247,Z247⟩,⟨(R Z1121 u24 24),(R (R Z6306 u16 16) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1849,(R u60 Z3060 60)⟩,⟨⟨(R u1 Z414 1),Z4779,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1293 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u42 Z2151 42),Z3465⟩,⟨⟨Z579,Z5015,Z579,Z579⟩,⟨(R u84 Z1444 84),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2386 45),Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4122,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z960 u20 20),Z5459,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1658 u80 80),(R Z7673 u24 24),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨(R u102 Z286 102),Z4451,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1147,(R Z6522 u58 58),Z1147,Z1147⟩,Z1870,(R u127 Z3255 127)⟩,⟨⟨Z488,Z4833,Z488,Z488⟩,⟨Z1353,(R (R Z7191 u16 16) u80 80),Z1353,Z1353⟩,Z2224,Z3536⟩,⟨⟨(R Z613 u80 80),Z5096,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7448 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R (R Z2486 u80 80) u111 111),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4148,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1027 84),Z5572,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1789,Z7733,Z1789,Z1789⟩,(R u56 Z2843 56)⟩,⟨⟨Z331,Z4568,Z331,Z331⟩,⟨Z1186,(R (R Z6788 u16 16) u80 80),Z1186,Z1186⟩,(R u102 (R Z1975 u101 101) 102),Z3333⟩,⟨⟨Z529,Z4911,Z529,Z529⟩,⟨Z1383,(R (R Z7303 u16 16) u80 80),Z1383,Z1383⟩,Z2249,Z3613⟩,⟨⟨Z715,Z5133,Z715,Z715⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7468 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2518 113),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5235,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z7511 u24 24) u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2579 49)⟩,⟨⟨Z182,Z4232,Z182,Z182⟩,⟨(R u93 Z1077 93),Z5998,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R (R Z7847 u58 58) u64 64),Z1832,Z1832⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4756,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1251 u120 120),(R Z6866 u58 58),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u103 Z2065 103),Z3434⟩,⟨⟨Z559,Z4973,Z559,Z559⟩,⟨(R u60 Z1417 60),(R (R (R Z7420 u16 16) u58 58) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R Z2294 u106 106) u124 124),Z3694⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4070,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z923 84),Z5420,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7657 u24 24) u58 58),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z259,Z4378,Z259,Z259⟩,⟨Z1131,(R (R Z6321 u16 16) u80 80),Z1131,Z1131⟩,Z1854,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4802,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1309,(R (R Z7076 u16 16) u80 80),Z1309,Z1309⟩,(R (R (R u42 Z2162 42) u46 46) u58 58),Z3491⟩,⟨⟨(R Z588 u16 16),Z5059,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1451,(R (R Z7436 u16 16) u80 80),Z1451,Z1451⟩,(R (R Z2456 u46 46) u64 64),Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4132,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,Z5509,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7681 u24 24) u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u102 Z2779 102)⟩,⟨⟨Z290,Z4495,Z290,Z290⟩,⟨(R Z1169 u24 24),(R Z6745 u58 58),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u102 Z1963 102),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z499,Z4849,Z499,Z499⟩,⟨Z1357,(R (R (R Z7199 u16 16) u58 58) u80 80),Z1357,Z1357⟩,Z2235,Z3560⟩,⟨⟨(R Z617 u80 80),Z5104,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2506 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4166,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1034 84),Z5602,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1800,Z7742,Z1800,Z1800⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨(R u103 Z335 103),Z4675,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1195,(R Z6822 u24 24),Z1195,Z1195⟩,(R u103 Z2022 103),Z3341⟩,⟨⟨Z536,Z4923,Z536,Z536⟩,⟨Z1388,Z7345,Z1388,Z1388⟩,(R u60 (R u42 Z2254 42) 60),Z3617⟩,⟨⟨(R Z721 u80 80),Z5151,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z7472 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2525 49),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5242,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z7636 u24 24),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u84 Z187 84),Z4319,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1095,(R (R Z6110 u16 16) u80 80),Z1095,Z1095⟩,Z1836,(R u60 Z3009 60)⟩,⟨⟨Z398,Z4763,Z398,Z398⟩,⟨(R u29 Z1261 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2074,Z3454⟩,⟨⟨Z563,Z4981,Z563,Z563⟩,⟨Z1425,(R (R (R Z7424 u16 16) u24 24) u80 80),Z1425,Z1425⟩,(R u109 Z2314 109),Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4077,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,Z5432,Z927,Z927⟩,⟨Z1643,(R Z7662 u24 24),Z1643,Z1643⟩,(R u84 Z2670 84)⟩,⟨⟨Z275,Z4422,Z275,Z275⟩,⟨Z1136,(R (R (R Z6338 u16 16) u58 58) u80 80),Z1136,Z1136⟩,Z1859,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z455,Z4814,Z455,Z455⟩,⟨(R Z1329 u58 58),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z1329 u58 58),(R Z1329 u58 58)⟩,Z2210,Z3498⟩,⟨⟨Z594,Z5063,Z594,Z594⟩,⟨(R u29 Z1468 29),(R (R Z7440 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2472,Z3764⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4138,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1018 84),Z5522,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1712,Z7689,Z1712,Z1712⟩,(R u56 Z2794 56)⟩,⟨⟨Z294,Z4516,Z294,Z294⟩,⟨(R Z1173 u24 24),(R (R Z6779 u16 16) u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u102 Z1967 102),Z3318⟩,⟨⟨(R Z508 u106 106),Z4863,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1362,(R Z7269 u58 58),Z1362,Z1362⟩,(R Z2240 u111 111),Z3572⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5115,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2510 113),Z3866⟩⟩,⟨⟨⟨Z141,Z4171,Z141,Z141⟩,⟨(R u84 Z1038 84),Z5638,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1819,Z7770,Z1819,Z1819⟩,Z2893⟩,⟨⟨(R u103 Z342 103),Z4736,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1199,Z6839,Z1199,Z1199⟩,(R (R u103 (R Z2029 u101 101) 103) u111 111),Z3357⟩,⟨⟨Z543,Z4927,Z543,Z543⟩,⟨Z1402,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1402,Z1402⟩,(R u60 (R u42 Z2258 42) 60),Z3632⟩,⟨⟨(R Z746 u16 16),Z5209,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2549 113),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4054,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z904 u20 20),Z5258,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1593 93),(R Z7641 u24 24),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z221 65),Z4332,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1116 u24 24),(R (R Z6294 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1845,(R u127 Z3042 127)⟩,⟨⟨(R Z403 u80 80),Z4772,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1281 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2121 109),Z3460⟩,⟨⟨Z568,Z4997,Z568,Z568⟩,⟨(R Z1434 u20 20),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u109 (R u102 Z2357 102) 109),Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4099,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z954,Z5448,Z954,Z954⟩,⟨Z1654,(R Z7669 u24 24),Z1654,Z1654⟩,(R u113 Z2714 113)⟩,⟨⟨(R u102 Z282 102),Z4446,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1143,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1143,Z1143⟩,Z1865,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨(R u42 Z475 42),Z4826,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1342,(R Z7134 u58 58),Z1342,Z1342⟩,Z2217,Z3506⟩,⟨⟨Z606,Z5089,Z606,Z606⟩,⟨(R u29 Z1473 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2482 u111 111),Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4143,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1022 84),Z5536,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 Z1757 102),(R Z7715 u58 58),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u127 Z2831 127)⟩,⟨⟨Z317,Z4534,Z317,Z317⟩,⟨Z1180,(R (R Z6784 u16 16) u80 80),Z1180,Z1180⟩,(R u102 (R Z1971 u101 101) 102),Z3325⟩,⟨⟨Z512,Z4907,Z512,Z512⟩,⟨Z1374,(R (R Z7298 u16 16) u80 80),Z1374,Z1374⟩,(R u60 (R u42 Z2245 42) 60),Z3589⟩,⟨⟨(R Z692 u16 16),Z5122,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1500,(R (R Z7463 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2514 113),Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4203,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1042,Z5693,Z1042,Z1042⟩,⟨Z1823,(R Z7781 u64 64),Z1823,Z1823⟩,(R u113 Z2933 113)⟩,⟨⟨Z347,Z4740,Z347,Z347⟩,⟨Z1230,Z6848,Z1230,Z1230⟩,(R u56 Z2049 56),Z3392⟩,⟨⟨Z547,Z4953,Z547,Z547⟩,⟨Z1408,(R (R Z7405 u16 16) u80 80),Z1408,Z1408⟩,Z2273,Z3642⟩,⟨⟨(R Z771 u80 80),Z5216,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z7483 u16 16) u58 58) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2553 113),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5225,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u84 Z175 84),Z4215,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1057 29),Z5954,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,(R Z7824 u58 58),Z1828,Z1828⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z366,Z4753,Z366,Z366⟩,⟨(R u84 Z1239 84),Z6857,(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u103 (R u102 Z2060 102) 103),Z3427⟩,⟨⟨Z556,Z4966,Z556,Z556⟩,⟨Z1413,(R (R Z7414 u16 16) u80 80),Z1413,Z1413⟩,(R (R Z2291 u106 106) u124 124),Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z920 84),Z5298,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7651 u24 24) u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2616 113)⟩,⟨⟨Z250,Z4352,Z250,Z250⟩,⟨Z1122,(R (R Z6310 u16 16) u80 80),Z1122,Z1122⟩,Z1850,(R u60 Z3061 60)⟩,⟨⟨(R u1 Z420 1),Z4799,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1299 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R (R (R u42 Z2157 42) u46 46) u58 58),Z3467⟩,⟨⟨Z580,Z5016,Z580,Z580⟩,⟨Z1445,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z1445,Z1445⟩,(R u45 Z2395 45),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z967 84),Z5467,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7676 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u62 (R u56 Z2745 56) 62)⟩,⟨⟨Z287,Z4452,Z287,Z287⟩,⟨Z1148,Z6606,Z1148,Z1148⟩,(R (R Z1894 u38 38) u39 39),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z491,Z4838,Z491,Z491⟩,⟨Z1354,(R (R Z7193 u16 16) u80 80),Z1354,Z1354⟩,Z2225,Z3538⟩,⟨⟨(R Z614 u80 80),Z5097,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1484 93),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2490 49),Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4150,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1028 84),Z5587,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1791 u39 39),Z7735,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u56 Z2846 56)⟩,⟨⟨Z332,Z4571,Z332,Z332⟩,⟨Z1187,(R (R (R Z6790 u16 16) u58 58) u80 80),Z1187,Z1187⟩,(R u103 Z2009 103),Z3335⟩,⟨⟨Z530,Z4915,Z530,Z530⟩,⟨Z1384,(R (R (R Z7304 u16 16) u58 58) u80 80),Z1384,Z1384⟩,(R u60 Z2250 60),Z3614⟩,⟨⟨(R Z718 u80 80),Z5138,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z7469 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2519 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5236,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R Z7571 u24 24),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2587 49)⟩,⟨⟨(R u84 Z184 84),Z4235,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1082 93),Z6030,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1833,Z2999⟩,⟨⟨Z380,Z4757,Z380,Z380⟩,⟨Z1254,(R Z6868 u64 64),Z1254,Z1254⟩,(R u102 Z2067 102),Z3437⟩,⟨⟨Z560,Z4974,Z560,Z560⟩,⟨Z1419,(R (R Z7421 u16 16) u80 80),Z1419,Z1419⟩,(R u45 Z2302 45),Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4071,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z924 84),Z5425,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7659 u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z261,Z4384,Z261,Z261⟩,⟨Z1133,(R (R Z6322 u16 16) u80 80),Z1133,Z1133⟩,Z1855,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4807,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,(R (R Z7077 u16 16) u80 80),Z1315,Z1315⟩,Z2189,Z3493⟩,⟨⟨(R Z590 u16 16),Z5060,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1453 84),(R (R Z7437 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3761⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z988,Z5510,Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7685 u24 24) u58 58),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u102 Z291 102),Z4496,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1170 u24 24),(R (R Z6749 u16 16) u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u102 Z1964 102),(R u127 Z3300 127)⟩,⟨⟨Z502,Z4853,Z502,Z502⟩,⟨Z1358,(R (R Z7200 u16 16) u80 80),Z1358,Z1358⟩,(R Z2236 u111 111),Z3563⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5105,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2507 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4167,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1035 84),Z5603,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z1809 103),(R Z7745 u58 58),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R u103 Z336 103),Z4676,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1196,(R (R Z6826 u24 24) u58 58),Z1196,Z1196⟩,(R (R u103 (R Z2024 u101 101) 103) u111 111),Z3351⟩,⟨⟨Z539,Z4924,Z539,Z539⟩,⟨Z1389,Z7370,Z1389,Z1389⟩,(R u42 Z2255 42),Z3618⟩,⟨⟨Z722,Z5152,Z722,Z722⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2526 49),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4050,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z5248,Z883,Z883⟩,⟨(R u93 Z1590 93),(R Z7637 u24 24),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2602 113)⟩,⟨⟨Z189,Z4322,Z189,Z189⟩,⟨Z1101,Z6138,Z1101,Z1101⟩,Z1837,(R u127 Z3037 127)⟩,⟨⟨(R Z400 u80 80),Z4769,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1266 29),(R (R (R Z6943 u16 16) u58 58) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2083,Z3455⟩,⟨⟨Z564,Z4985,Z564,Z564⟩,⟨(R u60 Z1426 60),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2317 109),Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4078,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z934,Z5437,Z934,Z934⟩,⟨Z1647,(R (R Z7664 u24 24) u58 58),Z1647,Z1647⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z276,Z4425,Z276,Z276⟩,⟨Z1137,(R (R Z6341 u16 16) u80 80),Z1137,Z1137⟩,Z1861,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z459,Z4815,Z459,Z459⟩,⟨(R Z1330 u58 58),(R Z7111 u24 24),(R Z1330 u58 58),(R Z1330 u58 58)⟩,Z2211,Z3500⟩,⟨⟨Z595,Z5067,Z595,Z595⟩,⟨(R u29 Z1469 29),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2473,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4139,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1019 84),Z5526,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1735 u38 38),Z7705,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z300,Z4530,Z300,Z300⟩,⟨Z1175,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1175,Z1175⟩,(R u102 Z1968 102),Z3319⟩,⟨⟨(R Z509 u106 106),Z4889,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1368,(R (R Z7294 u16 16) u80 80),Z1368,Z1368⟩,(R Z2241 u111 111),Z3574⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5116,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2511 113),Z3868⟩⟩,⟨⟨⟨Z159,Z4172,Z159,Z159⟩,⟨(R u84 Z1039 84),Z5653,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1820,(R Z7773 u58 58),Z1820,Z1820⟩,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z344 103),Z4737,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1200,Z6840,Z1200,Z1200⟩,Z2030,Z3359⟩,⟨⟨Z544,Z4931,Z544,Z544⟩,⟨Z1404,(R (R Z7400 u16 16) u80 80),Z1404,Z1404⟩,(R u60 Z2259 60),Z3633⟩,⟨⟨(R Z747 u16 16),Z5210,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z7480 u16 16) u58 58) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2550 113),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z905 u20 20),Z5262,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7642 u24 24) u64 64),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u65 Z226 65),Z4346,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1117 u24 24),(R (R Z6298 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1846,(R u127 Z3043 127)⟩,⟨⟨(R Z404 u80 80),Z4773,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1286 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2122 109),Z3462⟩,⟨⟨Z573,Z5002,Z573,Z573⟩,⟨Z1440,(R (R (R Z7429 u16 16) u24 24) u80 80),Z1440,Z1440⟩,(R u109 Z2359 109),Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z957 u20 20),Z5449,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z7670 u24 24) u58 58),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u102 Z283 102),Z4447,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1144,(R Z6390 u58 58),Z1144,Z1144⟩,Z1866,(R u127 Z3242 127)⟩,⟨⟨(R u42 Z477 42),Z4827,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1347,(R Z7149 u58 58),Z1347,Z1347⟩,Z2218,Z3527⟩,⟨⟨Z607,Z5090,Z607,Z607⟩,⟨(R u29 Z1474 29),(R (R Z7445 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2483 u80 80) u111 111),Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),Z5537,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1762 u106 106),(R Z7717 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u103 Z2832 103)⟩,⟨⟨Z328,Z4535,Z328,Z328⟩,⟨Z1181,(R (R Z6785 u16 16) u80 80),Z1181,Z1181⟩,(R u102 (R Z1972 u101 101) 102),Z3327⟩,⟨⟨Z518,Z4908,Z518,Z518⟩,⟨Z1375,(R (R Z7299 u16 16) u80 80),Z1375,Z1375⟩,(R u42 Z2246 42),Z3591⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5127,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1501 29),(R (R (R Z7465 u16 16) u58 58) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2515 113),Z3876⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4206,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1044 29),Z5711,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z7797,Z1824,Z1824⟩,(R u113 Z2934 113)⟩,⟨⟨Z353,Z4741,Z353,Z353⟩,⟨(R u84 Z1232 84),Z6849,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u56 Z2050 56),Z3393⟩,⟨⟨Z548,Z4955,Z548,Z548⟩,⟨Z1409,(R (R (R Z7408 u16 16) u58 58) u80 80),Z1409,Z1409⟩,Z2275,Z3644⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5217,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1552 u126 126),(R (R Z7484 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2554 113),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4025,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5229,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z7501 u24 24),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2576 49)⟩,⟨⟨Z176,Z4216,Z176,Z176⟩,⟨(R u93 Z1070 93),Z5958,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,(R Z7826 u64 64),Z1830,Z1830⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4754,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1241,(R Z6860 u58 58),Z1241,Z1241⟩,(R u103 Z2061 103),Z3432⟩,⟨⟨Z557,Z4968,Z557,Z557⟩,⟨Z1414,(R (R Z7415 u16 16) u80 80),Z1414,Z1414⟩,(R (R Z2292 u106 106) u124 124),Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4067,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z921 84),Z5418,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7653 u24 24),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2617 113)⟩,⟨⟨Z255,Z4370,Z255,Z255⟩,⟨Z1124,(R (R Z6314 u16 16) u80 80),Z1124,Z1124⟩,Z1852,(R u60 Z3062 60)⟩,⟨⟨(R u65 Z434 65),Z4800,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,(R (R Z7074 u16 16) u80 80),Z1304,Z1304⟩,(R (R (R u42 Z2159 42) u46 46) u58 58),Z3488⟩,⟨⟨Z581,Z5042,Z581,Z581⟩,⟨(R u84 Z1447 84),(R (R Z7434 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,Z2435,Z3758⟩⟩,⟨⟨⟨Z87,Z4124,Z87,Z87⟩,⟨(R u84 Z969 84),Z5468,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7677 u24 24) u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨(R u102 Z288 102),Z4470,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1160,(R Z6650 u64 64),Z1160,Z1160⟩,(R u102 Z1961 102),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z496,Z4843,Z496,Z496⟩,⟨Z1355,(R (R Z7195 u16 16) u80 80),Z1355,Z1355⟩,Z2229,Z3540⟩,⟨⟨Z615,Z5102,Z615,Z615⟩,⟨(R u93 Z1485 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2497 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4151,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1032 84),Z5593,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 Z1796 103),(R Z7738 u58 58),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u56 Z2852 56)⟩,⟨⟨(R u103 Z333 103),Z4572,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1190,(R (R Z6791 u16 16) u80 80),Z1190,Z1190⟩,(R u103 Z2010 103),Z3337⟩,⟨⟨Z531,Z4916,Z531,Z531⟩,⟨Z1385,(R (R Z7305 u16 16) u80 80),Z1385,Z1385⟩,(R u60 Z2252 60),Z3615⟩,⟨⟨(R Z719 u80 80),Z5142,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z7470 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2521 113),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4030,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5237,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R Z7609 u58 58),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2588 49)⟩,⟨⟨Z185,Z4314,Z185,Z185⟩,⟨(R u93 Z1083 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1834,(R u60 Z3002 60)⟩,⟨⟨Z382,Z4758,Z382,Z382⟩,⟨(R u29 Z1255 29),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u102 Z2069 102),Z3451⟩,⟨⟨Z561,Z4979,Z561,Z561⟩,⟨(R u60 Z1420 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2305 45),Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4074,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z925 84),Z5426,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1637,(R Z7660 u24 24),Z1637,Z1637⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R Z269 u38 38),Z4402,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1134,(R (R Z6326 u16 16) u80 80),Z1134,Z1134⟩,Z1856,(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4808,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,(R (R (R Z7079 u16 16) u58 58) u80 80),Z1321,Z1321⟩,Z2198,Z3495⟩,⟨⟨(R Z591 u16 16),Z5061,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u84 Z1456 84),(R (R Z7438 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1016 84),Z5515,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7686 u24 24) u58 58) u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2787⟩,⟨⟨(R u102 Z292 102),Z4514,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1171 u24 24),(R (R Z6764 u16 16) u80 80),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u102 Z1965 102),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z506,Z4854,Z506,Z506⟩,⟨Z1359,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1359,Z1359⟩,(R Z2237 u111 111),Z3564⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5109,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2508 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4168,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1036 84),Z5611,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1815,(R Z7751 u58 58),Z1815,Z1815⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z340,Z4733,Z340,Z340⟩,⟨Z1197,(R (R Z6828 u24 24) u64 64),Z1197,Z1197⟩,(R (R u103 (R Z2025 u101 101) 103) u111 111),Z3352⟩,⟨⟨Z541,Z4925,Z541,Z541⟩,⟨Z1396,(R Z7374 u58 58),Z1396,Z1396⟩,(R u60 (R u42 Z2256 42) 60),Z3619⟩,⟨⟨Z724,Z5178,Z724,Z724⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z7476 u16 16) u58 58) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2529 49),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4051,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z900,Z5252,Z900,Z900⟩,⟨(R u93 Z1591 93),(R Z7638 u24 24),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1113,(R Z6222 u58 58),Z1113,Z1113⟩,Z1838,(R u127 Z3038 127)⟩,⟨⟨(R Z401 u80 80),Z4770,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1267 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u45 (R u42 Z2084 42) 45),Z3456⟩,⟨⟨Z565,Z4986,Z565,Z565⟩,⟨(R u60 Z1429 60),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2324 109),Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,Z5438,Z936,Z936⟩,⟨Z1650,(R (R Z7666 u24 24) u64 64),Z1650,Z1650⟩,(R u49 Z2682 49)⟩,⟨⟨(R u102 Z277 102),Z4426,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1141,(R (R Z6342 u16 16) u80 80),Z1141,Z1141⟩,Z1862,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z471,Z4820,Z471,Z471⟩,⟨(R Z1333 u58 58),(R (R Z7115 u24 24) u58 58),(R Z1333 u58 58),(R Z1333 u58 58)⟩,Z2212,Z3503⟩,⟨⟨Z600,Z5068,Z600,Z600⟩,⟨(R u29 Z1470 29),(R (R Z7442 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2475,Z3767⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4140,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1020 84),Z5527,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z1750 102),(R Z7709 u58 58),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u127 Z2828 127)⟩,⟨⟨Z308,Z4531,Z308,Z308⟩,⟨Z1177,(R (R Z6782 u16 16) u80 80),Z1177,Z1177⟩,(R u102 Z1969 102),Z3320⟩,⟨⟨(R Z510 u106 106),Z4904,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1369,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1369,Z1369⟩,Z2242,Z3579⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5117,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z7461 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2512 113),Z3873⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4194,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1040 84),Z5658,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1821,Z7776,Z1821,Z1821⟩,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z345 103),Z4738,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1228 84),Z6842,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u56 Z2047 56),Z3372⟩,⟨⟨Z545,Z4932,Z545,Z545⟩,⟨Z1406,(R (R Z7403 u16 16) u80 80),Z1406,Z1406⟩,(R u60 Z2261 60),Z3639⟩,⟨⟨(R Z748 u16 16),Z5211,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2551 113),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z906 u20 20),Z5263,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z7645 u24 24),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z232 65),Z4349,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1847,(R u127 Z3044 127)⟩,⟨⟨(R Z405 u80 80),Z4774,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1287 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2128 109),Z3463⟩,⟨⟨Z574,Z5006,Z574,Z574⟩,⟨(R u84 Z1441 84),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 (R u102 Z2364 102) 109),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4103,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z958 u20 20),Z5454,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1656 u80 80),(R Z7671 u24 24),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨Z284,Z4449,Z284,Z284⟩,⟨Z1145,(R Z6450 u24 24),Z1145,Z1145⟩,Z1867,(R u127 Z3244 127)⟩,⟨⟨(R u42 Z478 42),Z4828,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1348,(R Z7155 u58 58),Z1348,Z1348⟩,Z2219,Z3528⟩,⟨⟨Z611,Z5091,Z611,Z611⟩,⟨(R u29 Z1475 29),(R (R Z7446 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2484 u80 80) u111 111),Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),Z5545,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1765,(R Z7726 u64 64),Z1765,Z1765⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z329,Z4536,Z329,Z329⟩,⟨Z1183,(R (R Z6786 u16 16) u80 80),Z1183,Z1183⟩,(R u102 (R Z1973 u101 101) 102),Z3328⟩,⟨⟨Z519,Z4909,Z519,Z519⟩,⟨Z1380,(R (R Z7300 u16 16) u80 80),Z1380,Z1380⟩,Z2247,Z3594⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5128,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1502 29),(R (R Z7466 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2516 113),Z3877⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4207,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u29 Z1050 29),Z5712,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1825,(R Z7800 u58 58),Z1825,Z1825⟩,(R u113 Z2939 113)⟩,⟨⟨Z354,Z4745,Z354,Z354⟩,⟨(R u84 Z1233 84),Z6850,(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R (R Z2052 u38 38) u39 39),Z3395⟩,⟨⟨Z550,Z4956,Z550,Z550⟩,⟨Z1410,(R (R Z7409 u16 16) u80 80),Z1410,Z1410⟩,Z2277,Z3651⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5222,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1553,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1553,Z1553⟩,(R u113 Z2555 113),Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26882 ok26882)
