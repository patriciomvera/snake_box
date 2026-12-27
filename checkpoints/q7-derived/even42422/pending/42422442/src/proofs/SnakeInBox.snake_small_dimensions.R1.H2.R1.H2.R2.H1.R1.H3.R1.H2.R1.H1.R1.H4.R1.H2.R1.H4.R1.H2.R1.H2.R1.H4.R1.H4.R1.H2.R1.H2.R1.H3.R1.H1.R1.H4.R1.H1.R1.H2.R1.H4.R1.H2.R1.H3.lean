import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s39880 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375389) (lf 972885280778911752) (lf 90117)) (node (lf 1044936279761125512) (lf 1116992774085738550) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595147913) (lf 94563637772332) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 85221547401228) (lf 7986798663) (lf 7986798663))) (node (node (lf 4899020805) (lf 3359055) (lf 9076861011850404134926) (lf 4899020805)) (node (lf 16308920467) (lf 117658683621454) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465414) (lf 1116988373153251374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 891797947900542990) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 3408255) (lf 8781587017975575740452) (lf 1204243)) (node (lf 516139) (lf 9297933719155262193694) (lf 516139) (lf 516139)) (node (lf 136904298930377) (lf 9298023804341949300790) (lf 136904298930377) (lf 136904298930377)) (node (lf 69826975260759) (lf 1071947981182058534) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1288063580368977934) (lf 94568939421740) (lf 8781587036667273412678) (lf 1288063580368977934)) (node (lf 1581241) (lf 1134993975838146590) (lf 1581241) (lf 1581241)) (node (lf 193520556818524) (lf 8265060189303468556360) (lf 193520556818524) (lf 193520556818524)) (node (lf 114852565098911132447113276) (lf 1130533262801600592) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335443) (lf 3326245) (lf 1044953869933412360) (lf 1335443)) (node (lf 4094009381) (lf 105558351306816) (lf 4094009381) (lf 4094009381)) (node (lf 1663051) (lf 9372080991117006307372) (lf 1663051) (lf 1663051)) (node (lf 8121032805) (lf 882790748243132424) (lf 8121032805) (lf 8121032805))) (node (node (lf 11476770955) (lf 3359067) (lf 7674737328758622568468) (lf 11476770955)) (node (lf 134702591025301) (lf 123156241842260) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 819754093865517108) (lf 14027432137) (lf 14027432137)) (node (lf 7449944145) (lf 1130511268542185492) (lf 7449944145) (lf 7449944145))) (node (node (lf 5704687637) (lf 810734798842003486) (lf 1044953871946678310) (lf 5704687637)) (node (lf 2056363) (lf 7527082316872943042590) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 1144014369366589494) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 130854233006190) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 900815587818102830) (lf 8707908152260916215888) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 7527055302971760164908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827427) (lf 9371954905720602493000) (lf 827427) (lf 827427)) (node (lf 9408965512754617893054) (lf 134154915111028) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 7674737324360576057356) (lf 11074084997)) (node (lf 3154468903) (lf 1135012670153392192) (lf 3154468903) (lf 3154468903)) (node (lf 59928820162573) (lf 8264961095818015064110) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1130537656016338952) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758472325) (lf 3309923) (lf 7305658333195195957270) (lf 13758472325)) (node (lf 11437512780695877238806) (lf 1135024764781297750) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 64327135043605) (lf 9298059832039456702516) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 1044920335768289302) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650327059) (lf 89620801552414) (lf 1062963873617641552) (lf 30238650327059)) (node (lf 12685058221) (lf 9371765731446508404766) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 9150485886046581620800) (lf 6510321741) (lf 6510321741)) (node (lf 206716307144808) (lf 1062957274601717828) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 125906229502117) (lf 1144021519413788718) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 9371756731943835041836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925315) (lf 9371909871923351961676) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 1130538762238869612) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 8560027918612425900046) (lf 4764852231)) (node (lf 1071961176664260750) (lf 1144024269602144328) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960629957) (lf 9298059828740921819182) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 138003205947404) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671480967) (lf 3252619) (lf 7305658340891777351716) (lf 10671480967)) (node (lf 106115288719541) (lf 1144050655733727352) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 1135006070466052148) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028021) (lf 1107975678689460260) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1543675913) (lf 783720896249823267) (lf 9002902928456405270596) (lf 1543675913)) (node (lf 12953575599) (lf 918821190637289502) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 963875879145603136) (lf 8523620447) (lf 8523620447)) (node (lf 16712016057) (lf 1044943973456347206) (lf 16712016057) (lf 16712016057))) (node (node (lf 100617059360903) (lf 1135006073083625524) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 9298023798844391161900) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 1144052852273938510) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 7305586267904576503816) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 9002893888271801679880) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1144014371850010678) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 1135001672419491884) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 698134917183275016) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004103) (lf 3277139) (lf 8781388850795878055956) (lf 13490004103)) (node (lf 64324987412501) (lf 123158389325902) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 9298122879135705120814) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 1044920335231418382) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 3539327) (lf 1062968270321975332) (lf 10134659219)) (node (lf 1548467) (lf 7379481342685233922078) (lf 1548467) (lf 1548467)) (node (lf 136354006221000) (lf 8265042165009354391606) (lf 136354006221000) (lf 136354006221000)) (node (lf 113039213253971786519593046) (lf 1130538757541249062) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10551960982613777367054) (lf 1008900885470511148) (lf 1062968272603676742) (lf 10551960982613777367054)) (node (lf 614467) (lf 9298122870339612098590) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 1008916274136858696) (lf 15101321425) (lf 15101321425)) (node (lf 16980484317) (lf 1130537660848177232) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 872488965) (lf 3309863) (lf 1108004264716713992) (lf 872488965)) (node (lf 59926403915789) (lf 105558753960000) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 810743595673223214) (lf 5302214667) (lf 5302214667)) (node (lf 15638257865) (lf 936833943771676680) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 9076734914359372414996) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 136347495596099) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 9371765743541136310324) (lf 1728595) (lf 1728595)) (node (lf 893009) (lf 1044920335634071572) (lf 893009) (lf 893009))) (node (node (lf 10000416900) (lf 878301993499017246) (lf 936856486981271620) (lf 10000416900)) (node (lf 4362575917) (lf 8264952079822667284510) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 1144014369366638646) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 138005219573878) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 95662746484771) (lf 1062977069904658536) (lf 1351717)) (node (lf 125907571875973) (lf 8264925065921484406828) (lf 125907571875973) (lf 125907571875973)) (node (lf 548899) (lf 963882476215320652) (lf 548899) (lf 548899)) (node (lf 17114800353) (lf 1130533264412213352) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 8707800028486463782924) (lf 13221601413)) (node (lf 34637770711055) (lf 1144019866924638272) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 7379562416274619760686) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 698139315498287116) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3359083) (lf 1107986673470193686) (lf 1171471)) (node (lf 135802102669463) (lf 1144031961552699459) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308434414017740820) (lf 7896125296833490157620) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66528306159701) (lf 747687708499165220) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 118208171532435) (lf 1008895937332641822) (lf 130856380727406) (lf 118208171532435)) (node (lf 1564735) (lf 864777995511398430) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 918839882737614912) (lf 8389369941) (lf 8389369941)) (node (lf 16712130777) (lf 1098986069473263684) (lf 16712130777) (lf 16712130777))) (node (node (lf 30239724199943) (lf 878307492533633076) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023060679) (lf 819749695819005996) (lf 127008023060679) (lf 127008023060679)) (node (lf 8929278100447367282850) (lf 9372081008709192351820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 1130538762373087342) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 7674728318260832927758) (lf 10134560903)) (node (lf 385069) (lf 112163272949836) (lf 385069) (lf 385069)) (node (lf 8117504253868195217548) (lf 8265060175009817395246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 1071941932861472780) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 3539321) (lf 891813892295540772) (lf 96217938911367)) (node (lf 136902151184567) (lf 1144052856904466556) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 9371909858729212428340) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 1130511269750145062) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 18790662152) (lf 878300894926897196) (lf 8781587035567761784900) (lf 18790662152)) (node (lf 12819292319) (lf 9150503881753393463326) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 1144019866924777536) (lf 6376054815) (lf 6376054815)) (node (lf 1024123) (lf 1071965573368102982) (lf 1024123) (lf 1024123))) (node (node (lf 11208532105) (lf 1144013269854871604) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 900814489111822380) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1117015860944044116) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 972867688592605192) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 8707754990291166740488) (lf 1335429)) (node (lf 11611234443) (lf 900825489529700416) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013001) (lf 1135001672419541036) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 1130484879457419272) (lf 16040911047) (lf 16040911047))) (node (node (lf 1646729) (lf 3391829) (lf 1062950677062189076) (lf 1646729)) (node (lf 11363716799950764785684) (lf 138546787237955) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750412361) (lf 9371954891426951331886) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654017663206) (lf 1130534357884059662) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161207443) (lf 117660831105059) (lf 972885282792177702) (lf 14161207443)) (node (lf 1564851) (lf 7895990176750040891422) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 7896125297933001785398) (lf 761939) (lf 761939)) (node (lf 140204444672231) (lf 138001998348358) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1843359) (lf 1144021519279570988) (lf 8781695123058330501190) (lf 1843359)) (node (lf 1663171) (lf 9371954882630858309662) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 963880277192114248) (lf 15101305041) (lf 15101305041)) (node (lf 14093884496544902529118) (lf 127557845344360) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 972859992279531532) (lf 1409392645)) (node (lf 130303739076749) (lf 963877535526600768) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 9297969756748374245422) (lf 15772246155) (lf 15772246155)) (node (lf 16712016073) (lf 138003205914632) (lf 16712016073) (lf 16712016073))) (node (node (lf 3020005381) (lf 3440993) (lf 9076861015148939018260) (lf 3020005381)) (node (lf 9002857884217955877012) (lf 139646433132579) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102158438002440724053245970) (lf 7896071253637961613364) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986913395) (lf 1130537656821645332) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 900806791725080606) (lf 936857586492899398) (lf 1237015)) (node (lf 499765) (lf 7084369466302363254814) (lf 499765) (lf 499765)) (node (lf 1728715) (lf 9150593966940080570422) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 936856485035114564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274414894044026257412) (lf 963865988708352046) (lf 1099009165458571374) (lf 88255274414894044026257412)) (node (lf 1026930679425286276) (lf 6715425585324827770924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990885) (lf 1144026463994495052) (lf 1990885) (lf 1990885)) (node (lf 16980582593) (lf 1108013062084804712) (lf 16980582593) (lf 16980582593)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 1062968268711362572) (lf 7231862348606289805445)) (node (lf 131403384971431) (lf 109964249645128) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 7896071250339426730030) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501029) (lf 101165472776204) (lf 8389501029) (lf 8389501029))) (node (node (lf 43432789794823) (lf 3408241) (lf 972891878788300822) (lf 43432789794823)) (node (lf 135802505322663) (lf 1117015865977405536) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 9371864822732938641460) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528305913909) (lf 891802896575283236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782210711) (lf 1116979577060089886) (lf 1099005864776204392) (lf 118209782210711)) (node (lf 8523358271) (lf 9298023791147809767454) (lf 8523358271) (lf 8523358271)) (node (lf 1024093) (lf 9298077853035035983936) (lf 1024093) (lf 1024093)) (node (lf 136905775325369) (lf 1130538759554515012) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10847144907794593103878) (lf 98961684193332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035937878814244998) (lf 9371765739143089799212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258149) (lf 138546787287118) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 7674485120582419595272) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 7674737325460087685134) (lf 11208351879)) (node (lf 1466419) (lf 1135019267223158860) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 95663149400110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 1130538755796418572) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14026924173) (lf 3391869) (lf 1107986674409717796) (lf 14026924173)) (node (lf 16711622837) (lf 7084324430306089467934) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 9372080995515052818484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982748852) (lf 1130517866820010022) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1269899) (lf 878307491996762156) (lf 1062968272469459012) (lf 1269899)) (node (lf 17114325151) (lf 963857187447881758) (lf 17114325151) (lf 17114325151)) (node (lf 15101321431) (lf 9371909865326282195008) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 1107994370387132486) (lf 2072827) (lf 2072827))) (node (node (lf 15637733513) (lf 100060793061411) (lf 15637733513) (lf 15637733513)) (node (lf 114912455614661) (lf 9371846803936382615596) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 9371954913417183887446) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 8781397851398063046664) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 8707800026287440527368) (lf 1335431)) (node (lf 15771984011) (lf 918839888039215168) (lf 15771984011) (lf 15771984011)) (node (lf 8560226109437932765320) (lf 9150593961442522431532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 747682759421771784) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3408215) (lf 7305793440084505690132) (lf 5033271307)) (node (lf 103916265447589) (lf 117653516222499) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 7084369478396991160372) (lf 5436448841) (lf 5436448841)) (node (lf 139654017630382) (lf 1130494775867523092) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5704425491) (lf 878296495940796446) (lf 8560181054193896308774) (lf 5704425491)) (node (lf 1466539) (lf 9371729702649489375262) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 100061195911222) (lf 1007711) (lf 1007711)) (node (lf 136905775440055) (lf 16846094520) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 303139) (lf 864786796906020910) (lf 1062968273274765392) (lf 303139)) (node (lf 55531042086981) (lf 6641611587432091074604) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843417) (lf 1144024264971288648) (lf 1843417) (lf 1843417)) (node (lf 115457101795695841518534718) (lf 138004548747372) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 972867688861040652) (lf 4630683653)) (node (lf 1062944631225090188) (lf 1008913531800387648) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 7527091332868290822190) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 1130533257969762312) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988683) (lf 3539297) (lf 7674584207470803320854) (lf 11610988683)) (node (lf 34638307581975) (lf 1008923970718318659) (lf 34638307581975) (lf 34638307581975)) (node (lf 1089988771729391762) (lf 9371810779537410097204) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 882790749182656534) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691241495) (lf 918841536971112478) (lf 1098987173078532166) (lf 3691241495)) (node (lf 1024061) (lf 7896026205547059920926) (lf 1024061) (lf 1024061)) (node (lf 1663131) (lf 7527172407557188288576) (lf 1663131) (lf 1663131)) (node (lf 1693419988264583272) (lf 138003206406212) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12148056197) (lf 1116999921649516590) (lf 9076870070726705397868) (lf 12148056197)) (node (lf 56630151028807) (lf 810742496564248620) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990887) (lf 1135019264605585484) (lf 1990887) (lf 1990887)) (node (lf 1144052860462039232) (lf 1099008061853302892) (lf 1144052860462039232) (lf 1144052860462039232)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 6125057700878335901710) (lf 2617319431)) (node (lf 131403384938639) (lf 1008916280780783688) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 9371810776238875213870) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 1130512367516958732) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961593105863866925062) (lf 3228021) (lf 1062968269382451222) (lf 9961593105863866925062)) (node (lf 9076653869361651925142) (lf 1144037459110920259) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617996332616565440534) (lf 1116991671688085556) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 112434676543674628493180980) (lf 1044925283906158628) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 963870386419851410) (lf 1135014319085289502) (lf 972886384317087812) (lf 963870386419851410)) (node (lf 4228243487) (lf 8265042151815214858270) (lf 4228243487) (lf 4228243487)) (node (lf 138553499295948) (lf 1008911876090347584) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238745) (lf 118760544624710) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15503581351) (lf 1008905283517022260) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 864785692092792876) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 1144031961552699470) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 7674512142180183867400) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 8781587005880947834894) (lf 13356032135)) (node (lf 12148170899) (lf 10939433038) (lf 12148170899) (lf 12148170899)) (node (lf 43435743043599) (lf 1135002771931119662) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 101165472792590) (lf 1957999) (lf 1957999))) (node (node (lf 1155209) (lf 3506557) (lf 8560181053094384680996) (lf 1155209)) (node (lf 499763) (lf 774706002963824670) (lf 499763) (lf 499763)) (node (lf 9076798002144061472918) (lf 864791189650931766) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827109511255) (lf 1044926383417786406) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 156136825651212) (lf 918828892922937388) (lf 9076870048736472842308) (lf 156136825651212)) (node (lf 1581247) (lf 1144001175227056158) (lf 1581247) (lf 1581247)) (node (lf 17114587295) (lf 9298276011418640646208) (lf 17114587295) (lf 17114587295)) (node (lf 2072701) (lf 138003206504528) (lf 2072701) (lf 2072701))) (node (node (lf 15637880969) (lf 963870386754863158) (lf 15637880969) (lf 15637880969)) (node (lf 119311039013063) (lf 8265060173910305767468) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274567) (lf 9298276029010826690656) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 118759604944904) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 8560172030501967134728) (lf 548869)) (node (lf 127555698213000) (lf 1135007172595253302) (lf 127555698213000) (lf 127555698213000)) (node (lf 119311039013061) (lf 963864884029276204) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 90170356359204) (lf 7986798631) (lf 7986798631))) (node (node (lf 1188989884648439812) (lf 3408207) (lf 7674521155976508391444) (lf 1188989884648439812)) (node (lf 8929043885775664726162) (lf 117653516173379) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100948774286038799349235726) (lf 1135002771931168814) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 936833944174329870) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 3441023) (lf 9002947946860493013028) (lf 1543675923)) (node (lf 1007679) (lf 9371720695450234617886) (lf 1007679) (lf 1007679)) (node (lf 1117015867454570696) (lf 9371810780636921724982) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 65428660084791) (lf 1098969578946330662) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1288081172555022350) (lf 107213927120940) (lf 9002947965552190685254) (lf 1288081172555022350)) (node (lf 1597507) (lf 1144001175227105310) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 9298077857433082495048) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16980549869) (lf 1071971070926241872) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1062968268442927112) (lf 1597587)) (node (lf 3020201997) (lf 107215269249088) (lf 3020201997) (lf 3020201997)) (node (lf 5302231115) (lf 7084360467899201519662) (lf 5302231115) (lf 5302231115)) (node (lf 8121032777) (lf 1130511267736879112) (lf 8121032777) (lf 8121032777))) (node (node (lf 13624254603) (lf 3391835) (lf 972891878654083092) (lf 13624254603)) (node (lf 103915996881045) (lf 123151745450051) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 7896026217641687826484) (lf 15101206733) (lf 15101206733)) (node (lf 909417) (lf 891797948303196180) (lf 909417) (lf 909417))) (node (node (lf 3556941829) (lf 878300893987373086) (lf 1071975469710950438) (lf 3556941829)) (node (lf 9224227824150015983770) (lf 810734799580200990) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 963870381587464246) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 138004682702958) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368227) (lf 900827139535339566) (lf 8781695128555888640080) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 783720898397323308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 9372062992111659581512) (lf 843843) (lf 843843)) (node (lf 17114833145) (lf 138005085618292) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 972886380558991372) (lf 13221568645)) (node (lf 3154436111) (lf 1135012667535679552) (lf 3154436111) (lf 3154436111)) (node (lf 59929625468997) (lf 9150404811357684154414) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 1107970729612066824) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758734477) (lf 3178857) (lf 936849887629803542) (lf 13758734477)) (node (lf 11437512784544503480342) (lf 1135024762163740739) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12544308438262509879364) (lf 9371846808334429126708) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056519836713138) (lf 1130531059885998102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832446984211) (lf 86867056287774) (lf 1071971072872398928) (lf 47832446984211)) (node (lf 16980091061) (lf 7379562407478526738462) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 9298059838636526469184) (lf 8389402717) (lf 8389402717)) (node (lf 16712130805) (lf 1071964473856475204) (lf 16712130805) (lf 16712130805))) (node (node (lf 125905692565637) (lf 819754099167117364) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 7084369473998944649260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 9150593979034708475980) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 1099009161364930670) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 8781388847497343172622) (lf 2617434119)) (node (lf 1071961176664227982) (lf 112161125417036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121509793800333) (lf 9371846805035894243374) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 1044920335097200652) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 3408249) (lf 7674593222366639472676) (lf 11745222791)) (node (lf 12416639157) (lf 1144050653250650179) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 1144013269855010868) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641205941) (lf 101166211096614) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 153933104447496) (lf 783720904101576748) (lf 972891881875308612) (lf 153933104447496)) (node (lf 12953575583) (lf 918821191039942686) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 1008911876090396736) (lf 6510338079) (lf 6510338079)) (node (lf 16711884985) (lf 1130531063107223622) (lf 16711884985) (lf 16711884985))) (node (node (lf 127005875364007) (lf 1135006070465912884) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 9371810775139363586092) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 1117010363385823316) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 972859992011096072) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 7674737322161552801800) (lf 1106053)) (node (lf 3154468875) (lf 1144014369366499382) (lf 3154468875) (lf 3154468875)) (node (lf 119310502109321) (lf 1144008871808450604) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 698136016694919176) (lf 15638257863) (lf 15638257863))) (node (node (lf 1122437) (lf 3293523) (lf 7674593213570546450452) (lf 1122437)) (node (lf 64324987297813) (lf 136347495546947) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523156041) (lf 9371909855430677545006) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 1130531059349127182) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013707411) (lf 107213926793251) (lf 1071975469576732708) (lf 12013707411)) (node (lf 1548459) (lf 7527055295275178770462) (lf 1548459) (lf 1548459)) (node (lf 1117015867454570696) (lf 9371846809433940754486) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204444672243) (lf 107764488822852) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10671546511) (lf 1008913530458210348) (lf 1071975471858434118) (lf 10671546511)) (node (lf 680003) (lf 9371909846634584522782) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 1117002666804363336) (lf 1843423) (lf 1843423)) (node (lf 16980353213) (lf 1107999867945271376) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 9076861008551869251592) (lf 1409359877)) (node (lf 130303739125925) (lf 107215269298240) (lf 130303739125925) (lf 130303739125925)) (node (lf 99740291179273090748661770) (lf 810743596075876398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899593) (lf 1130517864806744072) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3318163) (lf 1044953870738718740) (lf 1155085)) (node (lf 9002857885867424759972) (lf 138549404860500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 7527136372163099492404) (lf 5839167571) (lf 5839167571)) (node (lf 860241) (lf 1130531059751780372) (lf 860241) (lf 860241))) (node (node (lf 12080816274) (lf 864780749256523806) (lf 118760410644548) (lf 12080816274)) (node (lf 532541) (lf 9150395795362336374814) (lf 532541) (lf 532541)) (node (lf 1827019) (lf 8265105215404137693238) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363734) (lf 891820488761327684) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10773132750418740527108) (lf 95668451000366) (lf 1071984269159415912) (lf 10773132750418740527108)) (node (lf 1026932878649893058) (lf 9150368781461153497132) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 106994141370981130044981282) (lf 1008918473160114252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114800321) (lf 1071984265065775208) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 8781587004781436207116) (lf 11074183301)) (node (lf 61026049777679) (lf 1144021520621748288) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 7527136368864564609070) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501035) (lf 698140415009931276) (lf 8389501035) (lf 8389501035))) (node (node (lf 25840603750411) (lf 3391851) (lf 7674728322658879438870) (lf 25840603750411)) (node (lf 100617327796375) (lf 1144031966183538774) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509764628) (lf 8265060178308352278580) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727597867109) (lf 101166076878884) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 118209782145171) (lf 1008893184392585246) (lf 134154915610740) (lf 118209782145171)) (node (lf 4362592311) (lf 7896071241543333707806) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 7896125303430559924288) (lf 761941) (lf 761941)) (node (lf 16712130745) (lf 1130537660042870852) (lf 16712130745) (lf 16712130745))) (node (node (lf 56628540203047) (lf 918841538447507508) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497927) (lf 7896026213243641315372) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 117653516222542) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 7674476113383164837896) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 972885281181564942) (lf 11208302727)) (node (lf 532527) (lf 1008918477656555596) (lf 532527) (lf 532527)) (node (lf 8707800064226900869260) (lf 9150503890549486485550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 1130534357749841932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 3187075) (lf 936849888569327652) (lf 783713206178758790)) (node (lf 16711622839) (lf 6420241643651337650206) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 9150593965840568942644) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135043461982863540) (lf 891803996086911014) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 18790645768) (lf 819749701120606252) (lf 9002947964452679057476) (lf 18790645768)) (node (lf 17114325175) (lf 9298077834343338311710) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 8265105220901695832128) (lf 8523604047) (lf 8523604047)) (node (lf 1040507) (lf 1071965571220619334) (lf 1040507) (lf 1040507))) (node (node (lf 15637733541) (lf 1144021519816441908) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874249) (lf 7896107278036934131756) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 1135030259721961556) (lf 15906676901) (lf 15906676901)) (node (lf 3457291) (lf 7305658325498614562824) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 9002902895471056437256) (lf 1597573)) (node (lf 15772000427) (lf 900825483422752832) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 1144008871808499756) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 698140414741495816) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3424597) (lf 1071957876316946452) (lf 1138699)) (node (lf 101716973740197) (lf 138551552344142) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465225) (lf 9298276001523035996206) (lf 5436465225) (lf 5436465225)) (node (lf 1144045712696983726) (lf 1098963530759962638) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 136350381572163) (lf 8781532975879558823974) (lf 7748434236364146507923)) (node (lf 1564843) (lf 8264925058224903012382) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 8265060179407863906358) (lf 761931) (lf 761931)) (node (lf 140204444672215) (lf 114361558589520) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1843393) (lf 810743601377476654) (lf 9076843028238220197958) (lf 1843393)) (node (lf 1728707) (lf 9298275992726942973982) (lf 1728707) (lf 1728707)) (node (lf 1843421) (lf 1008916274136907848) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902529086) (lf 138004280311912) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 828752500785184780) (lf 2483134469)) (node (lf 130304812884109) (lf 1008911876090232867) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053954476615417994) (lf 9371756733043346669614) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1117020816129425608) (lf 1044920334828765192) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5167489029) (lf 3473761) (lf 6125057705276382412822) (lf 5167489029)) (node (lf 9002857885867424645268) (lf 139648916504660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 8265006135112823734324) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 738675561106538518) (lf 7852679251) (lf 7852679251))) (node (node (lf 2080563219) (lf 900827138461597726) (lf 118760544862278) (lf 2080563219)) (node (lf 8389107765) (lf 7379517371482252951582) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 9298167919530025418806) (lf 2056403) (lf 2056403)) (node (lf 9372063017957162926262) (lf 1130517868833275972) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12148121765) (lf 1008901984982138926) (lf 1108016364713328750) (lf 12148121765)) (node (lf 1026932878448541828) (lf 7084360466799689891884) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876163) (lf 963882476215369804) (lf 1876163) (lf 1876163)) (node (lf 16980385985) (lf 1130538761970434152) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1098997065730392076) (lf 1105927)) (node (lf 131403384971407) (lf 109956800512067) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 8265006131814288850990) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 882790748511567884) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863536647) (lf 3457393) (lf 8707800033984021921814) (lf 43433863536647)) (node (lf 135801968320663) (lf 1135030262339436640) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 98961684283444) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727329169461) (lf 1130512369127571492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 1134993975837745182) (lf 1108013064030961768) (lf 118209782145159)) (node (lf 4228309039) (lf 9371810767442782191646) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 9371864829330008408128) (lf 15101305037) (lf 15101305037)) (node (lf 16712114409) (lf 936857584546742342) (lf 16712114409) (lf 16712114409))) (node (node (lf 10847144912192639614982) (lf 107214463991860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466154191170060422) (lf 7379562415175108132908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 139646433132622) (lf 7852630117) (lf 7852630117)) (node (lf 3416479) (lf 972855593964519432) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 972886380693209102) (lf 13355835527)) (node (lf 3691421747) (lf 1135019269370642508) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 963865983540903982) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135037413930401964) (lf 698140415144149006) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1171593) (lf 3416479) (lf 7674728330355460833316) (lf 1171593)) (node (lf 16711688377) (lf 7379472335485979164702) (lf 16711688377) (lf 16711688377)) (node (lf 8191327264458147414166) (lf 7379562420672666271798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 118758397141030) (lf 2023543) (lf 2023543))) (node (node (lf 156134677839884) (lf 900814488306286627) (lf 1071975471724216388) (lf 156134677839884)) (node (lf 9371810785588483047582) (lf 1008893184392675358) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114603743) (lf 9150593972437638709312) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 1107994368239648838) (lf 2089211) (lf 2089211))) (node (node (lf 12416491657) (lf 107214598160438) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125765) (lf 918828887218683948) (lf 119310502125765) (lf 119310502125765)) (node (lf 9003074085041038983332) (lf 9298276023513268551766) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162383) (lf 882806691161735176) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 8781587002582412951560) (lf 1597575)) (node (lf 8633859947400709554314) (lf 918841539252813888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262138234951729288) (lf 9298167914032467279916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 1130494775062216712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033287691) (lf 3424599) (lf 7674728321559367811092) (lf 5033287691)) (node (lf 134702859493557) (lf 117658683621460) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 7379517383576880857140) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 101165472841748) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 172037) (lf 783713201077731358) (lf 8781541983078813581350) (lf 172037)) (node (lf 1466523) (lf 6715425577628246376478) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 1008906378532208694) (lf 680011) (lf 680011)) (node (lf 136905775308983) (lf 127555698122856) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 319523) (lf 878307492130979886) (lf 1071975472529522768) (lf 319523)) (node (lf 46734412128261) (lf 6715398563727063498796) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843409) (lf 8265105225299742343240) (lf 1843409) (lf 1843409)) (node (lf 17114783983) (lf 130856380489838) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 8560027917512914272268) (lf 4630814725)) (node (lf 1062952877763674252) (lf 1116998271643877440) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710733) (lf 819750794927980590) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288176133265261412394) (lf 1071941932593037320) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13758472331) (lf 3162467) (lf 8560027923010472411158) (lf 13758472331)) (node (lf 65424633159703) (lf 1008923977362178134) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 7527172400960118521908) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 1130511268676403222) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838725143) (lf 89620801503262) (lf 1107994372333289542) (lf 5838725143)) (node (lf 12953559221) (lf 8264961087021922041886) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 900825483825446976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 206716307161204) (lf 1044942876092203076) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 15369412773) (lf 1135002774548742190) (lf 9076897092324469669996) (lf 15369412773)) (node (lf 56630687948871) (lf 7896017206044386557996) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892547) (lf 1144026463994544204) (lf 1892547) (lf 1892547)) (node (lf 139654889996480) (lf 1130537662727225452) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 828752500919402510) (lf 4764803079)) (node (lf 855780147877691534) (lf 1117002666804314179) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 7527172397661583638574) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429645) (lf 936833944040112140) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9961593105864873598982) (lf 3277173) (lf 1071975468637208598) (lf 9961593105864873598982)) (node (lf 9076626847213796245654) (lf 1144037463741677664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 1135006070466002996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028083) (lf 1062939682415673380) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 963870385950048390) (lf 1144003926154002462) (lf 8560181070686570725444) (lf 963870385950048390)) (node (lf 8523341871) (lf 9150485867354883948574) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1116998268757852224) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 118760544362566) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282290311) (lf 1008905279020490804) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 7896071249239915102252) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 1117015860944044110) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 972858892499451912) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 1044953870336065550) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 5637783619) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556239) (lf 1144009971320078382) (lf 61028197556239) (lf 61028197556239)) (node (lf 8523735147) (lf 138001058480142) (lf 8523735147) (lf 8523735147))) (node (node (lf 1712269) (lf 3539325) (lf 972891879727824932) (lf 1712269)) (node (lf 499755) (lf 7895981169550786134046) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 7896071254737473241142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511223) (lf 1130531060959739942) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1279072875734794252) (lf 918841537910636588) (lf 972891882009526342) (lf 1279072875734794252)) (node (lf 12953559225) (lf 963857187447930910) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 9372062987713613070400) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 1044949473161969744) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101166211170440) (lf 1008906383028650038) (lf 101166211170440) (lf 101166211170440)) (node (lf 128107132035271) (lf 9150503889449974857772) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 9372063005305799114848) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 1062950676256882696) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90119) (lf 3440925) (lf 8707745983091911983112) (lf 90119)) (node (lf 127555698196616) (lf 1135007169977540662) (lf 127555698196616) (lf 127555698196616)) (node (lf 128107132035269) (lf 1008900880974069804) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 129752774959212) (lf 6912794663) (lf 6912794663))) (node (node (lf 1122439) (lf 3457359) (lf 7305649324896429572116) (lf 1122439)) (node (lf 1482805) (lf 117660831105102) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 1144009971320127534) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 1130517865209397262) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422724115) (lf 3473791) (lf 9076734923155465437220) (lf 3422724115)) (node (lf 11585104751533025017898) (lf 6641611579735509680158) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123159866687688) (lf 900819986267308086) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162455) (lf 1130537658029604902) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1288081174635470870) (lf 963864889196724268) (lf 9076734941847163109446) (lf 1288081174635470870)) (node (lf 565315) (lf 8265105202209998159902) (lf 565315) (lf 565315)) (node (lf 193520556818512) (lf 9371864833728054919240) (lf 193520556818512) (lf 193520556818512)) (node (lf 16980549853) (lf 1130534362313244752) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 1071975467697684488) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 105558753935395) (lf 7315234853) (lf 7315234853)) (node (lf 7181279307) (lf 7379508373079091216430) (lf 7181279307) (lf 7181279307)) (node (lf 13282196222757368004680) (lf 891797947497889800) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476787339) (lf 3440987) (lf 8707800032884510294036) (lf 11476787339)) (node (lf 134702859460773) (lf 123158389325908) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206729) (lf 8264961099116549947444) (lf 15101206729) (lf 15101206729)) (node (lf 909393) (lf 936833944576983060) (lf 909393) (lf 909393))) (node (node (lf 5704687637) (lf 819744752982736926) (lf 9076861025044543668262) (lf 5704687637)) (node (lf 1548349) (lf 810734799982854174) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 1008906378532257846) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 138005085356148) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400995) (lf 918829992434565166) (lf 8781713142954398154832) (lf 1400995)) (node (lf 125907840344261) (lf 783720898799976492) (lf 125907840344261) (lf 125907840344261)) (node (lf 876611) (lf 9372081006510169096264) (lf 876611) (lf 876611)) (node (lf 17114833121) (lf 135254426738806) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 8560181039900245147660) (lf 10000375941)) (node (lf 7449468967) (lf 1135014321366990912) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 9297978763947629002798) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1130538755527983112) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 3211625) (lf 118759605059606) (lf 112711552835717)) (node (lf 101717107859607) (lf 1135024766928781398) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200348022960848916) (lf 918833285265195060) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007157) (lf 1062934734277804054) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 107212987596830) (lf 127557845844072) (lf 47832447049751)) (node (lf 16980091053) (lf 7527136360068471586846) (lf 16980091053) (lf 16980091053)) (node (lf 794717) (lf 9371846814931498893376) (lf 794717) (lf 794717)) (node (lf 136905775554793) (lf 1130534361507938372) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412526040113556504708) (lf 864790088797028387) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 7527091331768779194412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 9298167931624653324364) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 1130537662861443182) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 7674593210272011567118) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 112163272900684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 918829986730311726) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 1130531059214909452) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745353871) (lf 3424633) (lf 8560036937906308562980) (lf 11745353871)) (node (lf 136901614297269) (lf 1144052854756982908) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804250415255) (lf 9150548929844295155764) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 138001058676774) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 153933104447496) (lf 878297596391964716) (lf 8560226106682844512324) (lf 153933104447496)) (node (lf 17114341567) (lf 7896125284738862252062) (lf 17114341567) (lf 17114341567)) (node (lf 6376054863) (lf 1116998268757901376) (lf 6376054863) (lf 6376054863)) (node (lf 136904835801273) (lf 1062958374113345606) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8486322024707295297670) (lf 1144013269854748707) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 7527172396562072010796) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 1135024762163740756) (lf 15638241445) (lf 15638241445)) (node (lf 3260681) (lf 9076473698983914684424) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 972886380290555912) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1144021519950659638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 963864884029325356) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1130481580922486792) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004101) (lf 3342675) (lf 936849887495585812) (lf 13490004101)) (node (lf 11363464594523139899412) (lf 136352529055822) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 53331750412365) (lf 9150593962542034059310) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485231) (lf 1062934733740933134) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 13086867491) (lf 9076861023945032040484) (lf 14161191059)) (node (lf 1548443) (lf 783713201815928862) (lf 1548443) (lf 1548443)) (node (lf 136354476007624) (lf 918834384776822838) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775538391) (lf 138001864130628) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8191210140077751713934) (lf 1116987276527599660) (lf 1098997069622706246) (lf 8191210140077751713934)) (node (lf 1614019) (lf 9150593953745941037086) (lf 1614019) (lf 1614019)) (node (lf 15101305049) (lf 1135017065582280776) (lf 15101305049) (lf 15101305049)) (node (lf 9335178535360133824700) (lf 1130538760359821392) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 7231790286609372577804) (lf 2483101701)) (node (lf 103915460010125) (lf 963875884313002048) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 7896017207143898185774) (lf 15772262603) (lf 15772262603)) (node (lf 16712016101) (lf 118757658787848) (lf 16712016101) (lf 16712016101))) (node (node (lf 3020005387) (lf 3375457) (lf 1071975468502990868) (lf 3020005387)) (node (lf 9002857885867424759956) (lf 138546787287107) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933395) (lf 864790089736650804) (lf 5704933395) (lf 5704933395)) (node (lf 1657385143260479568) (lf 1062934734143586324) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 98966046916740) (lf 864777994370547742) (lf 1062957276547874884) (lf 98966046916740)) (node (lf 8389140541) (lf 9297969747952281223198) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 9298122883533751631926) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363702) (lf 891820486613844036) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10773348923200854310916) (lf 107214061289518) (lf 1071986468182671468) (lf 10773348923200854310916)) (node (lf 918844288368394372) (lf 9297942734051098345516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892581) (lf 1117004865827618892) (lf 1892581) (lf 1892581)) (node (lf 17114603713) (lf 1130534363923857512) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 9076734909961325903884) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 918844280247222307) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947084) (lf 864786791201767470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 738675560435449868) (lf 7315742797) (lf 7315742797))) (node (node (lf 43432789794827) (lf 3285391) (lf 9076680872263355498518) (lf 43432789794827)) (node (lf 135801968418983) (lf 1117015863829921888) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 9150503893848021368884) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 138001058660388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100615985488007) (lf 1008913529518686238) (lf 135254427238518) (lf 100615985488007)) (node (lf 4362592303) (lf 8265006123018195828766) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 8265060184905422045248) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456473) (lf 1107993270875504708) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10846928735012479320070) (lf 98961281417251) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575462789314) (lf 8264961094718503436332) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852597349) (lf 123151745450062) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 7231763262812585050120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 8560172033800502018062) (lf 13355786375)) (node (lf 532525) (lf 1008918479804039244) (lf 532525) (lf 532525)) (node (lf 8707854109071898132620) (lf 9298077843139431333934) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598604) (lf 1130537656284774412) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9597722761) (lf 3219847) (lf 118759605174308) (lf 9597722761)) (node (lf 12953526453) (lf 6641602572536254922782) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 9298167918430513791028) (lf 122609976533143) (lf 122609976533143)) (node (lf 1117027414004498612) (lf 1130512369261789222) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1302683) (lf 878301994438541356) (lf 9076734940747651481668) (lf 1302683)) (node (lf 12819226783) (lf 9371864810638310735902) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 9150548936441364922432) (lf 6375989279) (lf 6375989279)) (node (lf 1007731) (lf 1098987171132375110) (lf 1007731) (lf 1007731))) (node (node (lf 12416508041) (lf 864791194952532022) (lf 12416508041) (lf 12416508041)) (node (lf 12101532530700077023300) (lf 8265042159511796252716) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16443547845) (lf 1144037459110920276) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 7674593206973476683784) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 972891877848776712) (lf 1138823)) (node (lf 11745452171) (lf 900827140743299136) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 9298122878036193493036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781959) (lf 1130485978969063432) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 3539285) (lf 1098979474081218580) (lf 1006739467)) (node (lf 99517816152213) (lf 139646433083459) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223439) (lf 9372062977818008420398) (lf 6510223439) (lf 6510223439)) (node (lf 131407344877742) (lf 1107970730014720014) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 139651063988259) (lf 7674737338654227218470) (lf 1220629)) (node (lf 1564827) (lf 9150368773764572102686) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 9298077847537477845046) (lf 778323) (lf 778323)) (node (lf 140204444672183) (lf 138002669437008) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15033958558) (lf 878300895061114926) (lf 9076861042636729712710) (lf 15033958558)) (node (lf 1613893) (lf 9372062969021915398174) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 1117002666804412488) (lf 15101272273) (lf 15101272273)) (node (lf 14093884496544902398014) (lf 129756868862060) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 7305649320498383061004) (lf 4630618117)) (node (lf 846771849111306380) (lf 1008911880586788928) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 7084369475098456277038) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1130531058946473992) (lf 1925227) (lf 1925227))) (node (node (lf 5167751181) (lf 3490145) (lf 828752501456273430) (lf 5167751181)) (node (lf 1499191) (lf 139646433132611) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 9150449850652492824628) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 747682760361295894) (lf 7986896979) (lf 7986896979))) (node (node (lf 3691175955) (lf 918821190502735902) (lf 1044943977549987910) (lf 3691175955)) (node (lf 499757) (lf 7527091324072197799966) (lf 499757) (lf 499757)) (node (lf 1728667) (lf 9371954895824997842998) (lf 1728667) (lf 1728667)) (node (lf 2039929) (lf 118760410406980) (lf 2039929) (lf 2039929))) (node (node (lf 11611185285) (lf 1008913530592428078) (lf 8781713156148537688168) (lf 11611185285)) (node (lf 1630279) (lf 7527082324569524437036) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1008918473160163404) (lf 1876131) (lf 1876131)) (node (lf 139654890193120) (lf 1071986464089030764) (lf 139654890193120) (lf 139654890193120)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 9076861010750892507148) (lf 1006706695)) (node (lf 105015105872015) (lf 109964249694280) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 9150449847353957941294) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 1130511268005314572) (lf 8389501005) (lf 8389501005))) (node (node (lf 43433863667727) (lf 3482023) (lf 9002947939163911618582) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 1135030259721961539) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 963869282075787316) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434676557187077582389300) (lf 936838892849070116) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 819742003734659206) (lf 1134996726899245086) (lf 1108015263054217324) (lf 819742003734659206)) (node (lf 4228309023) (lf 900806792127774750) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 105558754050112) (lf 16980386013) (lf 16980386013)) (node (lf 16712114393) (lf 936857582399258694) (lf 16712114393) (lf 16712114393))) (node (node (lf 12282355879) (lf 963869287243235380) (lf 12282355879) (lf 12282355879)) (node (lf 1035945575395639430) (lf 7527136367765052981292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 1008923970718318670) (lf 7315693637) (lf 7315693637)) (node (lf 3449251) (lf 7231790284410349322248) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 8560181040999756775438) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 1144026466477916236) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523106831) (lf 1008901980485697582) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298226494919463764140) (lf 738675560569667598) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14026924169) (lf 3441021) (lf 7674737337554715590692) (lf 14026924169)) (node (lf 1116998273120780468) (lf 7527046288075924013086) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076798002144061571222) (lf 7527136373262611120182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511283) (lf 118758396878886) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 156136825323532) (lf 900827139401121836) (lf 1098997069488488516) (lf 156136825323532)) (node (lf 1581121) (lf 1116979577060179998) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 9298167925027583557696) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 118761215713360) (lf 2056435) (lf 2056435))) (node (node (lf 15637880997) (lf 100066497560630) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147973) (lf 918828887621337132) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 9372062999808240975958) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 891813890416492552) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 9002947931467330224136) (lf 1204363)) (node (lf 1417261) (lf 105558351282211) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 9371954890327439704108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 101165472743432) (lf 1908841) (lf 1908841))) (node (node (lf 9814001136676590682123) (lf 3490135) (lf 972885281584218132) (lf 9814001136676590682123)) (node (lf 101716973625493) (lf 117653516222531) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 7527091336166825705524) (lf 6510223433) (lf 6510223433)) (node (lf 7449976913) (lf 138001058529300) (lf 7449976913) (lf 7449976913))) (node (node (lf 434197) (lf 878297595452440606) (lf 972891879862042662) (lf 434197)) (node (lf 2056371) (lf 7084360459103108497438) (lf 2056371) (lf 2056371)) (node (lf 12765696389844770111562) (lf 1116992771199713334) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421719) (lf 138004280049768) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 352291) (lf 900815587817930787) (lf 1098997070293794896) (lf 352291)) (node (lf 97926090784102505085681668) (lf 7084333445201925619756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 9150593976835685220424) (lf 843877) (lf 843877)) (node (lf 17114718431) (lf 130856380227694) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 7674728317161321299980) (lf 9463472261)) (node (lf 1062952877763625100) (lf 1116998268757762112) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 819750795330633774) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1130534357481406472) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 3195235) (lf 8781388851895389683734) (lf 112711552835723)) (node (lf 11437260579116744491030) (lf 1117010366271782998) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 64327135158293) (lf 900818886755680308) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 891797948437413910) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175943) (lf 86866653634590) (lf 118761215950928) (lf 3691175943)) (node (lf 12953559213) (lf 9150404802561591132190) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 900825484228100160) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583272) (lf 1044942873944719428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15369281669) (lf 1135014320159031342) (lf 15369281669) (lf 15369281669)) (node (lf 47834057990151) (lf 8264952087519248678956) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 9150548943038434689100) (lf 1892515) (lf 1892515)) (node (lf 139654621561024) (lf 1108015261108060268) (lf 139654621561024) (lf 139654621561024)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 7305649321597894688782) (lf 1543626759)) (node (lf 1071961176664260774) (lf 1135017065582231619) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960662733) (lf 900815588220796974) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792233005) (lf 1130517865075179532) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480971) (lf 3309941) (lf 9076861016248450646038) (lf 10671480971)) (node (lf 9076653869361651826838) (lf 1135043456478969976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248573974) (lf 1144013269854961716) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641320629) (lf 1071946881670430756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963870386419851398) (lf 1144001175226966046) (lf 8707755023276515573828) (lf 963870386419851398)) (node (lf 8523341855) (lf 9298059819944828796958) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 1135012667535769664) (lf 6510338135) (lf 6510338135)) (node (lf 136905641107641) (lf 138003206422598) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15503646887) (lf 1008913530995081268) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 8265006130714777223212) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 1135030259721961550) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 6124994647185017716744) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3457357) (lf 1062968268845580302) (lf 1122313)) (node (lf 12282388627) (lf 13086916686) (lf 12282388627) (lf 12282388627)) (node (lf 52232104501263) (lf 963865983540953134) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449960527) (lf 882790748645785614) (lf 7449960527) (lf 7449960527))) (node (node (lf 1712265) (lf 3359103) (lf 8560226089090658467876) (lf 1712265)) (node (lf 1007677) (lf 8264916051025648255006) (lf 1007677) (lf 1007677)) (node (lf 123709622509769) (lf 8265006136212335362102) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440279095) (lf 1062940781927301158) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1302559) (lf 94568939372588) (lf 8560226107782356140102) (lf 1302559)) (node (lf 12953559225) (lf 1008893184392724510) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348688) (lf 9372081002112122585152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675216444) (lf 1130531063778312272) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127555698213028) (lf 1008906378532118582) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906183) (lf 9298077842039919706156) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 9372081019704308629600) (lf 7449927751) (lf 7449927751)) (node (lf 3424537) (lf 7305793433487435923464) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548875) (lf 3473693) (lf 8781532959386884407304) (lf 548875)) (node (lf 1400875) (lf 1135014320695902262) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1116987273641574444) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 130852286586990) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004103) (lf 3539279) (lf 7674584206371291693076) (lf 13490004103)) (node (lf 29140480991253) (lf 123151745400899) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929432590) (lf 9150548926545760272430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 61030076637231) (lf 118757658837006) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5570207763) (lf 3506559) (lf 1044953871812460580) (lf 5570207763)) (node (lf 1564861) (lf 6715398556030482104350) (lf 1564861) (lf 1564861)) (node (lf 136354476007638) (lf 900819986669961270) (lf 136354476007638) (lf 136354476007638)) (node (lf 69826975031351) (lf 1107976778201088038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1288081174635470862) (lf 1008900880973791267) (lf 1044953874094161990) (lf 1288081174635470862)) (node (lf 581699) (lf 9150548917749667250206) (lf 581699) (lf 581699)) (node (lf 193520556802128) (lf 963880277192065096) (lf 193520556802128) (lf 193520556802128)) (node (lf 16980549821) (lf 1098992668690514000) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1098997065461956616) (lf 1089541)) (node (lf 7315234829) (lf 105564055699520) (lf 7315234829) (lf 7315234829)) (node (lf 5167996939) (lf 7527082325669036064814) (lf 5167996939) (lf 5167996939)) (node (lf 16712016103) (lf 1130512367248523272) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624270987) (lf 3473755) (lf 9002947938064399990804) (lf 13624270987)) (node (lf 134702322458773) (lf 136350381572180) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 9297978767246163886132) (lf 123159329734856) (lf 123159329734856)) (node (lf 893033) (lf 118757658886164) (lf 893033) (lf 893033))) (node (node (lf 98966046916740) (lf 819741998096760862) (lf 891820490707484740) (lf 98966046916740)) (node (lf 4362575925) (lf 7896017198347805163550) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 1135007169977679926) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 135252279517302) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 918841538044854318) (lf 9076861048134287851600) (lf 1466531)) (node (lf 112713432342661) (lf 7895990184446622285868) (lf 112713432342661) (lf 112713432342661)) (node (lf 942147) (lf 112155823816780) (lf 942147) (lf 942147)) (node (lf 17114833089) (lf 1062977065811017832) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 972891878117212172) (lf 11074117765)) (node (lf 7449468943) (lf 1144019869408149568) (lf 7449468943) (lf 7449468943)) (node (lf 100344827939109294114947140) (lf 9371765740242601426990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 698136016963354636) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3309929) (lf 1062950677196406806) (lf 918828891447050372)) (node (lf 135802102669479) (lf 1144031964036055126) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879316) (lf 918833285667848244) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867123) (lf 1071941933532561430) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 100615985488019) (lf 963857187447791646) (lf 129756869099628) (lf 100615985488019)) (node (lf 1135012671898681516) (lf 864777995108745246) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6241820749) (lf 918839882334961728) (lf 6241820749) (lf 6241820749)) (node (lf 16712130793) (lf 1098986071620747332) (lf 16712130793) (lf 16712130793))) (node (node (lf 1368103) (lf 864790095440904244) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 819749695416352812) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 9371954907919625748556) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 1108016360619688046) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 972868788506902542) (lf 4765048839)) (node (lf 4362461229) (lf 112161125466188) (lf 4362461229) (lf 4362461229)) (node (lf 8707854109071898132676) (lf 918829987132964910) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 1062934733606715404) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911371) (lf 3449251) (lf 882806693040783396) (lf 96217938911371)) (node (lf 12953526455) (lf 1144052852273938499) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 9298122882434240004148) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 882796796832153638) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 18790662164) (lf 810742501865848876) (lf 8707800059272789360708) (lf 18790662164)) (node (lf 12819292335) (lf 8265060166213724373022) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 1135012667535818816) (lf 8523604055) (lf 8523604055)) (node (lf 9187586568371679461560) (lf 1130533262130511942) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416508069) (lf 1144013272338382900) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 900814488709169196) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1144031961552699476) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 7674584199774221926408) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 8560181037701221892104) (lf 1204357)) (node (lf 11745468587) (lf 900825483422728227) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 1008900880974118956) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 698139315229851656) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004101) (lf 3375445) (lf 118759605043220) (lf 13490004101)) (node (lf 11363716799950764785700) (lf 138549404860494) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5436465229) (lf 9298167915131978907694) (lf 5436465229) (lf 5436465229)) (node (lf 140203773452463) (lf 1071941932995690510) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 13086916643) (lf 7674728331454972461094) (lf 12013723795)) (node (lf 2056381) (lf 783713202218582046) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 918834385179476022) (lf 778333) (lf 778333)) (node (lf 136905775538359) (lf 108864000450630) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1581215) (lf 1135014320024813612) (lf 8707908146763358076998) (lf 1581215)) (node (lf 1630403) (lf 9298167906335885885470) (lf 1630403) (lf 1630403)) (node (lf 15101305049) (lf 1144024264971239496) (lf 15101305049) (lf 15101305049)) (node (lf 2089087) (lf 127557845606504) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 972858892767887372) (lf 4630585349)) (node (lf 130304812884133) (lf 963875879145463872) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 8264952088618760306734) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 118756383612936) (lf 15638241481) (lf 15638241481))) (node (node (lf 5167489035) (lf 3408225) (lf 1098997066267262996) (lf 5167489035)) (node (lf 9002839869819446395028) (lf 138551552344148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7718232147) (lf 864790090139303988) (lf 7718232147) (lf 7718232147)) (node (lf 1990771) (lf 1071941933398343700) (lf 1990771) (lf 1990771))) (node (node (lf 12080816260) (lf 878307491057238046) (lf 1071964475802632260) (lf 12080816260)) (node (lf 4094074925) (lf 9371756724247253647390) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 9371909859828724056118) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968232630) (lf 1130512371275055172) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10773348927598900822020) (lf 107214061338670) (lf 1108015265201700972) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 9371729710346070769708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 1135019264605536332) (lf 1925349) (lf 1925349)) (node (lf 16980582625) (lf 1099005862830047336) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 1044953870201847820) (lf 13221798021)) (node (lf 96218744414351) (lf 918844288233209928) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 864786791604420654) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 747682759690207244) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43433863536651) (lf 3375473) (lf 972886381230080022) (lf 43433863536651)) (node (lf 105015642742935) (lf 1117015860944044099) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003847) (lf 9298077846437966217268) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867061) (lf 882795697320525860) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118208171532423) (lf 1116982328389730334) (lf 1071984267011932264) (lf 118208171532423)) (node (lf 4362592287) (lf 9150449838557864919070) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 9150503900445091135552) (lf 761933) (lf 761933)) (node (lf 136905775456441) (lf 1107993268728021060) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10847144912193109418018) (lf 98966985932852) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 963880284776317062) (lf 9297978762848117375020) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258181) (lf 136347495596110) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 7305550239107557474312) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 8707745986390446866446) (lf 10134610055)) (node (lf 167130062766124) (lf 1117004870861127756) (lf 167130062766124) (lf 167130062766124)) (node (lf 8707854107422429315212) (lf 9371864819434403758126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598572) (lf 1107970729880502284) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171597) (lf 3375485) (lf 1044936279626416164) (lf 1171597)) (node (lf 136902151184565) (lf 6715389548831227346974) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804116066455) (lf 9371954894725486215220) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 936839992360697894) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269907) (lf 864785697394393132) (lf 1044953873959944260) (lf 1269907)) (node (lf 17114325167) (lf 86867056377886) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 9298122889031309770816) (lf 8523603999) (lf 8523603999)) (node (lf 1007723) (lf 1098987168984891462) (lf 1007723) (lf 1007723))) (node (node (lf 15637880999) (lf 878307492667850806) (lf 15637880999) (lf 15637880999)) (node (lf 12101532530700077006856) (lf 9298059827641410191404) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443547813) (lf 1144052852273938516) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 972868788104249352) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 8560226073697495678984) (lf 1204359)) (node (lf 15772016811) (lf 918839882200645667) (lf 15772016811) (lf 15772016811)) (node (lf 7969930299079227113608) (lf 9371909854331165917228) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 738675560167014408) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3359063) (lf 1107986673335975956) (lf 2885787659)) (node (lf 134702322573477) (lf 139651063988302) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 9372080992216517935150) (lf 53331750395977) (lf 53331750395977)) (node (lf 139654017663150) (lf 747682760227078164) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 172051) (lf 774708756708950046) (lf 972886382303821862) (lf 172051)) (node (lf 2056383) (lf 9297942726354516951070) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 9371864823832450269238) (lf 778315) (lf 778315)) (node (lf 136905775440087) (lf 14497022107) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1335331) (lf 819750800632234030) (lf 1044953874765250640) (lf 1335331)) (node (lf 46734412161093) (lf 9372080983420424912926) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272273) (lf 1135017065582329928) (lf 15101272273) (lf 15101272273)) (node (lf 14093884496544365527102) (lf 129756868599916) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 7674584201973245181964) (lf 2483200005)) (node (lf 1062952877763674276) (lf 1008911876090257472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710789) (lf 7379517380278345973806) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1062934733338279944) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 7305649325995941199894) (lf 9887797121270128132100)) (node (lf 30239992635415) (lf 139651063988308) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309182611) (lf 9298023803242437673012) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 1130494776001740822) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563207) (lf 918823944785068062) (lf 1062958376059502662) (lf 2080563207)) (node (lf 8389107757) (lf 819741999237611550) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 9372080996614564446262) (lf 2056395) (lf 2056395)) (node (lf 66528440393833) (lf 118760410144836) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15369347237) (lf 1116988376039227438) (lf 9076861061328427384936) (lf 15369347237)) (node (lf 47834058006599) (lf 810742496161595436) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 1117004865827668044) (lf 1925351) (lf 1925351)) (node (lf 139654890193088) (lf 1130534364192292972) (lf 139654890193088) (lf 139654890193088)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 972859992413749262) (lf 1543577607)) (node (lf 131404458746023) (lf 1008916274136809507) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 9298023799943902789678) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389500973) (lf 891797947766325260) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961448981879698046982) (lf 3178869) (lf 1044953870872936470) (lf 9961448981879698046982)) (node (lf 9076653869361651925158) (lf 1135030264486920288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 1008905279020580916) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 112434528969722038816768052) (lf 118758262923300) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 963857191810515078) (lf 1134993975838007326) (lf 7674737355146901635140) (lf 963857191810515078)) (node (lf 8523341879) (lf 900806792530427934) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 963875879145553984) (lf 16980353229) (lf 16980353229)) (node (lf 16712114361) (lf 1130517868967493702) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745419399) (lf 1008905279020367907) (lf 11745419399) (lf 11745419399)) (node (lf 1646665) (lf 864785691690139692) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1135024762163740750) (lf 7315693605) (lf 7315693605)) (node (lf 3482023) (lf 7305577260705321746440) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 972891878251429902) (lf 13355901063)) (node (lf 12282405043) (lf 1144026468625399884) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806735) (lf 1116988373153202222) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413527748780) (lf 747682759824424974) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1712271) (lf 3473789) (lf 972886382169604132) (lf 1712271)) (node (lf 516157) (lf 774706002561171486) (lf 516157) (lf 516157)) (node (lf 9076770979996205891734) (lf 864791189248278582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827109511271) (lf 138003206160422) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 156136825651220) (lf 918828887084204067) (lf 9076861041537218084932) (lf 156136825651220)) (node (lf 175926223028284) (lf 1134993975838097438) (lf 175926223028284) (lf 175926223028284)) (node (lf 14967038111) (lf 9371954901322555981888) (lf 14967038111) (lf 14967038111)) (node (lf 2056427) (lf 118761215451216) (lf 2056427) (lf 2056427))) (node (node (lf 15637717129) (lf 100061195821110) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 7896125292435443646508) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 9372081014206750490710) (lf 7986815079) (lf 7986815079)) (node (lf 3244303) (lf 936849886690279432) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 9076734907762302648328) (lf 1597579)) (node (lf 3020251173) (lf 105564055650368) (lf 3020251173) (lf 3020251173)) (node (lf 8560262142083443753096) (lf 9298276000423524368428) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121032807) (lf 138001058430984) (lf 8121032807) (lf 8121032807))) (node (node (lf 9597722763) (lf 3539287) (lf 8560172037099036901396) (lf 9597722763)) (node (lf 134702591025317) (lf 117660831105108) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 819754093462863924) (lf 123709085556937) (lf 123709085556937)) (node (lf 909421) (lf 882790749048438804) (lf 909421) (lf 909421))) (node (node (lf 696341) (lf 810737553727979550) (lf 8781587019075087368230) (lf 696341)) (node (lf 1400987) (lf 7379508364282998194206) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 1135007169977630774) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 129754721378412) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 417827) (lf 900815593925050414) (lf 1108004269548552272) (lf 417827)) (node (lf 97926681079912863791333380) (lf 7379481350381815316524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827459) (lf 9298167929425630068808) (lf 827459) (lf 827459)) (node (lf 17114718399) (lf 138004682965102) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 972885281047347212) (lf 10000343173)) (node (lf 1433647) (lf 1116999922857476160) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 7896026214343152943150) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1098963530357309448) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988677) (lf 3260771) (lf 9076536757075279380502) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 1117010368419266646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327672045637) (lf 8265042163909842763828) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 936833944711200790) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 107212987547678) (lf 1044949475108126800) (lf 5838921751)) (node (lf 16980123837) (lf 9297978755151535980574) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 8265042170506912530496) (lf 6510321749) (lf 6510321749)) (node (lf 206716307161192) (lf 1130531062973005892) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 99517413499013) (lf 1144009973803499566) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630151012359) (lf 9297969755648862617644) (lf 56630151012359) (lf 56630151012359)) (node (lf 1990891) (lf 9298122895628379537484) (lf 1990891) (lf 1990891)) (node (lf 138555109933248) (lf 1108015258960576620) (lf 138555109933248) (lf 138555109933248)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 7674584203072756809742) (lf 2617368583)) (node (lf 1071952929991475342) (lf 1135017070347386952) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323533) (lf 8265042160611307880494) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 118757658820620) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222795) (lf 3211639) (lf 828753601907441700) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 1135043453861691459) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653084887) (lf 1008905279020630068) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664576181) (lf 1098968479434702884) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551422750854) (lf 1144021518340046878) (lf 8781541999571487998020) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 9371846796239801221150) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 1144019866924728384) (lf 6510338127) (lf 6510338127)) (node (lf 16712016089) (lf 1044943975603830854) (lf 16712016089) (lf 16712016089))) (node (node (lf 15503515783) (lf 1116991674574110772) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874311) (lf 9150449846254446313516) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 1144037459110920270) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 828744803935240200) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4899020807) (lf 3490125) (lf 1071975468100337678) (lf 4899020807)) (node (lf 16308953267) (lf 117653516173347) (lf 16308953267) (lf 16308953267)) (node (lf 61028197523471) (lf 1008901980485746734) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523735119) (lf 1130511268139532302) (lf 8523735119) (lf 8523735119))) (node (node (lf 114358739894408) (lf 3383707) (lf 8707800041680603316260) (lf 114358739894408)) (node (lf 516147) (lf 9150359766565317345310) (lf 516147) (lf 516147)) (node (lf 136903762043081) (lf 9150449851752004452406) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440148023) (lf 1130533259983028262) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 34636696838159) (lf 107213927071788) (lf 8707800060372300988486) (lf 34636696838159)) (node (lf 1581245) (lf 1116979577060229150) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 918844280381472840) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050138345532) (lf 1062963871671484496) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127554490237064) (lf 1008913531129298998) (lf 127554490237064) (lf 127554490237064)) (node (lf 119310502125705) (lf 9371864818334892130348) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927719) (lf 85221278965768) (lf 7449927719) (lf 7449927719)) (node (lf 3473689) (lf 7674728314962298044424) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p39880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9a99bd32d21f54cd61c78083004e00bc87983f50bc60ec2999c803101d4cc610b8322a5830fd41e8485fa582217a997c19b0c060aec0e9532d8c160e3c1fe83d0a63b013498e532b833618140e953298f364402993c1ef21d54c9688093238c0e1a52990c083263f009c01790f3071a178c98ec40907614c6e12181d0a6330e1c0cd860503a60f1415a84cd0e614c5e11f80eaa62b011494e53138016005c09453118b32141a987c73509ca4c362cc850a85430a84096530b915620a2984c52b08cd4c1e12281d0a60b19bc294c5bf0dcd13e60c5815889ef13dc29484f8a60701e492953018d6e17b42e452ff8bda102a8edc38d23b54bf615d92eaa5f70f5c1f986250b9e43ca81bc02d005240da97cc60109aa0f1297bc8ab0fcd0b7630a806d07a50b6e16d831105b94bd6373827b0ced4bae0cd92eaa5e7066c12181d101ae238641387f791c21fda978c4e307a54bbe007800b02a94bb60058156a5d717ec03181d2879b0e3c1e642b380e60f42157c2b306120aba46fd1cb03091c2627083cc8de316ac38488bd11da237a375c4050bc618ca0aec15d196e0cdc5d9415d865a0c9c1948bbe82b3057400b81588cef1bc42d886ea8ce719dc2d78672a5d317e431252e78be207120f2c36906da0792972c36705a94b8e0848156a5c312dc29d42298bd2487a0d6c199006608a40d652df821204b296ec109013e0092399c7730ee21ee2397c72f0b721cca96dc61703c94b661b09248a5af0e342a983b292070afc481884391ce210a96ac60f0f361cb2969c1a50422009295fc05b257d4b4600c85c8a59f18141e1c38707854b361c380670789236e46688daa59709dc19152c9809a04a2963c1a30c261722962c6990fbd4aee1f092baa587020c40dc81b258323b43f0483791c220da95dd2b32576020a95fc38707864af60418867257723ac3ef52b987d60f7c71352b7841e096a449c8e71125102e1c6840b00860ec295ac5c90eea1af429d52b3870e066c411886703a61bfc1e248f1881218ca0d8c199245606c23e9c8f10fa64ac64578580a55f0d341bb48e586560dda3eac7d511c94ab61c2839ea05b00cc01d902ca55723ac43352a98a4e14e423452a7833206b2952c25b0d291ae63ba86b8a5470e142e783e5073d4a863f8881ca53f1a5410783228d731ae429d529d821204a294dc3550272061294cc35901aa061a94bc76b0df21e4294ac3370cba1dfa227c8b5116e215a225c44b0a26113a949c53f0af94a4626d889b102104ae095800f025d1f1e02683ac8f8b00243e387c487ab01dc1ea528f8b061e5c946d1c911591ff647387fc87ab0e3c277861507a94a2e1b787a0a513178c1d552878ba206b2917c38f245d4a163c38322a50709fc1915281871e0fec30583d2a4ff09dc16b527d89c60f5293dc8eb118549e6084815a8f431dcc3d0526b871e49aa93bc38d0342013c012527587ea499a46ec20f04691f363e688dc9d233a44747853aa4e717c402783aea4e322ac431526f91da206a936c28505e949ae27183f9079d49a61fd92678c16498a917c4e307f20f4a410c10b06451f463e88820815305c4054480da45e2032932c38f079d498e1c783d0a4c31e0c3df525f8c22497630c825ca4a70e3c929525b836a009292cc5630ada3012925d24b1019476633c82608907120c409c7d710251f763ee880c8ef71da43bd4885a3b2221292bc63d0d2149563b981e50c26185c3d052538c320f42928c1a303c9493e0878154a49b04240aa48819102492e47f88aca493083c13052478fba2202922c38f07a9490e9188582a4830e3c30c83d4a47f068c30c81e4a47b1ea43d587a31ae948ee43087f191c21fc291cc8ff110148de35b86e6a46b23b442f489791fe225a919c803115d1f5e3eb88848fbb1f744568582a4634754457522f91fe23ba44ec8b71139226e3ea889aa45b227445b8844a457218c455881ea453155c2375227867a480a912c631083d488e41e88e71009488636783330ef9487e31e866ea43b20f447388f4a437183c909872ca433183c3485217841e097290ac6090c65484e2dc85bf0d2148462d685af0d21483e3ec88f8a41b02ac324920291fb183c39648cf91fa23fc467520b86ba2cca469c7d711a547ae19a91eaa413472447752078ed615ac33f8790a3f70cc48fd5205834a069c19152018ed615ac1a8867f24020dda901c20f047548068258796a3ff10bc29d51fd8ee20d14335878ca3bb1da48ee51fb8ed21544367877ca3f3478c1bb51f790a2200e4798802905b0d0410781b323ea117c11b47c38f8620b410651f5836647ce1a08234907723cc41d51f187220e4c29d51ef8956136a8f6c29323cd47ae2a886570efd47a613b91e7841e0d0419151e58aa205da8f1d1d510a147863ee889709b5477e13982bea3bb15443be51db8bda0ec242cc8190d3323ac41146978d2e16dc34c47db8fb6216245dc7c3117616aa8ecc8d5120920c647f8830a3af042401251d591e623c28e7c76b239d474e42791d191fe20328e7c56d0cfe0d743cb91cd830e472e4838815916e20528e4c8ff11f9471e055823aa38b0d0411b504b91fa23fc42748098abe158c5ba47d98fb22022824d0490d3e412a8e1c4950abe160a8e0c545065605da8dfc563069e06122c3c42d08cd16162c3850f0b0946f624a849b1b59) (ReplayFast.packedGroup 6 0x83204ec7eb013900263e480088f831f0400447cb8f9600223e7c7cf0011440e3c185e7260944062df866ea1ff18140338475078543ee0309354a1eb019c99542b3871e0aca879c1a125cd06b62eb81aca05b019c9674037806e40b2875c56d25311f1e1c687c6a1c701dc93550b9871a4a22843c077245d044e0b781128d871dd4361421b834a086a219c391086507160d081c4875b0e341d643b3871a0eca323c7770c8d0f4e1c783d28507069c14144b9872612e20c6c16d03191e363b8878ca0bf0ce48ee43af871a0eba1d5c38d0755416603c923ea06f0e3493943ff8aae47f21e7c06100ce41621d8c45b075d0a8618c831305ad08f61d890f50542018411e43b1825e0ec41ff90fa87630e3c09783b100d20f3c27190fa847b4dac82f423984720c2c11e43b1825e42e41d8805d268d18d61fb926287630ec487d440b80da498a1d8c12f054218d493083ff00da0e7e308926285bb0ffc1c784e105b90a86097863521ea0ec492082a107ae0f6c87d90f325fe440c39b9036854343ec92083b121d60a84843840b0c6a43d42fc8387025e4c9c882873722064bfc879803924f6438c35192b3220223ac42e839f0d4e10d49ac90fea65318f43365327a1d649041d887350c6a1394164872f0d464ca2920c3b10e6a49041eb884721f5490685c927b21c643d431a93432482441293dd33b21d5074e2fc81d324f64ba21d8c3b121f5208e2f49326876318d409790f510460f6c8798043071a0f5c1d885e926bd208e097840b2682066c31a90f50bf24ba446188eb104607441219346a3d30d9c8f45373821e056a9b8c28502594d0687590e3267707b409752418d46440430792409057213441548678f361cba150c12f007e18d403481090542440c39b910505924cea0e9c19b070e208c43381d326820f129b7c03f25394db6217846c881704bc31a85cb0b9e102a9b5c0f3025d4d8e3079362a6d315d4945530d8ec64c32384c6150e1122464798890a6cf1ae429d811109710e861c283a0a6cb066c0e953638f361caa96dc07503460b4c96d53398bce4ce2983c19b260d4d862d6935da626498a988c5fb26354c3e0399244825f04bc87d527d8b9a1cdc97452618d464402920c6350d4e1a8c87f91011fcf18f43cd8690825f18d430e82050ec618d430e81ff025e42e403a8fe7071e186493e4fe78c6a1874102812f217207fc7f390f5070e17e41f1805b108e106493084cd078a219c47587df2482421c97dc04d2539498616281590322141a920c05b0c6a0f8c0158082a06f4c3c882412f8c6a187410281ff1fce015c09780790c32498c1eb83f321e6079427e84e1220a17dc76a92fb0e6e1a9c88190ff0702498276ac02f118e1f9e45587e70105079603c9240825f3f9c0b0908700ae04c431a861d040a07fc87a83870bf20f8c9ae8419009a4c4426684fd078a219c47587df03ca04bc09482ed021a06542bb84fa83cb01340d18ed50c2e137c0419037262604bc176819501de07940c6535d8c6a4c349ae802f206e43cc1c687c708ca4d7e35390fea6bb18d487a85f9070e0f8c26692bd07894d662f3863d267f1e0c33644e789d6139a978c07725e14a3e30583d1871e0f5c1e850fd8ac24a3a31ad0fd267e18d2990c5d909821b5a31ac63521f51fce47587f28c6b18d41eb8846a63f007407548478b321432343c8ff108e0c1231ad0fd0c6a1a1c039905f00da3f9c03c90e300a6006c87d83fd0c164c843f388ab10524c6c3018709220922f630588bc8d0f43f487581f90d0d102e20590f28d0f43f431a90f526b2438c3028fe7263e01bc82f80532636208c47587df0d0e020a98dc19b26354c7e7f390b921f64c7c9ac90f521c6014c0418605070e1fa43f3884d115621c441483c5027e4caa9adc6b70e554d667f380752172002c00b81610252421a9abc5df26794d562fe847f07854d4e2df869488030e3c305840107a118d631a8fe721fa07e48755351871a0ec29a7c3c3269b03643fb886aa69716bc34a53498a6214ac278534781e6417a993c38d00924c9a978c60b071e4bc22c7c58f0a194bc61fe92f0a68b16ec2de8024a6870e1c15d92f926564c2e985886ea66b0e3c2ef804907ea4c9e23283aea64b118c22a853a917b178c99244e789ce14ea31ad0fd0c6a4cfc45e52c18e16172245ec5a10b3a22f4960932726694cde3c187b6a66b438c02c933485a30b341688322a58316842ce90f500b64b04306860721c6440487d931f01061f9c4558829260d4b0687a90fb00b622f498f8083264e438c2d0859d0fce22ac41481d1047e4d0a45ed0ff0baa43cc1c688bd0c164b0245ed0f521fe1754879859f0b3a43ec02d931f0812020c3f4884d10e20f14266850890c723b445e85aa8f9b1f34431531d8bc64c7231ad0fd266e18d299ad3350fce22ac41481d1047e182c9a1c2450e06440299ec63d0ce14c961fa8632a6330e1401783a08c6b43f499e90e3267e18d2381c63d0d2918d687a86350d0f4c7c87d46358c0a066c02d838701064afc3f087e90fce23b442688ab117a21c441483c52656074411f9319220a1c0c2d586350d0e4c9298cc6050336074411f838726314d0626682b502b54cfe875876521f54cf699390fca63b0e3498e53198c124c642df86af0b561a1c34a91008a5314a4336533b89ca49e299cc6b70f06)) (q (ReplayFast.packedGroup 6 0x1a948d3539988ee11fc8d3919500f249a2985d155272e4d54815805523721f7c3f680832616415404a939921624dac8ca85fd08fe07bc8f59124a7334c2c82a83d726aa40ac9cc917707ce469c8d78765273f165c2865399a72e178c02681f5075e443421a8223016d4c2e985919526d642c49cc939da2ee4e6e98e91aea7334d5481583e701f6469a9cbd355205600b40fa910ca72b17fc46053938bc21d4c319539180ee499a9c7c435271b177495653718c164dc29bec5ff00524df2435c5dd10d54e2e3ad91baa6eb17f40149374a71310b4323538784ee0b629c2c8650fd2020a985d35520564c2c1ee804922ed4e0e2f19350a703062c86e537fa6d642c29bec24b26f7020c9bcd2c503a14dde2fe937588e64afa9b8c3fb05654dae9aa902b02c2437497891aea6cf4d540b0902aa6bf058486e530ba6aa40ac1eb83e107ba4c2a9aac0f926a94d6e39a85950a154d663e087ed016d4d5682a915503e607e40f6910d236e44942e8934d10321a6494b908101ea4c02830c05f20c14d360198223254d4d1e13b836705b14d0e28f84f4a6830d04901533b818611aa99cc0670c0a4c1a995d125264f07bc8aa45238d46148a988c45b234d4c2e8d391770bc60ec2982c6070c654c0635591a6880301b42004841835e4432291c39f237111c601d9371035d0a1e3f087df24de1a640d792a703a24d94197828704120d4c3e48841057d11ae235852308e14be63cd923ea5e71814033824508e620aa95dc2590c26494294cc36905b14a56142812aa51305f40ca52618b022124457525580c243ec123934ca4831aac11e523b84ee0aa28eec2170b91441e2db866c81431914050821aa1df175404a8035044e02dc91d92aca1db15ec0ca50e98ea6440a872c36b0645438640191c0a1bf17a41d950b780d24b8a831c6112489036e04880daa0bb017c92048678e96219a81dc55308cd22fe31e88be81b7036c0f8903aa0b71aac883503b847a43bc06d502d806a498206dc0db20b6036c81d902d047940d62ec83a0a05b07e4816847521be018492a502d83f24aec87440db847a036c94c4101827e0f1206dd2cf2076040411e80db08ea477206dd05d00ba03e481a9063205a04e406d50638d56439281ad0f921c240d42fd9061812a47aa82ed0b708ea4bca6c3cd87027e341281dd03b047a417482dc1f920b5417682e906100da4a543509062a07743b493d903b00d623c40f692890479002600480d8a177010c2f183aea07740ec93d90eca0774b3c11e92f9260208f408090bb00ba03e481d8095092647aa980c5fb0c0a43e297cd0e107be439281dd03b07be40d28f5c24323f943b611e90ed259e07e48f552f3a166017c92a90b68e8b18243a2935aa5cf167495640098fee0022967c06d24c94aee03688eca56715e40c652a3885e02a2769ced11da614ea85dd0bb07be42da878c31905bd40ce85a82bb21e123863e5882890d710fc95640db80c243fc43587f70486036a080c069047a499408081f103f2437c82d90e90c0a017c1218475206504060349265047a040447090ef83da1aac87748e191c2477423a9298a4d7213c1bb410180d2499411e928903da03e42498100a067074441387f701b2025407c90328203417408083df079e4394935903a91c3238494cc6ab20c14a5e02f931091ff17ec0e848e1a3ba1aac872860511c223fc81652958c220f4a944d0ef07be43a282ed06107be4172470c05f0486074447080daa05b40b4943d30b21e949ee2cc92738ebe142a935c243012a18148fe4101a0ba40d404a90e10486017c08080d902121fdc0ad8827056a0732930c43f254549563028243105720ac81650858bd20eba3fac62d0e9a1d6436185c8820341748709085206a066c121805f0062025406c87f50fee209c0e681d1056a168c0ad81010f89490687f8605048620aa91fd21326c548be8ea88a0a443181c92b51fd81b223840e851eba1ee0f7c883482b90e220ac0e851dd8d5643e2882c75f114523fe0be88f3856a0562478c61907a523b630583d291d7180c95d48e78a8a160246ad1f126cd233602f92f29197068c92a43b1871a0ec2464c0552621230602c931a917f0e3498048b780ce4d0a45ac38725f122ae39b91449153066494348a78ed24a52452c567252d228e2f188f08f031da43c041ab833206aa0d7c199035d0e761c2839c87470e141d141cd833607321e2c387078907460cd81d0839f066c0e747938ed61e4a3ccc76b0f311e563b587948f231dac3c848a18ed247aa446c76924411df63b4877c87830e1c1e043c7870e0f1a3bfc7690efd1e5e3b5879690b71d0c99c481790b6205a405c85b1015212e45b884a90ff22dc45a484d916e21fa3e7c84d0f9d1fa642687e8907322ac41c47eb91561faa3e5c8ab0f9521be455886e813b235404e487d91aa21f243ac8d510e921ce4738872907b239c41e488b91e6222a424c8f310911f2647987c890f723cc43d463b91fe18ea43bc8ff10ed20fe47f883e905f233441747ef91da1fba215c8eb08551f0647587c08c77232431d488b919618ea2d5c8c10b55222645f85aa8a3b229428e4879914e147243bc8a10a39212e454851c9093228c28e44b1911a12c241cc88b096120be44484b0885721dc21547eb90f210aa182c84b06091f26424830484eb20e413a420d905e) (q (ReplayFast.packedGroup 6 0x45dc291837d26aa40ac7e09055008a11c40229382a10346dc8bb9080850f1f9c8bb80d9020a1e7c81a91950a460df49aa902b1f7e46dc8aa81ef224a18149b391b9050e020a8dcd1550fce1e7c06c837d0c0e172c2ed938b0c6546de06c81050f3e40d48ca9355273240aa3f3c7e706f946be03791d6a2ef0df49cb91548f3f0df43cf8409235d443630281d0a103148c8dc479fa6aa40ac29183d722ee00bc3cf910d0bba3f048409054a34f4af41e24fc1a5864d323cfc79f06f9210611f82b502bf13340af47e7a21a1e7e0fa91548a470df49aa937f20550df69aa902b234e44341be805926010df6420919506fa42c406c8611020a01cc3f3437d9082465406c8611020a01cc1e8935520560df43cf90550052148c97b91b88a4746dc29191770b9e21048ca837d01b21844082807307a2469c88688c726d5148e4209195236e041403985228f3f036408290350f3e45dc1f991ae8f3f469c886804b03420e3c0828073013e009408490dd01b246dc30883d126aa40ac01785cf252a4bdc463938086fb1cd48aa91b71082465406c8611020a01cc1e8935520560df497b852322ee00bc041437da36e469c88681e7224a17ec14e8841232a20a447f9365047e0ad417a80d90c223f047de86970d2a1e7c2df864506fa0c8c0858282a703469c88691b701b21844082807307a24dae31285fb26034e9c8924841a6aa40ac980802b2162469c420910ca6034d5481591b707c617e48dc87df0d324aac98083c4a63f01c495d415f831601bc98f815ea60313348d3910d26d64e0486e93a7020a449487a82b502b249e49805381827e455487a81e722494dae082807100de449486e935f827e43d2980d3812161469e8db91a7232a4c0482a93552056016c1f19311805a4b0c9dc5301a36e04140789300a34f04148d380ef20a94a569aa902b2377015c04151a7a36e0364308810500e60f449aa902b005a06a49dc820503fe207c95d92f7058a020c02b90dca10303bc082503580e60e7a420d155053a04aa3f3d24526aa40ac8d784e326bd163e260903488b71f9c41443b18be2100c1d841058b1e4d54815908100aa116c8bb802f01061f7c34c8841224a4c6c8aa858f26aa40ac840805508b645dc01780830fc249bc0828841224a16742fd91b703ea4a5488647c7812a07343acc0d702821f122c7c45b22ee4d5481591af01b20fa48db860707ae0f9c8d38759108245543b286330b2e163c2d792110d2a0dbc12d83810f7e0c2c3c6445b820a210489293552056420402a91bb20aa46bc98e91b708b6443401691db01060f5c1f593110f8d476e3ef86991191116e4209125020a01348d791bb20aa42042f893b7276a4d4422d919507ae41748d351bba6d646dc082804d2736476c8dd85cd108244942fd9355205642049a885f1221a4eac41288c0a7574d54815802924de4a529cdc3d727354d4e2dc9352a73721048929355205642049b591b70bf64ebc3ef869911814dae9cd8104a4db01349a84105a2aa42c408291aea45b49b40d74105a6aa40ac0b08104849317c49d54105a1024dac8db9355205600ac02a8841224a4efc04187df0d3223fc0cd85fb26ca0924082919501b2184486e807709c64912082c02b00aa020c3ef92ab0fc20e1c95f83c508fa033c3e28103020e041415f922d09b54efe9aa902b01b20fac1f191a7232a1844843935ea6d74d54815802b10824494840805501b2181c9b59195235e18143b2931b10524bdc04183e107ba469c3759176a64f20a41eb87e69083210499391b6a52b4a540d74471a2ee1774238535b808e03fa3acc5e107ae18cc3ac91ae90830364309935b232a01e4420926307f246ba420d35520564efc8bb802f01b2184c9ad919500f20f442e7908100aa020c3f0926f0c3a4914931841f09c643749aa902b02c242c48aa812b03ce0a1442053bfa6b64efc8ca53c180920eb29dfc0790a47148c35583f1234d4ed61f99350a6b74d5481591af277e45dc9da85f926aa40ac1f19081257e11d48d3840326b6172c2e893ab22194d6e9aa902b07c617e4840805501061f7c95583c5099a4afc23a91a708064bdc463935b25d14efe8d785f926aa40ac1f1908100aa00bc2e78083257e1f7c97b84752556231c8d383c525d213349dec7350b2a141a9ddc4ed24894ed601693b4a77317449a653b78be2013c1d953b5a74e44329d9c64504354ec62df85af0dd94ebe014805501054eb627183f311e14eae0279350a75310d495651b9a6aa020c81540d9a372036435191b6a7034d54815816127014e9e0f39154a74b0fc41d853a382124e7614e8126a617173c43c40d981b24d54815930b232a4e749ccc3e127314e768dc930b232a17f49aa902b00b64e748bb85e3264e449412292f303a2469c414840525ee0ec4041802920a94e8602691da876301241d8539da3724c2c8ca85fd26aa40ac06c802f257e11cc9ccc0f7234d21e61d092ad0a8e12ac226887d10f14c2e9aa902b26164dfe02c932aa6174dfc06c9371234e01cc9aa902b27324c2c017927522ed4e669aa902b07ce4e72985d1b901b24dc48d3807326aa40ac04187e10fbe48d434c9307224a4e649859054a733499c1fa917710d607ac88653078bfe4c1a985c0ef01b346e49aa902b21020154123930b0d321fcc9ca91252732036404a905501f6) (ReplayFast.packedGroup 6 0x2594186831f047651040b78171080e08941138e4d03420094a2794518d52396aa27c227071e395c0b8816f044a393493b8e531c9e513c033860501ea382401783dd0ca5513e2e085bb289b0c7c18a92a48ca705c40b680eb047e4dea203c30d063e08eca208965080e149c29c846f0ca625e4a25c0f7288d51261a7837692f305bc0b8897912f60092a23d447088210f472954479cb611147984653863e05bc18a817102da096ca1b943f004a25f448b865312f150fe0b6897f12f62464329c0d51cfa1114723440792ca0c3418f823b288214e40b7852702e20e3493b80250b7a25f4a23840708da25e4a24809107ae194c2478e5b1c5208f47a980b3287d511e186831f047605c40b7838d004a16d4a2085390a4e0ebc236817102de0e3401285c30b7a381618f83150d2a03dc12d4965861a0c7c11d944102de05c47338efd12ca00940d085b50b7a3b6c11194471e8251247b2897d28963814412926f27724d347d385db0c661d4c7dc544b83420c3418f823b0a72149ca25897908da101e202840703fd512e0d0809103fe10142478f7ea893498c1fb83f503fd511e186831f04763bf40d08edb1cce088c2de85390a4e0e5406c846f103225e434c843f1efe38147b2926324d202440ff4e0582e205b430280671c092596186831f0476510477e8e670cf205c40b6838d071e3d047b280350c0a019c4b28edb0446177495394471031259677e838f1eca019c302838d1e8200d42d9817102da07144b28fa703ee38dc1ee80830fbe511e34c8e05a636074498b8e8c92cb3bf41c78f6500ce18141c68f41006a381418f831507b6173ca23944924e221bc1d092ad205a0f0c1e28547087212ac2b2884911061214064824304b602d44b2544990524a5c3558e8d01ea3dfaa23c38d1e820e3c7b283db0c3a3bf403380351c6e080c14e829f01063ab47dc87e1246a163aa20c16f02e2068c01294411cce511c76d81e71e3d511e1c68f41006a088ca21d4431f4e0e347a085dd006a0e3c7b281f11c6e0f74a1f5443871e3d941c68f4107b622a44ba881f01224bdc71b805b010551062938539071a11bca1d822512f65104a2194458d4e398aa21c5270a720e34237822512f651040f78e50a88308942eb838f071a184c18685270066111479586a71e7619544c7878d272607c41eb8e21287f016c7e0543b871a50ec113897b088a3b3c0f5943d8d4e3ceaa1dce4d03ce3942a1cc6a31cd150de0b7817112ca258c0125435844a3932a19c13b030550c605a8178a85f12342a080b502f21e7ca0d542d8a8647e43bf542b86960af41bb884310a550a60d281a304b5509e2a29154a84b05240a78024a84715843b585451091508628684f6854f0a9c131541f842a0982a0ec38d0722119aa0dc54127c5506636f86e50b91505e2b0884d251a1602a0ac55d0ac235c2a09c5b90b5a1bb2a08c41f082e182c922484d86ae2132a07d2330b0150369198582a817492c2c254098a6214ac27a5407830e5016925858086c70d8c1b887bca02f459480b83dd22f93fd61ec83e71fe9212e3b4884aa80747249e954018956131a9ccc30b060e075c9cc42638bde071212fc2630626097a9ffc4ab10ed4ff60ea82da9097212c3bf53fb86ce4fe60ea93f7854209729fac5e503894fce2a1888ca7e312d408953e1a7c223d29f7c68127db0d742b78796a603045498053eb8a9a1dfa8ecc0c923b120ce40a88328f271a043c953e986160c1c18481d504ba1e6c16b53e784e60a3a426c56110994f968e4938a914f153445351258da644929f1c42308994f8644984c6a7bf078497253dd8f9616aa9c0c56727014f6e1a88794a71715ac9c553d991f63faa9ebc3330da61df2291c52309b54f3605f93cca7ab083c1b78260a7a715b41ae938aa7a306cc15453cf8d021e5a9e6c0b900494f2e0d981faa79314ac23653c78bd24d42425c84b11f11cf6379861d0e7922762b7889ca78b14c423653c38caa108c9dfc77f08e311c422348cf919e1ab2892c333224a1df29d5c84310214e9e8e48796a73707849ccc0e304b54e5e405889491d31f6c474538b8cfe1e5a9c0c6f90f294dfe2b680d503114dae19c85510c921dfa9b3c1b326564d563c18236a65706cc15553018d8a0ab294ac4230909487608a82aea3af01c401251b9818608ea8dbc813090946561ae91cd0f2922164428480a2ef1a2c3cb5155823a05da892d21d052143763cb88850909430615890b1863208da840c5490d9a1df282ac517089940ae2b5889c9fd71b3482f444b816a112a7f0c36104c13f7638387949f7f04fc15f489d86ae213637d879488970e5c426879f089521361978547016a04940bd47e781ca09820b1c30502c51e7e43e88068a4722744834471909a23e2214c8f50faa1d021bec4330a750c1640187fa857308d415bc2130cd90a1e0269084844304c437982d8843f075412d414380ee4992082c1050286019c0328fdc828704147f580631fc1041602b805900b6430206cc5dd2699027606c810506fa1e7c81a9195013a1814995409da37246dc3f3917701b204143cf9035232a148c1be80c926aa40ac7df828721ba3f048aa81ef224a020c0cc83870fc21f7c937869925564a9c87a83c3078a088410f82b9056e050c18287c508520272143c79f21021f849378287216204248dc91b70fce)))) (q (q (ReplayFast.packedGroup 6 0x1d6c76d81f51e3d1d6e06c881f25ee25947d3875b1eca016c1ee808292cb036440f92f707d24ebc04186a31d1a01647da944f04b23bf23adc0d9103e49c497b928f275e21ac74693711efd10ae013804f00860134a1a8edb1c6e3ab42158f9502c23b143ad8fa71152206434c816f02da4bbc0ab8f1f056a138c1628f6521ea3bf23adc02702c23b140b692f11eca016c04183e11efe4bbc78f859728a910ae73387e124de4a9c0d593b90bb60a147d38f1f1f721d6c7ca941311450016203830d063e08ec002842b12ca149c021803f0a7211bc882822712ee11145fa811f1d4d25de0218f3492cb00142158e2c8bab025405b442b880e0014045842b095b1aa4714442b800a0c3418f823b080e25940458dff220a089c01385390a4e05b42448e0f072a0e142ea844508de25dc57a859701ee2fe470585630a8a15fc04a90ef115a02dc1eb87ed0fe20e7c4308e250746511c3e084ad10ee18e423c842a9c1f101c4b280050116441401394591c42066402681ad08060e7c7128387288e03dc70580951c1d511e030944a9c1f511c7075445823e2fd2882ce090d4e398c0fc8e50800b0014a228005220a395c9349450a20b00144b2840728ca391c3538e630c0e518c1ee8e53220a397aa31c0270d4e398c02d80830fc21f7c937869928c607ac72786052635518e72685d728c5519601380f71cb60f84a1e5463a86a4a9c726543d80b605c40b680eb04b2393c375c6050ca500164b28407004e0014375943d00b6518c3538e89289e08fc12c8ef90c0a0744329882507ba49bc79d81ad009e3b62a31c05b070e009c04a86a728c63cec027804d1db23aa40cc81ad288f511c40c546387ba43baa1ed43d0d4e3d7aa1ec61124c60f5c1f8943d01ee518aa1ed0ef2879518e3538e88a8bf01642fd8652a70b0f5c1f590351ebd3a6e08f8ea28dd7001435486a71ef500161138965080e009c186831f047614e4293831b1d3606a40cc85d7269a20649c286eb08da00141c3805b1f820f741f08f311f0e01341588ea505162ed40579447822e1f02002d3850c0e01f4013800507ae03fc81a9462800b175c9a6881f25ee20743f882271f824ebc00280b70882511c7418f5307ea40d2375ce9b0bae4d3440f92f712ca101c013817102da49a43758fc1275e016c02c8e8128be3baa375d3850c0e0f5ca3183dd28ca3cd437587611e2d519629386070a7251943b288a308de519e2ca84a6a8cb441478554638a4e0c343c685d7269a207c9388227004e0c7c11d8f6d1eb21d7c29c8527114611bc795844507462fec3668bfca70b175c9a6881d0fe2181c1138027270a02dc0028fc107ae4e4aa2bcf5907c23dd29c2c5d7004e11049c2945707ae10141fa8fc100b63d4aa2bc43521714e1622285d70c0e511c9c983d707f63f0402d8f2a9d3725941138407061a0c7c11d853902de149c0b89457270a49dc02581b903ea11bca318bb5023a3a6aa31c4451e154e16113807d004e0c3418f823b0a4e3b240fd8059270a1e3476f9465086a1114a318ecf0c6242e2a32c6070a72149ca32946708de1d84375546797fa1d845fd86cd17e94e162f0875b28c64e14a32c6a904794e1630386eb0c663b3c1eb85d5270a4ab2a31c607088a110476786eb047951860b8816d28bf0964075545783d6515a877c44521dd50ee079826092cb101c4b2869f28755166a2c804f0086385aa2cce2100823b3aa1dc08b1c75259618f8315287609741308407004e2594a2c85d70d4e1a7c3548fab1cd23e0c30693711ed2016c7e083dd1f3644147a1545d9d3e058475c8f0b28b70b1497754598d3e3b72759c16f02da05847658eb3058a0552a1dc407061a0c7c11d89650d3e50eaa2bc1ef1d95501e2b19406a89703dc7054e4b9c920584725543ba86a3b742eb8e69004e14e429381ad103a207c3f892712876010c0268e3b1d5e515c2368f830882512aa2bc16f02da05847908f9b1d8e165c0aa945585ce0652a25c5390a5e149c29a817102da2e8457a80b7019603ac748543b9cd2009c29c852702da11bc7a1844517422bd495683a3287638ec01f811f1d5d50ee29c852f0a4e14d41ee83e707d202dc7b48f831f56032c9b88e9092cb101c186831f047614e40b7852702e249dc025846f0d3e3d0c7348eaf088a089c0dc811d1769101e0b78171080e25940d09277004a50eca2582270d3e39a2a25c5270a7211bc18f83151cce3ed4a25825d1dfa091405a89a6a89707aca1fc6a31f4d50ee186831f047625940b8816f0a4e14e493b846f080e0c544bc943b1cce3ed47a0843f1efe50fca1b944381ee0982a1fc24701ee3a32a1dc30d063e08ec293853902e205bc4b2927708de068401281a9080e0c54a1d825d287d2596203830d063e08ec0b7831502e22594a1a897928aa098412e81a3004a0e34a2594351cce3b6c0599442a8ab50d40b78171286e5154a1f8fb51db609140198efd0346510c012543fa86e05c40b680eb02de05c4a2981a3004a0e34a1f5455a86e05c40b68e69048e03ac7235435a8aa50d47334965880e0c3418f823b0a7205bc18a852702e211bc1c6802503460974a279453286e51544b28e66a8ab088c1138edaa8a7514c12382431e01514e29c852f0a4e14d473b82451d21513e0b8816d01d5510677382431cf925967278e471c9a090c1129436880f) (q (ReplayFast.packedGroup 6 0x17d4707804b1d5205840418ec10fbe03d495584cd21dd4cfe4bb8f5f005251647d8860100b605bc0b680830fbe4aac45a90ef267e3b02a2cc9771ebe5164a2f83750f3616543de545f80b600a404187030fc608fc41b826ea8b31d4478d54518f4e0652702c005061a0c7c11a81eb0c7a181c70254478a06001471994471c59512e278815705b1511e30387f49dc305c40b7927707ae0e7c7708e330c0e4ef6319875f1c593b861eb8ee107ba3d7c7ac925d8c0e10aa770c3d71e76181c319875f1e69140e002831f02de0c340b885031dc249749de9277046a3a529dec3d7073e4ef41f483e3262d4ef671283db1c414976770850307ae497471483df28ca389292ec5031dc20f5c1f583e328ca3d4a7bfcf7f07d20fac7984f7f9c520f947104ee19dc2140ca2383eb28c53b8628183d7000a511c1f486a31cde3d0a76fcf2b1cdf17a47bf4e3f863e0c540b8816d01d64974159450382de05c471f85031cde49dc76f80291dc2514498685f900b6020c3ef92f72556231c877944b099a1a8c7a185cf277a1892a28cee10a06512c1c78489063e14bc18a817102da0fe438492630f42186412e80eb28a6165c62e8c6318be2c243b5867f06ba151487e544b8d463e6a843c05500ae3a1c8438e72a61b1a8c7b44ee18a0605c40b78e6f24ee4c3498b8e3f1dbe00a400285eb1dc225dca2585f50c263bac02c86530106476c740544b8b9e18f401486951fce3dc42fb944b0fc24bdc91a88c7255a189421a87370cda1e0c7b6544b80524ebc0418e8100b209647754ee19cde4c340b8816f24ee18747ac839f1dc23c5a98bcf3512ee3caa986c0050c7a38fc2818e6f1dbe00a40b8816f24ee17ac2fc805b01061f843ef87e325ee1fbc9558837118e43bc266930d1e6a512c2e68f4702e205b42ca87550f0619bc33687bf043a10d41ba85d504de4c5c73e544b8bf205bc0b686250e6a4be47a688b502ae3ae2986ce3f0a0639bc76f80290bf2016c04187df255643bc26692f7118e1f8491a83b502e205bc93b861d0b9e4ab43128435277a106c920c59b094d3b7e0b8816f24ee00143248e5f1ca600bc3518e6912ee3b7c72b85f900b6469a76fc02f091225dc76f8e569cdf140c2448e3f000a192418f830d046a1a8c7378e5f1c9a39a401689771cae17e402d80830fbe4aac8778edf1ca63a562f48e949dbf016c2fc8e01257e020c2b287e1287a48d47238479261539be351830d063e08d42818e3f0c3a0014014924128be17e402d931101063b5c76e87df25ee4aac46390ef099a4c342018ecf0b9e189439a910325f23b7c39b8e6ea61b4c3410252418a7214bc2938535248225dc76e931100aa03dc7485241a8b23b5a7c3d25303fd140e28186ab1cb5140e71f861d02de05c4014924124ee3e1c20c86ab1eea3d4c79885f900b6173c2cc80830fbe4bdc95588c721de4ba426687350a053e1e29c852702e205bc920927708d200142f58e3f00520e3ca34863d0cda51aca2587e1246a51443558f310b1e1e0c7c3546d847e513aa35c6ab1ee951a635594638d463e0a920ce3f28c6517c92093b90d46516440f92f70d56512c7c15465a06a03faa31c02902e205b42fc805b257e4c4411e937508ea3b7473a865301d60964764545f8c3a14e429785270a6a3b4c98886a300b2015402b8f691dd63a0475e92bb058a0812a2cd3110d46016402a8f9b1de6518474354559d3e3d967b281611d7151460b78171034249dc012804b1d4a40b474f544b80524ebc041805900ae3d9475a94611ce538fe71f94478d4638eaa1fc0f71c513f1e04a847f24a938fe0028fc71c4238b47048f410c7a05c40b689771c4a17e4a1a8e431c7e511c0758e0b00c250faa23d43f00ce018470c82591c1550fe0b7816d116a0f14709933f899a055a71fc0350b9e21a4437923524de231c95693b924fa10d470b8e3f0bd64cfaa1ac60f1fcd4d16030934e9f8f001418f816f061a05c493b82350d4638ec31e85e90ce211647a0c6ab1c513b8600285eb034218f40b7831b0a6a05c47d3841b004a18442e48fe70d861d5c7a04e9588b24cf2737ce6f1dc24c44351805900aa3f1c78394611d29441688286130c1e3c1a882cfc70c2e3c02877c05b07893c9e7908fe71e4d3ef60b7804b02513ee631e92c69f6b03f420a4fa7871a0e3c20d4ec58bd23b127bfc45907553d960b7816d09c6055a7a0c783063e0c3488186771dfb06fc11a4edb8bd2100c762c459075d3ab62cc838103293a3623486709ccf10349a84e0f82de05c49a24dff84ba03aa4b2c7830ce51fd63af875b8bbe103c319442b8ebe18ca203c63d0fea18ca07ac16f02da055a002c407061a0c7c11d85390a4e0014733842b08de3d043ad8e37008250d44b2808d1eca37fc74680f51efe10fc1ec8be49bff03f47b28f7f07b211d45f34965800a101c3ad8e3712ca02341cf4965800a3ed4a1f8005080e1d6c71b80411db610ac7a08e67004e4a3c06c881f24e221ac07e8f7e8eb70014203842b1e82399c013875b1f4e0fa44b28dff0d463ed26ffd44f04b2517c77e4965800a101c2158f41004e399c3ad8fa707d2173c7468055275e1f843ef92f71f2a48d434c92ab118e40b494b8f7f1dfa1a8c7da89650c4a1cd42ca89771eca0f14266850692ef0fe41cf49658bee17e47de8f6509c20fe4478475b9e82) (ReplayFast.packedGroup 6 0x149c0b88e631c663dec7af802907c20e1c02d86db11e2088c76c81a124ee11a420c8f3b149a293c056802500963aa41ce89958fc2020a1ced2350f8a04641ce48f19cc638cc7bd8f5f0db60f8429c816f0a4e05c44788ed9034249dc234841917ca293c012804b037e3aa408e8cba91e31b6c02d83e1005205c40b6937501063f047d587e10b3a1fbc2ea8e890ca603ac12c8ef88db7016c1f0802902de05c421f8f3b24ee3b647e0859d091e4afa082c503020a1b6c71988f102e205bc1c781a3004a013475481611d824eb47c748f18a0603d436d8e33020a3cec0b8816f071e068c01280271cc63dec4358ed903ce3c6a435c3e710d51b6e0b8816f071e04140d1802501ea001418f830d063614d42ef89950c7a4b1c0f582350ce219bc95483a7117a23c438686db0d85265608281ef1329309679a83e71ee9265607a8f130d4a3c821e8c2350ce5041607a8105071e14e40b7852702e226541e8927708d230921e8c005020a265431e80f50bbe14e418f830d0a4e08d41e88e8c932b265407a8e291c971a9471d499581ea04141c785390a4e265472780591c964b14234844b01061f7c34c9307184a39a2962ce4b132a393c02c810502de05c493b83f528864cfc734928f81064b149834e4b932a03d472d810507ce394c72f931d25e2392a4cac105251e2652a21c0f528c949d677783e71dcd494e7c183e71e85309600285df063e05bc186817124a5265607a8105000a177c1c78539063e05bc186852702e226542348c2524a718f433882350342496a7c3c6db0e8e1b0a612c029184a016404187df0d324c1c9968f9a984b30940b8816f071e0684012804b1c7f3a5c0b08eb525e23bca612c029184a3bbc7738ec910d70364915886a984b00a402c80830fc21f7c9378699260e3b7406c8f42932b49d408243d187ea5192082c3b501ea140c0b781711cc638cc7bd8ef9005201643528fab020a3cec93b8ed901fe4e147e0859d0ca5041602c8029087e0f9c04187e10fbe48d434c92ad0b3a23040e8946d1d1103d628180f5020a398c7d58e33005226547c38c251df201649838825105249bc97b808307ae38fc74483d11c1e01340258f3b01b23b62612c38f02de05c40d18619004a01340258f3b1db2036440f92f7184a0f461e893ae9f0f2654281810502de05c4a21925324ee3e1a929c503020a38cc4ca80f5288638fc7318e891f563aa479d944b24a63be2a25c385012a0154014819b260e20947c787c521c6040c760544387f23e3a4cac503020a26547af526982de012c9ce4ee1a8b63b024cac503020a38cc07a8fab1cc6265479d83dd1f8e309607b8e88932b00142f484591f1e100c1d5410581ea001418f830d062a177c0828235132a382471d8c2524d238940f5825d1dc23f1ca278e0a984b06d47074995863e0c34082823524d226524d1ce4f1e023bac7e38e76932b03d407b8c25063e0c54130817102de0c34082823524ee112c0d0821d02da06d40d981eb03ea51a401294530fc624744ca89ad134620dc25084a5066209bc4d389b5069e153ca10c377277b113c8e15269834205bc0b89268984b05c40b7830d063e041411a927703423094a239269871e496a612c3d718493a4e78783dd1e153096002830d063e041411a85df036a2e7e707842a92cb0974a27444b805200bc729410581ea0c7c18a944312ca112ca2780f5000a12842ef9269173e514c0824b9f82de14bc18a831b0a6a05b430681ef24a218cc3a3875f289504160029459277a112c07a84a1094649a4a278b9f020a07ec3b28c250eb601447074c2582da1d94173875b0a1649343049420820b00142ef816f02e2511c4d1899f004a07ec179921502092e7e0b7817103422e7ca2389a3004a06e40258c25023a3a9a5cfc75f0a192596225816d09460652225c00528b2177c0b781710ce217042e185b7004a112c3b0863303ea01444b282ed025525960b684a50329112e002867312ca05c40b785df0ce217042e18025004e16dca2c93bd01ea1224324831f062a517c0f5804b0372097474986330f6203dca298b9f28c62e746258c230896313aa31c26d17422e941cb8f0a973f2e7c1368c489d270f5c20783fb289e51a43f087df246a4aac74994631e693a4e7b68fc321f63a4aa34c08300b63c3aa31c58f1d4d517e186831b12ca0aac002945902e205bc2ef86710b82170ca2f8024a6fb39447878f0b1d96016c2ee8fc092cb259400241058a6a14bc278802702de05b40f781f528a606540ab8375020a020c3f1883704de397c1118edd1cea4df4764545f82560142a2cc5df08b210141d553bd81ea38ec704831f062a4cf470c825d0bfe513c705809500be47ac23f92691c494a8695080b6a67b07bc70e4ee187ae4ef207ac0050c7a03d499e8ee0a88f3d641ee8f34a67f00b40148e4ca67b177c99e866f0c0e1a4425087a30c653b8600280f51d2a140c7318e331e7600a47708ed901b2177440f92f7267e3f049d780591d12518477c533f87ae0f741cf8f5e9dc338cc2f58ee10bd64cf499f944700aa518474454478bd64cf421a863d0cde3a5479d80830fc248d495685d90f063eba153c04b054d4cfe77c84a100b20e7c0418f5f0fbe03dc3028e058d32230474440f5800a140c18f830d043a08d42f58ee1288e38147318f8f005225dc7af805b267e))) (q (ReplayFast.packedGroup 6 0x9143528e4d1c5218243a3875b1c593a5e74680ad1c12382c3038e96880f177c00c801b063614d430384069d2f18f407186949d1b38247058e330d5650fa726ce131c3238942978315063614d472182df09f6135415d8c3e9c9718cc305852f0a6a0f343a3875f09e9392630887029c3b10e443b4e0f819203fa704ce2d019203fc0b68597032a0e0470e4dff8e2613c2531c16f00564cfc9ce8e48935713d496740ad81ea03f405646dba4564ab207ac539015a03d429381a312ca11a4186831f03d208d4002808b02de05c401285a18b6617043384503824a06ba1e7c223047903d628180f4820b14e429785270a6a395c1118ed281eb0f3c18f85a101ea02b4002831504b61b6c082945312f2269c019822313564ee440e881f0fe249c4531902d2881298e2f4804301220ebc21a85d51d02010c707863493573a241218ef8934f3b241218e7492f318f499141058db60c5418f825b079e0c342d08235015a04142de8963044602d476889a50c6a4aa2082c0ad020a25960b78171071a010c012410581ea0f3c056853902de149c0b88469020a259236dc3cf015a395c0458e0f0122498a1e7c0f5015a0c7c0b7831502e21b6c281825b079e393c7238475048626ac4b2c08b00490f3e18a831f0a06096c29c86db061a168411a80f5015a001429389651bfe11a44d3843f12f20f3c111808d17c90f3e76483cf1cea181423a809504864d3a4bcc16f02e200944bc8e0914c537fe18a831f04b625940b781710086383c01285c31bfe1a54a294e09844611d473a4dff8122267a4b2c3d9134e010c4b249a79d9e39f4773822308ea090c5d1496587ae4f1a375c31f062a259236dc5c1061a0c7c2d08235000a16cc29c8527071a3a322d0c0f5015a001429c831f02de0c542938171034249dc02084691c1e0094082850304b6168436d870328a51b6e4d389ad087e11d473e45a19c9e391c23a82431359140e07980ac820b0e3c0568e571e5610fc079838f1dd60c7c18a825b1d02090c4d340f5815a05bc0b880f51ea60e3c08281a100820092082ceef1cb602b418f830d062a08d411e822301e6096c7418243011650da07aceef015a03d472d80ad000a1814033817102da03ac7418095263647ac412847f24de3e0c31e86950c0e383c7bd8041277208f207ac31f062a03cc12d40ad863e0c540b8816d01ea1bac2d080f5015a041428186db03de3c4a5f4cea502c23afa375cdff000a18f428180f5020a1b6c3038695015a38a47a9805b17d20c7c18a8e0904b61bac7774e09800a18f428180f5020a1b6c303869504b203fa6ffc0f5020a02b471485030db600141eb839d28ad21ae30292be854f3cac02d847308ea3d0c73e863d0c0e1a5412c86eb1dcd02b605682a717d2123c4354be982de05c499f9277089521ae153810510d6395c1f080f5257e17f4734943d01fd21ae28180f5020a1b6c056843f10d610d400285df063e05bc18681710d4a126c7a1863d0c0e4d5c348866d046a1e940d08a8924b521ae153802901ea02b421a8503020a1b6c002831f02de0c340b89277046a4d5c35284991dba3da402d92bf0b3a3f02153c0ad086a140c07a81050db6001418f816f061a05c4704843f1c4249dc11a93571c9502b6002850301ea041436d853902de149c0b880ad054e385c93b84691c96181c0d085df10d618f4348866d063614d424a87831fce1e943618a6d0b9121ae9ab817102de0684532925a854f02b418f81050a0603d436d831502e205b4153933d0b4337fc07f42a7861a0c7c0d48235000a140c07a81050db6177c31e860726ae19bc95482a70b42102471645a18c661d840fd439d8bbe4972056c0050a0603d408286db0bbe02b41eb83e128ae1a9492e8f68815b03d428181050db602b472b805b02de05c41ce8e4d24ee112c72980830fc248d495686a50b3a39a495f8475287a391a1cec05b000a177c18f830d035200b411a80830fc21f7c91a92ab271a394c3528e690c7a4d5c33782a71c9e43fc30286531c8d02b628180f5020a1b6c0028539063e0c342938029073a06a44358235015a11a4795935726ea3d0a056c0f5015a0e74186831f035208d40828be912f203fc0268bf5288a16847514be9871a0c3418f81a9046a03d40028503020a1b6c2ef816f02e22fa401281a30b8603fc4c0866f1d2e04a42d04e9780523bac02c87831f82176c7b64be9861a0c7c0d4823501ea041402683a717d203fc2d08e9a8357206c0d545a1805205c40b6805b26ea3f04041859d0fc249bc0d580eb0ca6049474b8eaf03aa4aea1cec0f50a06041436d80050a720c7c186852f0a4e14d42d082351da6016c01485df26ea020c76e87df0c7a4d5c955866f25520a9c1ce45a181ea140c08286db0b423b2e0fa8f0e8b4300a402d92bd01ea140c08286db0052016c0f581f51dc643fc30286531cf102b601480f5000a140c08286db04464eb43f087df255616840fa8f0f00b602b22d0c5390a5e149c29a8ed31d9607bc1cec05b1d9243fc30286531ce90a9e1c6860702de0c6c29a817103464b1c01283a71f0e18ca056d375070e48d410e80290a7205bc293817124ee11a49ab8f43255a16842ec8fc3054e3abc056839ca75b03d428181050db64b1402d80591dd607bc78752c58052020a526cebd02c23a8a478cedd03ea3c8236dc53902de) (q (ReplayFast.packedGroup 6 0x124022881a934f17a49d248c99e3e002c029807900e623249ca80831dce476c73e49778d5617440ef8f1f063e0c540b889771c0e002c029807304b6232422f8e49018e087411880830bfe269c72348c991923bba703c9770d5617440ef8f1f1c0e194e72d8eef00b2194a72dc31f062a3924078825a8ca717ec32948c99d06116c46446539e3e0c7c18a8e490ca6096a703c9771c071aac0ef8e0728a6380c02a80831c8f1f7c34c88ff2771381e0648e0292ef077c2e8838f1f2a011403c86ab1c0e3a943518eaf12ee3a9a703c5d103be173c3558e070fc248d493783a100f20e3c7ca80470b9e140a703c61900f2020c02a8e0728c2380e3518e029c0f01548438e829c0714e429785270a6a3a440788f828a07140c759481b82da51722fccecf1d3e17ac11881c5053a080a2e8c1df1c0e1744013802f005a1aac78f81711cc6031c1188e028ba31aac2e88f1f1036016c04187e1246a17e421a943d1cc517e602d80830fc249bc91a8f1f015605c4063821d046222a42fc8e03a1be3b3a40dcf1f02e23d4c22f80f1018e3a0410e823100aa3b44041881b115121e602a80ef1d011db623283b28ba33c7c31e80bf0182011c0228049015605b42e887e10106016c02c80571dd63af4a2d8f0e8ba33c7c937876d1d3e3b3c2e881af0ce20a2c2f38f468edb49bc91a85cf074217e475185031da117e62e7838500b617e404192bf0fbe4aac1e288790eda1dbc70181991175381e0ef8e5b261a02ac78f817100b617e495f80830fc21f7c91a926f25560f143518e071ce621e47a18e4708ca22a410e80c690f315942e786ab10f24ab2739ce070aca02ac02480471e863b742e7938d0d5621e621188789cc7117c2328f309cb73c7c013802f005a1a8c723c1711e86391c76e4e5382e239f473a8e4788ca298e11880c6917f016400580270ca511f6232841883bf02b40ef807108fa4ee405681df00e211f478f92691dbe22fc53180292871298e056805301061f7c34c88ff048a3e6c7568f20917f02b40298e631df23eac014928e88fb077c07b8f1f0c7a02b40ef806f00e249a445f925d08fa3d7c77c8ec1116e4b0c7d8447da4d2077c45f80ad00a6002c531882925ee11f40414a63a4d2077c45f925d1e3e18f4056806f00e24b0c5318eeb1d7a4bf47b84a63815a077c03780710d563bbc75f88b71f1522fe8168f7b07c63d4a23ec02914c63942080c10121e9077e93481df08fa22fc7af4e01a88223ce18d85350f061b0a45fce811cae3c7c45f93af0fbe1a6494b8eeb015a391c98648bf87d63d4c1eb83e9206e3caa23ecf1f03be17ac93480ad00a6002c45f83e30bf223cc23e802901064afc3ef92ab1ca638043518e8e9c0301d473986791c01394e05680751e3e11fc7008ec71c8f18f430993109c03014c45a81c7220a3c7c0f38f2688fb17e41f18f1f1c02391c93e87e10fbe48d495583c3078a11e423e84751cbe396c76d844b2616394a93ed3751ca123ce1f180ad00163c7c479844b0052391c727905d1cb63b6c72f48f380fa02b403d85f907c6014c0b680830fbe1a6495583c5099a49f44798e76a4fb0f8c056805301061f7c95592f7118e1a643f09235062a0c7c12d800b21f649f2479c8f321e949f62fc83e3257e11d478f929713463bbc31e8695220a49f47818ef30f063b6c3368ee7086a50f62e792ac917f02b4029800b1e3e398c7448029287a020c3ef8699117e3b0403a8ef90c0a230245fce891cc602b4934807d026222fc03d54418c7a1e6c34948bf9e3e002ca1e8fc71f56184c02988bea623075c34a48bf9e3e00a404187df255622d47f38fb083bf49a405680531e3e0c7c18a933f1dbe020c3f0926f117e077c0eb825a917f3d7c08288a91da1077e056807d03fe077c029933f1e3e49a476f80830fbe4aac45f9441286e4c44a1c54418e063c7a45fc0ad00fa07fc0ef807500a64cfc78f92691dbe020c3ef92ab0fc249bc00c8ed91cc63a2476080d91f823f1c45a8f3b0bb63eac7d888bf1f5d3b7e056800b1dbe0f8ca1ed43d07c23dea76fc3d71ebe0fac1f48edf1ea550f61f183dd1f1e3b6c79d54379cea43ec76e53ad88fe4afa934c07d015a01e493481fea72b0fc47625269862a02b4039831f00f2096c03b8053001601f478f8203275a392493493951d1e1a8c7445395a6ea1f7c34c93b911924e547d553b99df21a8c780538587e240da934cf1f07ae40dc9c283e91d7249a40b08e9ea75b01f4056939d80e603fa9c2cec124d2058475441419d063afc72d8eef26ea00a404a824302814dd604193af14c5490e921877ea06f116481b534f8e4e0b7a990c7cd26414c8e0b781710b82170c01240f581fa03e407a52c38c1e1a520a0c1410fbd4af622d88c0a577216495351fd81f602b27cac16f02e2068c03c80249e3f3c7c7ca8ead82da3ab22ffc5dd00764b0c953424b849617fc23b91fc8283066c3f9869903a2073406b85a302821f0292ec0e3015947ae2b78186a05b0f849c24fc39f064c1c7774f878aa20ce43bf4f6da3a60dda771c3e91e693a6e746847708ea3da274bc5510efd3a3629c852f0a4e14d47418e9108e63a02726c11f18e138de0bb8e09901623ec3bf489d8ade22748e5929a895b38247058e4d01ee12b471b4e4d9d1a02b47048e0b00e601c470c806f063e0c5474b8e3b04ba) (ReplayFast.packedGroup 6 0x2b403e82a7273a02b400080571e3e194c08042a7a55202b4029800100ae3c7c1fa8e570052020c3ef86990202181c375807100de3bac75e8fe7265e3dc2080c6a51ed1000602b81010052000499f81f51ca1000678f8057004e0404097802d005e00042ef82a7047a3b3c1c6846501de394c82e847524aa3b2476e81a30c1a18f41e0c6910cda1d6c2e442a79e3e015c0138101005e05c411881eb018e11947318ee720ba03bc73e412f805a00bc0b881df08963b3c22f8a628203016c01380571e3e05c4080812f054e077c22f80f1018e087411880830fbe4aaca1b85ff1cfa43ec7a142a7825e040402d83b5004e015c15381eb01de020c3ef92ab286e0f047468e9b21f63e0a1e0c05b01061f8491a8f1f02e24afc1e185fd043a031c21a8465271a3d0a153c0ef0e160ed495f8e8d1d361d94777412f82023c7c02b85df0c7a04bc33680c30cdd04be02b86071e3e18f4080805b004e177c03e831f062a05c443588bf01061f8491a869501de096c96388f1018e07ac21a845f054e4e349568e75025e16744bb42a7871a016c04187df25563c7c2ef863d0c0e22fc1da8f31054e4afc1e08a510c02133431893631e9923c678f8101043a08c433580fb071a0ed402b807d11e239d4097847514a2299420b849b0b322a22478c05b01061f8493783b51e3e4a9c2ff859d1e620a9c95f48bf80364b42435c607134d1d6e3cd88f2820302b478f805702021bac03780710c0e18f402d80830fbe4aac34c86950d2208fc8868eb5116a1e6c78346eb8c0e18f418f83150dd64a923acc0950eb11bae303863d262202b2080c10100b6015c375875b0b3a17f47348fc111e11d6e29c852f0a4e14d495f875b1d2211d47c1840f1f351d6e239847f1d06103c74346eb80b6020c3ef8699015a01c4375875b08e64c1c777840f1de51d6e02d80830fbe4aac05680710e160f1403786991e024d7c763470b8bfa1814780410180b6020c3ef8699015a015c03e8f1f0ca61c2c07f807100de3f0c9bb92ab0d32016c7808ec70c0a0402385cf1f00ae02b4329805b01061f7c34c802703be03dc38581eb076a07bc9be470b876a268ca29910c8dd721ac95f85fd1e01194e00c801b0bbe18f430385c90c661a4418d85350e164e4c3614405a55a48ac95341df880a3b12013c02700ae3c7c0ef86eb0ca61d6c45f81ef1e1e3c8473c85fd27590f0e3f087df24de4aac1e1859d0bfa4a9c76e48bf80161fd607780ac8eb7183400580ad0092511c3fa83a08ca7015c375860d001602b40098f1f0bbe18f432992c68dd71d6c0ef800b015a00440098f1f00ae177c700800b015a01247738eeb07ba009c78086eb0bfa4eb473b475b83be002c056804900ae3c7c0e380590eb6511c45f86eb28a6380c3ef8699260e07443028f689c07009c04148bf801602b400880130bbe38023adc1c703be002c056801100263c7c02b85df00fa1d6c2e888bf1c0318f430385c90ca7269c329482b8c0a20aa4d3cfe711e522fe0e3802700161bac3b28e811d064bcc747476580b2071c04187df0d324aac9838fc321fe3da22e8c00b015a011c2ef85d08eb7002c05680470092177c03e83a10ba3117c0fd87650eb616dc05f867087430e841ee83e71ea50e8679583e11e61077e00580ad00ae01f478f85d1038e0e84996860b008a012400581df0092309402c8047004e3c7c04187e10fbe48d434c9307117e4ab476b8f9b086a17fc10e9356917f011c78f859d0bba074476e823f0022004c2ef863d0b923804329c66d018a19ba0efc1df1d3d174602b85d10ca607bc78b481b8016499a329c00b2659174602b800b015a011471f43a18c16002c05680470bbe05bc297853502da0fec940863303f61d3c175876502aa13d20efcf651e69015e03e8f1f03be015c1eb882307420f8c1f583e91efe3b8c7318f2b0ba2002c02294548ba30e3c78f81711f2a031c77380f1043a08c42fd8e7d1d9e2304016885911510e8602b81df1e3e0f5c4118f3b07ce03ec7bd405783be17443298f3b005e015c77c83a11ebe206c3028059010622fc70287de9037174402b8ef900b2077c3298f3b005e01f478f881b01063b643f085eb0462071491a8203053a0a7c754858f1f5d0e862e880571df201640ef86531e7600bc78f81710742002c039881b1d12020c76c87e10fbe08c491a8699018e4c6c464c43525cd0e861c785d103be05bc0b883a11db2140e0d0804700490e860ef80570ba23be402c86531e7600bc04187e124de48d42ee881b074206bc02281211d51015e2e881df02da23241c78f950a063c6c02b8ee08a0717440ef86531e7623241c78f95008e3b642ee80451d5201e401780830fc248d49378503074123263298f3b005e3c7c0b88f5f00b6232476c8231008e031c21a845f01063dec3f09235255a03bc2ce8e8912ef11d495f48c980b6194c79d881b008a3aa42ee805b005e3c7c0b680830fc21f7c78d923524de4aac2c781af1f5e3e3c14285e70eba1bb435b8fb1116a3b8240dc6531e761db62ee802f02e2020c2ff87e1043a48d49d480c68ca73c7c2fcc5e900921db22e8c1df00fa3c7c0b885d1071e1aac3298027005e00b40158f951cc617e406389a7046204ba329c6ab0ba2077c78f89771192206c32988c9071e0ed47ca8049262e3cc240dc1df0ba225dc1c78e031f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x392e09c81809c931a349c44e4786d20c8a721c1450ad2061271fc65527d538ee0dd82049c67083c8e245f3874a17ca714c5c90e32078c16b47198e1e1c642e44e2584ee4a62710c1b30409386610782369c2f1dac87e424b80be092a709c32d2859382e19a942e9c0f14fc2634e0586b64f3a0efc5cd03bd380e246941a9c0315a4a194c378ade4652612c33122a92fa61a0932a8edf017c98d463b8ede18ea41cc38b107120be1c5882e89630e2c2584275833e09d2445c76f111508360ce820c8f8706743e147eb87121faa479c33511e521ae2b7886a8fdf0d5c3f74529867214a25cfc03b2719298e033910c949b15249eb458f8072163a45ac6112775013602693b48e130e3c384406580ca22d24d3d14d0e6e452a22dc5eb08b5268e1c78f94881b103485d49a1809e43ca4bbc35d23a247244bb499fa7a64a348e149778ade21ac0c286f3026213d247fc5410936160a479c54f286123c62a7837723ee50c2464c54510f30cc42c09233284d21ae1ae879490570ce42a8880323aa05dc980905e9037152408f833902ed1fce0ea92e48fdf159c7ee47c78ac216023b6c55d11cd1d967308e5f0a751d6e94881848eb30c4c18382368e2315a409d81848e17158c3b5858321fa22b433c91d125b203240c346eb86ae482a329c581251a1e5210fc367043d17f618c8309036608da2fbc25d04c2027c8eb45d1868242c4155452f865a4202294c55102f1140e02693c6895b133c42444838e224b0222fc3712565116e023823103890b0e22984610a750b0616182ff0581112e2b684830305101e02c88fe880b01a493c43fb827604fc59e43c782de05c428143c389c21cba1e0c63d07431844348439d8bce14a2153c5950f69077e2fb87370c4905060059262825f1164336402780de03aa000c12f0002009c71641019eb23cd41ec8f7480ab1774080402780aa009c03680f481b3030c33640558002009c02a83fd1c660fe47a04055800212b407780011e3e009c0a08e3300aa38a49788e13071e0c7c18a831b1c160e7471d826108ee091c933870900f2390c16f80d91c31050600084ad1e3e208c0a080fb1efd050600084ad004e3c7c0a08e3301de206c70584ad01f638a41c7831f02de0c540b88f951c32096c121899f004a101c71d847718b9050600084ad01f63d02013c001025e12b407d812f00023d0401380011c6604be04280f4820b019c41541018076101202ac0fb0959009e0008055082610242078f1f0202009c31e8607289a000420980ef09590406000805508264cf202acf1f0bbe0154306842a80ab3c7c1ce80550016014c04280011e3e05c42568e3b1c32208c9838e21004e209422f926f018e08741188e1700af00ec2ee92a680ab000478f80ad1046015401e85d1004d015678f85df173d009e7128e291c76388470c83d925e5000678f80270002015402b812f020218341eb85df0855040678f8057004e000402a812f07ae0e7478f80270002015402b812f02820404122810482833bac1ee83e11dce3b6c777412fa88e077ca2b41059e3e000402a83d700ae01f408283a110464c7405680ff00de2fa41f08a4c820b000402a8f1f00ae009c0ef8101025e05041ee8eeb00b24c1c41287ef07ae519c07b80fb086a3a0472b85d5020a07d474941419e56016c773910d105221bc38580f71e56016c1eb8e7d08fe0f1c266927a82033da41ee83e11e863e0c76d8f9a80ab015c0008055015a01dc78f85df0c160f5c725405581de3c7c1c780271f2a015c18f831504b60f0400083d700ae4e441c780271f2a514c18a831f04b600041eb8f1f10460c6c07d9275184a494c38482df00aa0f9c73e8eb91e9a11dc06cc2bb187501567568f128003009c78f80570bbe0c7c0b7831502e204040978001071e182c7ca83fb26e2096c3198e4928a6267c012805300ee03ec18a831f04b6514c4ce89a10636020c3f087df0d321fcc02a93071c9e39dc75a87590ec20b5461b40558a7214bc29385351cd23c0474887c71d8d000678f8057004e040409781df0002177c7958055015a006c00c805301061f843ef92350d3203640388eeb260e3da431e86070d22172434a875b047e19b446481d081b314bc00085270a7214d478f8057004e04040ef8f2b00aa395c09780ad00a6020c3f0926f01b23b4c3ef86990dd63da498381eb1dd5015678f817108be03c40638e81046201543b68ed0820300041538f5302020a9c0008f1f00ae05041e181eb1da218340d180270bbe18f42258f2b071a11942e4886b0cd9112e43c876c8787000415380571d960a9c0008eeb00b2050478f80571da200b404187df0d324c1c7b4863d0c0e03bca2642a7828203bc1c780271f2a0a9c02c80551ced0a9e18a838f004e3e5418f825b02e205bc1e1802503424c8c0a080571e3e4cd43058695054d0f0e0a080571e3e4cd41c780271f2a0c7c18a817100a601cc12d83c128a60a9c11881f5018e10d4785802f01061f843ef92350d3243a401792ad0b3a17640e88f028783182c38142a7854e1a947988fc3005e116a153c1711dba3d0c01685ff010608743f080c7246a4e3a0a0c07d015a4e740138001015a050415380530032006c78f80570bbe01f472b802901061f7c34c80ff00e23bac9838f690c7a181c1e0414180a6006c7a98f9500ee01cc0a08f12854f) (ReplayFast.packedGroup 6 0x517e9e7920f149951768ee8c24a8b706840d181fca05b51648168c90a447049491140c5836a031411c54598d0219fc63a46938b5a1a4aa1bc13f286d515e13e82d8a8ab2404a29c8031849513e1a88376a89b0d2c1a88d34a89704ec0b3426383fa098c1014f4786d63d1aa22c60b0b91510e25584c4a4ab0da492a544183aa087c12f930d86324c32470c06711c2298a9fbc63104054bce1b381d505ce4bcc40a890710d64fb4379867927ed4bce173835d0ade47ac0c280c902624bcc10f4ecb830604c49fe87f30f363b2aa1cc355107e474415e8181038e032412d52f386321fca961d2c31009094e12992f284c7010413153d9a7b24f5aa1bc3570e0e240c3f7543383c2096aa18c2cb04b550be13e8322a85b47448e4822106323c0aa0dc20f241a24044078f0282c704740b153eb8bca08e29f2c69d0efd4f76324846aa7b3202c47d91faa7af154461253cf8662152c0928176a24b15440929124a79321447b2520d8672154440191d524193c0e1ae8f02a77720046124e4386aa390a906c529241a1dfa9dcc35727154ed64018176a767201441e828ca1fb195c87e5223a4460a429d6c551275723e43ec8c24a1fb154419c90fd0a514ea6023804505514e961a8938a9cbf1a3472f414d829a117a9cec343002650649cac2ad00960aaa9c7c03f03f54e362b7835d030947ae1ae91eaa6fb2b6c33f8a88a6ef0ddc8e98f7aa6eb0f2420e521d8d8a48729b8c5e50bc20aba9b4c13f02722e129afc67926af032412f534b8b7e16dc398533f8bce19ba787cf0f0f2d4c363cd930ca67b06940d1825ca66b07849ef806f04bd4cc62ba87a0a65b4eac15e532ba7da0d742b791cca64722744ff5321979a307444e8c18a63b17ac337531b83b2097a98bc7070f314c463bb9330a61b094416b530b8b6e19ba980c14d028e0092740c07504b51b6e3ba8e80835f1b6c0d752f3814a4eca76bc1311dad3b7e1b881511dbd3efe37f8fbea5cf12d429d52d190224b0e3fe8166a5831b1408a94009f1f0da47c74a6b94d629b401242218ade0d748e891c904414ace15485ef05594aa603b815a9c8f09dc723475b8ad21d6a3c0c54d0caa1e02952c1fd040a01ac928529984360c8a948c907102a1c420e5c5eb243d07260e581c927b94a3e9c58c04a50315dc0c6527d8e2a0b6293dd1e320bd3e2e13b8f8aa4eb152c08f84caa4d31ff40b2525d823e42ea92ac57702a20632929c7d9120d43f640590fca4170d641ad8b90a3db04c40b351e58af247c2874c60721d147768fb8376860b0c140b551d98a96476286ec56b21b9476e2a5832b23b3047c0bb4e638ee20d0473182370a4e0a7c3c6479386a61e4a8ebc11f280146562dd85c10d2145de19c91e4a2ab1834102470d89661c3436e8eaea29b1d4c3da475b89561d6a8a5c74b0f7d237e1ae856f11be4fb2886c35727c944161ed900a9f570d747d54ef986723be287fc27705a93a4619c8e909e030ce42a88f009db33b6429450fd91f61e0287dd1c90fdd43ce37382aaa1d318243d050df863208d285dc33923ca202c9ec44b9897214ea858c815120e21aa0a2c56906ba1fbc0a288dea10f0d6c9c0502d8d06377a0b1c33902c6479214ac29506453f9e47c87d910353f7613b871505ad3f0e7ac8fc180d2056a7d5c20f04b6485c06486791f5647aa7d8c1c10ba13ebe08a82b09f57472c9f64e9b86de3a6a7cdc5671c093e561b691e69f1f1c6c7c5c15105b13dfe09c82be9ef715bc94d4f718a9a11043bf4f4184ee3bac8f487751e813d961a583769d23479482f81151d213d7e1098236919715e41b888ca9eb309e408482a89ea70c641584f4d865a1df27a3c7270f413d0e9c58b728f271bec3c94f4184ee47a41b387771c513cee0d982389e6b1a3c9454e9b8d1e1a3474d4f2b8dc606ec1574f2788fe2a22790c36f0d1e097430b8e609d7b1e0c15648cb91963af47304f1b8f060aba78bc56b22ed3c4e0ea82d69e1f3944484422190d608840c24f0b8a4214c42374f07834e3a7a781d3ed23b247aa780c77f241e14a277cd1d510061544294877f015619249a04ef38a3e4f22777c77704260c8a775c34103821b8c1554ee78c3a080a771c2710d0d3b860b7827923cd03a62a883391db205da073c0e901cd3b7e39382d89dbb13942834ed9a41e417a76bc0c908bd3ab639b8eac9da7156429d4ed18dce0ab2767c56d25353b2e18c825c9d930d3c7b687109d8f474c0c34ec58c7a08da760c34106320a5411a48cba5b6232c038845e9d7f16b49a54ebda63e232c03a818c9d7304fc0b345f38cd217ca75ac31906160c7c7464eb386320c2c15540e781ce0092695cd2b02762cea757c27b0d853ab6990858e9d5326244c585c89d4f195c5fc4ea588de100c2364ea38e264da274fc27900493a6e1a091e7240a09ec2e44e938646086c29d4e918d8a0ac272dc7251cb5086e216842f04353a3e024841e9d1b48148ee83229d130d3c1a58b3a9d070d347414e87836607fa741c34b18813a0613d83229cfb16c42d687309cf30c8c90282130b91398e1a08e629cef01d44654e759eda4a6a35ec6bd0b9139ce1078341000247b411a4e69814a086a731c23705270a4c1914e618af20dc43d048898dae236c4444e5f8d1e172272dc71f0b91395e10993889ca70d2c8fc4e518fb60dda727c34f030d)) (q (ReplayFast.packedGroup 6 0x7cc1d09573009a3c641eb82dd13550136ab983a107ae07cc02689ab84923c441ed8f0c809b55d41d083d70a5a14cc4d595752ae60e840f981e901fa01b41c780410eee0c8429b83170ee60c7429981a101f203cc12d80a9004a044c0268f152ae2395278ac3e51e2939567748e551e6639fc7a28095049501362f8804caaeb0e841eb95752af2138c0a1557983e63c62abbc7710ee61edaabad57307420f5c12480fd2aea0f7c1f28f2eaaeb3d5c1ed8f32aae707cc0fb8f1c9cf71ddc3b99570874307cc0fb8f1d01e607a40f983a10d323b9494b8e7aaae3184434d43a1918607cc0fb83a11e3955be307869a9e531ddc3ba81a1071a17c42e443a19e521ddc3b986a307423c8a97fc6a31f6d3ca6ab68f290ee21dcc7888f0d2aca1cd43558f150b361ed2794c7770eea06841c685f10b92183c78c8f2925fe077c792556d8d463c8a082c245020955ae7b18f3f07ba38d27a5c5cf0b9a3d2a24fc249093e4eda42cc6050ede216402b5569844a4a9a81cc2252071559e24d92438caa490aab2c5cf07b64ba2ab1c6070c2607faa18c3192861558608f92c323b154ee1a885432a75557e3408e16aabb0cdc32b92429d371dcc74d555b8ac6150ca595559867a483214cc3670531555e08f91772aab48cc3b641b18bba06c2aa9c34123ce3bbc34a48278ede17543f888269ccf010c733555180b2020a966c605259948ae01d922aaa9f4ed4480554da3aa3e1aaa5c80322ed55262b094bb27b54a362b18583251a21aaaa3c0f908d506c60d883a2aa8b030c11c522ba4560e8aa06d40d02e9550e09c835528094f76457880323aa14a47c380ab27b94cce8bb93330309550661293330e2150de1399436aa7f0cb41a8953d9ca2160aa9dc32d0f8e394672888b8aa731b84a7e553791a622caa9ac377295e215aa99c60b079954c632f9388aa5f0c9c1bb51b781aa46daa96c55d0b014f8652686d327c153d6198817683130d740c44fdd85ca3f72a13c32b29e9392610b8e489e2f0d6c78b53178662509a140c281262d22d603b88b4861b0c7c0008649061a08ea99ec02d0479074e03381d28e170d7438545f7a67a17da425c32d10954d9e1a0936691d7019c47552438a86490aa95c3571869543e195950ea8d705bca355529972a49745c14fb18bc23ec2a93c71b09e154961ad891ca74f15849d38580aa47138c1e9552186a20d341a58c46aa3f539ca64951da0020f94810551ba246419c122907eaa330cd40bc551786920c8aa8ac30705b153d619a94f4aa27005400580c6aa2323cc5e1550fa3ba05e2a86c5610ac615745c5550b9006206aa84d20f114d541e1a78710aa0b01d49715503900614a4055834104760c6441551c7905614a418c91c691cb0d3c47243d380ee0f4a925d24b0b05540630c85c88c8f086432354e9a9ce4004a749020a9ff0cd40bb54fd86861e32a5dd4bb120d4e9e9d388aca9f715849ed410d821a04a2a76c1a129d953e69db8418a9ef0d4470b54f586722f82a79c3e922c5391e0b68e4691e30cd447854f1905622baa77c32b02f1539ea73916f07ba461aa76c1a5046d53aea73900129d30f6c80654e787c60fa48ac54e5849211aaa71c5e10bca0aaaa70c6fb0e0e35b2a6fc11f02cd53761af836120b1536e1a194190f19194e2b08652a9b3155c23354d786b25012a66c1a129991f762b187dd030553569d480c6a9a703040124e79868239e2a68c4b30e3a13d2a67c80302f153360d181faa997200c47954c9a2f6465c1f19014a1830d0486054c78bd20eaaa62c36b0e3e51d2925d24b030950162b1940503093b1e1a78ec68533396c3d0429385320a4a872c77304ee4392a61c31906160ac2a60d35108d501c6037807121fd52fe2a1854116d552f62a185411aa13a7e9028e9f064552ee43f8582a247091c1219122a97316e42d686e6a1e706840d385c70b6a43caa5bc52f065a47e2a5ac563069e52ce2c1924b030d52c615686b71da34acc76854af90fe161226bc55d09ad3c0e8e491d1041e0d9c78154ad86b21c429d9c12527664f3aa33c35d0272519a74bc339100647542948e970156520aa55c13b25a21c42911c6d12445482670292091c7d519e9968f7aa6d348243bf4d2ba6d234aa35dd4670d7552a62ef921ea93f17bc3745485a93e5214676549f8d9e527aa53c2eb03aa0a8410f54a58bd60712795c2f11e551af68f886bd0a75528e0d380210032055c16f54a18d7e0a0aa1cc139287150b61b3942ca93f1b3466f549d864e0a42a4dca4d1b995266196877ea56b185495a4f7f9ef61bec40888431efd525e1aa835d1a693dfe1398f7ea92b0bac3f9529186ba4a449c05493a43e18f43494ea78caa3a9a35dc6bb1cbd52461a28322a91f0bac16b548d846a18f42f5866ca4470cc491193cea917029c2195489a6663092a43c7150f4152163688deaa907192411c5481835209c4a3fc331023a51f69d98c24a8f748344285479861208ea360c6c1096a0a0aa0dc361067a506aa3bc35128b94dde1ae9376a8eb09fc16b547383aa0d9c7d5547183aa51be1b392169e1f0d447875317896e1b0a481c357262e1c1c09f8902a85709cca15546d86da16f42e18691267951ae3ba8281064551a62de85c30d21519e2e28023050551968e891c91e05518e193944ea62f159c98b47458e8a080aa30c3331c7d) (q (ReplayFast.packedGroup 6 0x38340e782b52556057c96641d3813a013408283b1025e230c34c92971c1a0f047138067260e38f41648a63047e13e43078e4525fa385403788c5246a173c1ed81d31c62042414f8e1108b6390227cc7770ee61a6a1e0c09d009a38c404e804d020a0ec409788c30d324a5c70682410bf6073c15a87511c8a4bf470a84e309f10906026809d1c620ec4026809d020a17ec09788c30d324a5c70681cf05924aac1208e4525fa38541e08e2700ce3aac26683c525723c5222dc3db0b1d0f0603784e320c60c8418b877304ba38f41228c950e0e321a0e7c1cf21ea08fc1228e271cf638f2164c12f11861a640268105013a0ec439a83c11c821cdc7228e310483090415a82c925d63852120c7750ee60f0c47e8e27267238f2097c04d013a0ec41208e230be204ba1e0c7750ee221c2097c7770ee21aac3538e2b025e38e2120c04d020a02741d885fb0b9e090472083c12aca189471383d70d4655cc71e43c18e6a1cdc1e08e4487f31854270872a87831dd43b887730d4638f43db82e711f9090604e8105009a0a7c718409d820a21041d882410d32230c1e083e307f21a9c41492f700b24b143bb87711e9602740ef8e6d0d923eea04ec3b104821a6446183c107c64ba439a8059020a1a8c353882925ee4b1443792cd099a1dcc296809d0e5e183c17192ff08b639aa04ec7770ee2027473886c984624c72296c7770ee61a447918fc887f304141d8824110524bdc34c88c307820f8c377886f259a133402c92c50d4e0ec429b852d0a4a14cc1fc875d0d923e6422d87648ebb1cd479483b5076204140fa877305c606cc45b872f0e6e186c355809d1d2a3e32364c70911810fe61d8810525d217343558fa3116e1c247c443c187620fe43b986a30d4e3e7c7ae83c11f310fe61d8810507f23ca436487930e111b263558f570c2219d63518f8487f3090441492f707620fe433a83eb07d23cca33ace650d563cca1fcc105053e090434c88c310524bdc412923500b20ec42fd87770ee21b241eb83f91e5e4b14353802f287a39647b384350bd608c433a46c99e961b241f486250e6a4e7a364cf2f2ae61a8c7a2424180b20ec4082824107ae0fac1f483e30d921d743c9c2f105da55da3aed297260e1d743848f2f2ae63d12384c70913411d767c28f57206a3a12384c04f06420c3ca22429f8eea1dc414f875d293d1b2698389aa84830414420810507621c2412088c725ee399402c83b10e12231c97b88c325564c1c94b85fb26ca0ad4203823f1e8a39fc36492fd1d7601bc73d8f2f259a133493c808300563a82364cf450eee1dccab78f5084833d2c02c93070bf64d9415a8407047e1a9c31287350f26077c445802f070a101c135824100b24c1c2fd9365033655443f092f7246a50f4364931891171dd43b98f5111fa3d123c9c7730d2e3f12364c7710ee61b4436686c90b56109444589010f2635f41768cf090831dd43b8829f0eae527a377c5f10eea1dc414f86ee8e1301641d893070e122104475c6ab1f092306460845b0d563972460c6ab1f0122de2f887770ee20a7c0d98fbb1cda119433a484190820ec2438c29f293d2106203823f0ee61a5a384c059260e3ca402783b1020a07d435387090c1e3edc76d8f9e8e131a9c02c93071e522104308870890833ca430d93851f6d1c267948407047e1dcc34b861a876304140fa804d034238d477d92b50e1221044758f3f071a013c79485f50c22183c7b18fb3116e3b0c1d8882911823a2c6d18870876301641d84f3f91d61c2408281f5009a38d477d80590eee0c8418b87731e7e00bc82e825b1d161a6c2fa92bca0bb03dc420487180b21ddc3b9905d1f66180c0e89365047e1a6c3088f6321c61fa643887e92aa1438e87192cca0bb1ddc3ba87730c1e23f434d82b5047e0732475c8410e1204140fa804d1c6a3bec02c8fad260e20a497b88eb1e7e3996017955091d73bec02c8fad260e20a41d8d2f7258a39941d88f92908304140fa8f7d10821a947d64841820a07d40268f7d0e124ad477d905d108201cc3089035248a3ca420f84fd0e670e04399484183ea01347b188411e523c8c4758fb2908307d47b18605009a38d402c81a10b76183c7d988b71d8623ac0278da32aa221043ef50e3899a3aae15a84f89b4701bc014802b1cca4b7475548eb9ec6181471a8f7d00b21dcc79f8419005e554447587df1b461a6495593650e0e4b3282ecefb0eee0c8418b877304b63a2c34d905d0c223d8a384c10503ea013471a8efb06420c5c1eb95711e7e55ac1f38f7d1f2655cc12e8fad048a3bec18b8773063a438c3848ec305be3ecc15d8c470cfe30eaab9c77706420c5c3b98611206a096c34d557187ae0922a22c3b11db608ea95ac10503ea1d8c7c94f238eea1dcc395872d099a0ad479143a18ee21dcc1d087b5250f166c7bc4f23a50e4b3278ac0f71c553b961c792b490831a6495590f503a221041e24e558c16080a082c1051e1a3ca472a8f1d0c4e0e8478c4105809a080c0268e1f1e2a3c441ee8ee506420c5c3b981a10bca5114314860704ba3c8c12281050cfe318aa22cee50eee0c843ba83170ee61724a22825d1e460914082867f138151163b991949e2b1ddc3ba81a1071e395478e85e5288939560268ee693573d7479c8f9f0c223ca21d0c7710ee616643da42dd9c623d741ee8f38809b) (ReplayFast.packedGroup 6 0x210455286ef11a210dc4388aa50046004c094811f214521c63bc85c10b660e3c011801b0026007c25080fd01ee29ac544866d1f4e19548c4861d20fa11fc356443788ba2104552869b0672008c00d8013003e10dc2508a6b1fce38fa21bc45d10822a9408f845d10822a941df869b0aa21da41c7838d217645dc5688801101613fc47d8abb1f0e12ac463864910ee1d7c21b84192a8e29b2420c5990e66164c94388410b363dd242fcfe71f0d21062c591f090530cec3a8c27705c220aa25ec38f072637fa22ec7330b0a12f422e869b071a22bc40191d50a523e1c05586490a2f128423544bd877e12f445785019006475429484451f0d12f6399858488bb1ccc2c283bf115e1bbc534443b819238021dfc3bf08761ccc438850115490efe1df84a10d3510ee28b845d0e661a6c2a884bd0876160c312d50b115d145e39985510ab612f42c188af1006206c1c8838d0ab61ccc2a8851f097a160c45791d51f0e19244018529015611bc280c51714d112f61df873310e2217c34d43bf88ba1ccc34d83390aa20e341df850122c50efe399838d08ba1a6c2a883bf0c4a147c21d93dd0b0510ee1c783930aba157c2b08a850ea22a5a1dfc38f0e660e348ab8f311e66117443885510ef21da41c1855923e2156c2c188ad115e200c8ea91770a52417c7c380310ba62104057864f087621dc08386b3105212f441c84b114fa243c2d583bf0f9d20a6267916d0e92458a3a8c4ff1bfd1176399887106721544414845d0a52200c40588af11f6160c2af8a8d210229f222ec0ab08ba1ccc43888290ef216cc2e2838d111623f446c86e70ea229f246cc73310e220a422e80ab111623f41c683390aa2157c2c188af23aa3e1c84088d891fb15441c68a6f151a11ac2af86490b0648c47c3488b8e6621c428b882888bb1ccc43888290d36117447e80ab0942145c39987790ab2222a47ec73310e220a429488c3900622bc2c2451786721544ab38e3f0caa145c238445d8e6615443bc85c10b6619247c3866d0f6a23e422e877310fe160c2ad85630abe47c40b6893e91170e441c6846f14de222c460d4af11f1222e19c908114d121c62cd838d1e663cc443748298e661a6c414885f95120ce42a880230036004c00f84a1278629aa414cad10ef216cc2e2838d154a1b9c3a8c6cd22d51cce34d83390aa220a443887330a021d4442f88c31115217e2a8833910521ccc28088c11549140627f85011576217c55247518eca1ccc414875111822a9454f88fd032628aa47ec80f2a0e06444a248c78aca2a22460c8290e661d4419c855124ba2afc42fc4ab23b2047c3c9c805112613123a8c4fd11811cce41485510e6610d42468765115e1e4c27f875124ba29f2399c8290aa2217c45787330f2613fc463485f89120e3440185290156475442f8f8690e31c5c244887111162a942a88733115e47547c3838d100614a405588d98c9211ac53448d78abe29f2445c489111629a2438c7170d3620a424483390aa217042dd85b30b8a0e3437788af1186231c27f879314da21c48ec48c79186154492e8ad10b02157c54647938f261602461c82909121404445925d14dd2306568925d154922de1c6838f1049222e2a9862490e3202c47d8f871142192499d8ea890df162c2c991f090bf19242358841903629a2414c38f09120e34412c091082d1e4e2af855d15091d9619c880323aa3dc4294475d892a126c532475194de12345464733a38629f236bc5510b011a6e36b8a590d361b5c52c85510e6622bc8e18a508e67122419c838d100647542948f8701563dc4324846b149d1c5e21f843d1e011c269078f868ddf200c8ea91770982417a36bca550672064c0c88a1512660d3c8ee881a8d931b1408a80e88ae71dcc2b991f08d370ce42c28693915e200c31ed1d914a918961c8838d283a11a432485fb81563c022e7c4c1074500f601e8e8e8483173c1f482412631163e07e80f9079f0f3c823452d8c7a190413044f98b5a16dc338445b8e8e18ca1fcc3370cae150c3bf43c1893612546bf43b18c7a1a4c33643a18e2e13c2164c8af23850b1e19c91f91f0d04262cc8108854f15ec3da429fa4a63c5a14ec6ab1f51090642f955083a701649bd41cf8d523ea20afc77706420c5c3b986910d2e184c12d412f8c261a6a096c7710ee61ed2084c7630e6504163ba87730c2e0b1c396409d8ee21dcc1c0859b0f75019679c8f5d07b23de2003c6d711ae236445d87f1000e02da026c04d00ca079c78881a100ca02742f586190eee1dcc084806503d60412084c6a70d461a447db409d8eee1dd41c79500809b01940f3804d1c3e01940f5809d020b079c78e409d80ca02743bb87750be20e3496381e72ad902761f1805b00ca079c7868ed52aca1aac39a83a080cb013408283b1013a386c0978ee902123bb477b80651e121d443b887730d560a9c77840659dee0a7c78283e903be231446192352556163c0328e991d6e012c9d1410987d23bdc14f8f05025a3c240ef88c5118e48d497b8108825b1dd43b9875107f10426017858f1d32012c14e812d021246ec75b412f813a0ec477b86ab1de2100c81b86a71dfd02761d88105009a027412082f10782074c711812f257238ac3848e30825f027402683b1025e230c34c83c11c4e019c9838e3d14c608fc27c860f1c8a4bf470a85fb252e)))) (q (q (ReplayFast.packedGroup 6 0xe3c1c687a9104a18ca399cf1f23e10196032809b0e6617042dd8691108229cc5498ae9091e19fc7c28f8310dd019604d873300ca16cc2e0866f071a154c1c880c308d11cce2e085b30e66128c336473380361ccc1f7d1fd07dd1cce0268321061e064c25282370cfb28541368974877f0e3c1c683bf08373ed420d43bf81360efc38b83ef0ee219f238bc01b23f91bc62b884f0877f026c1df8a610f4a19f64208a5e877f29442e085bb0f1e19fc34883bf10de3e143558fac877f0e3c0b68f83077e3da233dc6550cae25ea2ebc57109e5175601c8a4489a70d8495b42dd80722b5a0d6c5d72ad1026e1c681ad09a6026c16e81f90ba918e607990768bab44ac1ec913c8b23089402b458f844a216226ac0f9208506b61c7838d22b2026c269917b07ca06b2269c0fd013512fe1b594408773088c82842dd85ba458c1ed919685bb0f7c1ec916e836303ec8fa409b8362026c1c7838d22660f7489541b1871a0e3c04d94e707ae16cc2dd87610c65062601d81b081370f5c2dd838f071a026ca7593932041026e1c7900d013606241db8a7c8313409c2c784c107ae16cc2dd838d071e53ac8108633013640341db859109120b743a3902909aa134c544929324d222c204dc58f05ba0e341c783d70b7616cca75900d204e40842ec863301362aec54f84bb03122a142af83b90f1e0b7455d853f12221cd42c88489071a0e3ca7590211c5e0e0c3a392930f561e8c81488ad115e28c456286b10de221dc8ea832d0c721dfa0c4cacb0b8216ec54286910ba9026e2d985bb07ae0e341c794eb204218cc39a85910912409c8068e2f0b1e0b742e083930e2e10d4399902909e213dc2ad85750aee04c4348902526fa026c53e867f156d026e35886010bb212ec25f838301362454378867d152d026e1c1867f0cf64a4c486893f0b5622b48e888770312026c3f54733871a0e3ca75902107ae16cc2dd845a8e2f0f5c253458f871a400225ec57509790b761c6838f05ba163c2c883ef87220e4c1f745d58cfe40922c8c38f071a1644800900d07b240522c8c38f071a16441f083e722b116461c7838d22c60f748bd458f871e0e34a238e2c8b13158c1aa924a88570e3c1c99526877f2984528893308ea11cc99540658aa6507201cc3bf007216641c7838d00ca21bc2cd810080cb0e3c1c6859b00c90fbe2c885890a7500e61df83d70ef216ec2d9838f07de00e41f3871707b20f942c785d50856403a2eac3e507b217042d9838f01f203cc39981f703d241d48229119012a092c01a91910baa0874113866f231d1756121805f0b760e3c2e288270baa180c3f691930d321e6c3a481cd056a1cb2399c3d907ca1ccc1c787f121f11cce07980f907ca0f641c7803b0bba1ccc0fc9075208a0254111882da5424d32399c38f0fe244d22c7c3ef077e00e41f283d907ce0e3c80681ada30e07e4899403987de00e41df838f035a1ccc8bd83dd07b640548cb81f703e208f488e80f30b1e216483b473380720efc1c7838d0e6603e43e89017015614a440588fb06721d7c568908115491f461f491048e6700e41df80230036004c1c6801f154a0e5c535846b0b9f192442f45018aee06520d6c38d0b0a22bc40191d50a0245dc294905f1f0e00c405585d90c9211ac2e788650fa206b411e93d7139606cc113897a87df00e41c68733071e455c8b183bf07ae16cc1f780ab01f203bc2948fff20d2200c1f188af22ca16143af93051e4e45a21f7c38d00721ccc1c7915722c60efc1eb85bb0b660fbc7ff83e3085645921f7c38d0e6600e403e83bf105a459c43083ef100d21861c680390e6620b48b383bf00fa40f41138551184a21842c288b307df21d41f748618b8216ec2d985c51d523cec4ee43ef8d4e0fba416c3390c923e1c47c87d910fe16148ec8aa48e670e3c1c68733105a1aac8ad482d8e660e3c1c683bf105a4562399c3bf07be0f840118013071a1ccc80180f320da11d453e8129023e427a399c3bf0e6620b63af83d70a191fc62d983d70b7610aa399c3df07c20e34800916f03f244aa21bc0f9207d00e621b803915491c261a081b31ea647d2377c70922ed1a6e13b834127a10266a8488f280730efc1eb84a70072026445791d51f0e192421b80fb10060fe407e83bf07ae0e441c6846f0a3e29f44c1869b262e274c28691d51f0e1924a81934105de26bc1358a2a8d370f5c2dd85b3071e0e341c9915929d645bc1db86330e8e13c454f40998912161201cc4370912154401c8099115e235c2c14099a3aa0fe201cc4370912161445688af2472200c8ea850122ee14a482f8f87007217641d188610fe21a7c05b85d5013229f42af84848cbb06740cf87c8886f122421b84718c4a161221bc43728be12243bc85c10b7616cc011801b0026171400f89dd01f602b434d8a6b0ab22a2421184710c9219747548239268201344da91f10dde200440d46efa3a247248758f17129a15e456d44718aa211c47c3469b81fa03dc07d8489077e1de42e085bb0b660e3c2e2838d15121a6c754866f0cae2284802915d20de23dc1f1847f11a61ab234dca890b76170424483bf071e0e3441681b31e7626d434a8e970c921a0c8af88d10d5a0f8c8034437a8be122419c85c10b7616cc2e286ef115e16144ee80fb23b2202c47d8f871142192479d8ea8877f1a6c39983bf08ba) (q (ReplayFast.packedGroup 6 0x4702208c983023e470200dc97111e6286a002c7730036004c00f91f10822031c002441180360e441c6841088cf03c42e085b30cde19248ca846705ba00042b94467a32a03c422e894d072643b222ec5c10b662b6c3384393a32a1dcc078879d0f5a1e9c1c985c10b6619bc2ac81b10e650e4e0c791950f5a0b743d3854501e217042d9866f0f3a1e6c3d5809b071e0e341c985070a1a16144da84fb094222bc098846b1006501405582f702f110468fe8466836319ec4c7865914e503c68ca87730b8216ec01185c50cfa0b743f580f102da25341b8818f0d2a083c072845f0f7e0d143c48237064606cca18828281e319f40ca81b1067a083c8ca836f01e219f416e86790b8216cc1c7838d0822117420c85d5018603bc12d81eb0f4e19b470c45d58c3a0cf411d86490b0a54dc356445d81e60cf4107845c88230cf4107836f05ba1fac2dd85b30c66104453680f308bb03e43ca825a88231e9c22e41b18b8216ec34a40f1a32a19f416e87eb0b8216ec078894d031e1a5410780fb0f7e1e243c5823a81e317042dd88e10d2a46541b7867d05ba12842a289ff0afe22e43ed85d50f4e46543b9867d0e2e17042dd88e10d2a0dbc16e84a113fe151404d857f11721f6c2ea8345041e0c8c138840f082206c4064825901e208d40d48e87121652d4a3f8922921751fc4e441b1a32a1dcc2e085bb0d2a0dbc1a2820f0646083c01185c5043e06c414145d5841e15142e085b3136a19b448585d5296a00e419580c91eca096c0ea8a069217083c19e80fb0475238633e919505ba1fac286809a88bb117452f45738aaa15ca3cac0ff03d208d233ec599013518f602682368a7b0d749d34119822a02ac0ba409b8b8216ec3488ae900ca0b7404d853d129a17544da85630a8a046229ec06505ba026c574853d02f6272c2af811980ca291416e409b95d218f404d81190942235c33e411980ca18f407d80fd01ee17042dd869506de129c7d387950c7a019425385c10b761a545748119144609b44bf4795868a083c11a81eb04b5046631e80fd1f4e187403282dd0a8a2ba42448679238622b445788b3117248e440188d30fb61ab432483830f2a04621c1c335044e05e208cc06505ba157c2a2823f07060e344b8897b12160cac8e084231eca05e4018848112da02bc22281d51306046447091108f2b0d143ca4ae99bfe18f404d803915d2128452f47958c7a17042dd80fb0f2937fe032863d232a2ba42ac877300361e748fe91f095d31e9c8ca4a1580722ba2412c5610ac6257a31ec38f071a20948ca809b0c7a285401c87a714bd18f604d806505ba29446ff88af1006026c195863c9bff12542c24da385ee47626bfc6591c152b6e2ab866e954b126c70b47eb954a063c3f587a30ba91fae552894d0a7a1e8c4e587eb23852b5e1968e3e95a30cac7b24acb864e3d92562c54513b92afe401931695770cacab04aa58f5643b254fc3312ac12a364e590eb137b00e44de4a8980722b12542c7491cc129b61c7838d14da405c1ed8a6f87c63ffa536c38f071a455c3e8917c860b476408f830494d704eca0248fd87ae23f2530d4cb115d29662468582929b05b44a64a458b021fae45788030fd6470251fc57f147348cc8ec46938a7a28e4528855f06561a4c2c04a398af623f24e5c039152525a64e588f312d128c676e845e93ff157c2b1893e93bb15fc4e9d233262d26d601c8958935709cca3f498b8ac604e494d881123a21ff445681670afe047c3f8848d14f925d686d90cf20ae3f1c818494d8ee64792263d3cf272e131a47ec50d013523660b587fd10a60dda413c6f3270d11be24793e285bb0b7451c803915ae0cac4138391071a2364428880302ee05cc29e854f015629b4237866b04da262a46cc5c10b7616cc2e292af1eca0ddca2489b513fe0d244a6826d1d5203940ea92b685bb0b7456d88fd11b22b440c7894d25e64c8a47ec9b505ba2b6c0c7894d0ade3814483881511f90b763d382dc928b478ca244933864e3b2248ac36f242d222e19d888a92231b84487c3430559243613b836b24f923f68758a8891b31ec416e48d787220e3433580c3245123462fe8be8918f47dc0bb488b84ee0b841564871865a3d92437c32b255d219613b82e110c30d7c16a484185e206cc1574827823e2a923f8c11f14d11fae01c811f155d1e5690186948e731254549457d86b64e9a25ec039155d10ae1a8865288370dac7ee43bf823e50320bdc065147200e452285571436126c515809b142a147c1c7838d07260efc51f8a23084610ac2af8a31252613c445688af11621bcc40187d5097a05ec39c861d083505ee29e84bb10ee0bf40bd87891f2d12f601c8a4514560efc51f80651472155c50d849b1446157c94988af10f6108c29e838d088e1124324865901561e144b891750da23cec4e4442b807229142ab8a1b00ca28e424d8a23084628ac29e838d0aba12ac94987890f0a22b4457880310ee0bf47cb8fa11e6e05ee22284c102f50efe0328a39007229142ab8a1b093628ac29e83bf14621574255857d115e1e8c52594230846288a1dfc065147200e452285571436126c29e851f071e0e4c25e84f10856292c37989ef0ac20d5ca5d879480cb01943d783be87df0cc4a3b43bf877e16ec2d9838f071a18cc252882480cb01943b9801b07de01941df85bb0b66) (ReplayFast.packedGroup 6 0x50ec00287750eee068c0ec85c90ee648421e8c04307590ec61968e531e990a761968e5320bd077e47c87d9262d074e3ed8f64839f073c32b86551769073e6678659177d057e0268ecd1e4a0a2c74e41058bbe19ba04ec09d020a1d7c423410580aa3c6204ecf1d00ab027438b8055020a057c0e78f7c82bf041435586a71f01041608287770ee217a433741098052074a082c04d06420c3c11a88230c7903b607c823480ab1c5c084829d0d5619d4799804d047a1ddc3b8877301da38ac1f48055043a19cca49933f086a08fc7c48b9f10ba48d434c88c5080e041202ac3e9009a08f401d87770ee21dcc02a88a9086a206493783b10cda1a64462823f0bce101c7c4810583be3de43b1810481db03b402683210a6e0c3c292877108d20f42076c0ed02bd0a7638b829d0d4e1aa47be41059f1a0414778410982123e4a14ec29d1f011d763ae86830cfe322a3aecdd90d0231ca38bc7710ee61d841c087b68e17047c0ba4693800a08ec11b809f24b501c60028367041e09dc8f48ee102e20c349d4802500e250ca2eac3652661171618c830b0551170600280bb29a5156600285eb1f7112ee00792ec88830014a628e5e878310d424b83c0887b12ec2209047087a40fa220c441088a458a25dd19920a210fc8b8438f81ca06521c6cf17239643aa16ec75507fd0b4637c93da8363213ca24417b8a8a01963e38039889e03c2011d0e1115d007e072836d2491006e728858080270cac51c400580ca06c400f82dd0fd61efc16e81b10fd6007c01c8023002604a40ca894d0f0a1e242ab801b0b0a22c43fe817b0d26001407b845f0262537a002c2dd0fd6161445887d5000a398437982d114621fc2168c38f071a039407984190c3a1cfc13589b882f70b7400f87eb0b0a22bc401894d000a398429f838d144605ec50d811f23b2157c518842305fa03dc93090a70976426a00dc489003500e60d8801f14560cac01c8aaf0f4a0b740ca8545129a1e2c3c4855714fa29a48e18d7f115e22e44c188030fb605e495780ab240626ba0d8c065003e0b740d88a2b149614fc2b08581115a22bc8e488031c0a266c1688971023e53fa168c01f000a083c168892f07230db43f342d18ac21604456801f2a863c0c4f741b185ba15140d8856106a2160445688af2392200c9c582d0836315142e291c1100606c495842d1a3b629f2078c32b289d006e3ae88d70aae0e444a6801a803f03c445b819305ba063c2ac88250b0622b48e4801f05a200e450a89591c0a1c2c4de42d181e222dc0c982dd031e15644128583115a48e48e4801f000a1dc446b82d112be24e4702891d25b203243e9893e85a303c445b819305ba063c2ac88250b0622b48e491d105a2175470290eb152d0b4607888b703260b740c78559104a160c4578803115a474400f833d000a0d8496c820f0b661c2c06487dd030e4a6c98b813105ee28344f581770b820b440b080f3287d17568e489c10e2e17522acc8b703260b740c785590ac61e9c4da4559831e1e9c4da87a701e2064c16e8583115a47441b280052a8623f406488e10aea1e84393855891fb007c00292d9151923867008a88916f064c2a282dc81e3007c0c982dd0eba235c07847d38cfe4a523cec35f0b811e56170927e8ce3158470245bb86b6557a2d9c361242d15cea5d884c8ab300e450344bd822a05da00fc19305ba007c25e87eb11fa15642a2857300721e9c4c7457383260b7400f8489007215cc3d38a928ae70cd42af8a3e8ab3260c52a84a114d235fc53e44bd8326007c2ac84a10ae6295425e87b111f915ce0c982dd0a8a007c24481b10afe22bc40188ad2392476417b833512fe4e2c4c84559831e064c16e8545003e12242c288ad115e47448e488030ae615842d985bb0f3a0d7443581850de604c42ac85c185c24e1a2ddc5bb06ae0d7449445bb8a8a4e2c49f898b13e516ce0c982dd003e12241a483610e2e385a2d0c35d0e2116361c0820488bb3b8c191401f803e00e44c787a7003e26444bf819305ba007c2a2899f031e246200fc01f08ba0e42248c545280d11760c982dd0156063c4ff8545066a503c0bc439187220e34234845d08d50bce19a91d8836315842c6401f83260b7400f84910b82007c2dd85b303620bcc31941b1836216848a045c18b8216cc33881b1000a104a0d8c1b10d4e1e520d8c01f0b7616cc0d887b10c651e56002869f2345007e1c7838d003e024420c4413a34a1a8c8d0401f916e104c3ca819305ba007c0c783810192161445688af23a2200c47087a70fa615ca470c5c10b6619c40d891408fe300148cc869f23351f4e8f5879d927223cc48c479583261d7416e401f8026007c06380fe8e731f4c3bf463d864218f2399c3df07d63ff238bc6810cfe26b233ec04d046901962cc80648cf7039492a45d5a7da54943cb44918922299424b8a50892312342488a4e8b8b047c55b458d8abe2a5a2b9ca7711e62642256c4ad090115662a28c2512d1119e2b088c888230d5c70b439391864c5a04dd36927d900161c8838d232a0014244867d05ba026c1c9855729b22534234866b003702ac4ff801a872719f416e800501e300e439c409b8cfa0b743ae8004803715142c088af100605e419a849512fd0016233839301e2465404d879d000a163416e87eb0f7e155c2c288af1006006c20888f30fe2))) (q (ReplayFast.packedGroup 6 0x3d44d78329032223640b68771034a069c4fd8369250923660b68735056a0bd414d8a2b15a2214442b880310fe476c55087c715650ca646c832913920644534898904ce26ca194c97d06520d0c0d381a1129e0ac2194ca65135e03d417a89c9065226dc46c81a3034e06841b48a69132629e42a2899702a2495416f80f30de607fc30e857b137e0d344744a798652264c4d88545132f54b44cb4993915e22e440187db06ee0d3498b899293630da40d181a702a24d3a4cbc98504ce26c24bec57b11b205b453280f512fa0d1c51587b892fb236453489c9135e0b8c4cb832b06ee215c43f854514f216042af897c94f30ddc42b887f0a8a21444018a79058e16042af8a8e94f315141c149b791b22724532898d14d2099c4db4a67869e0d2c49248d991b2272448bc26d122d28b68ed89408daf158c36b49678a7e550a46cc9c9135e236417180110042069c0d0812905620c944b34a11827255824b3d449109e21448e8880323b627d494d856d14f1236607a8195139227cc1a788d912ce28444c048d993920ca41a788d900fa51244288803109e47441a788f102e602ac0bb850f0a96299c2518e0f030d28462a589c0939329944d780f50022008451d896f14fa24ac8768a35066a2a3417189c7024e047451389c92446152c18286d1100a0bfc85787111126165c5169275214e13f41f38a10951b0cd44958a8993da04e4ab08a2694fb28ec0d181a70342064451a8a7305c60da44e39317023a20143fe87d502d6059c03e813103fe0b7c30e8a778de61cfa539c545147605b44f682f5282e291c5158343148229dc43f8a7294ef151447c8f8714e622bc401838294e716042af8a1e94d3068c0d2836d1495299653289af05e227bc07a819486530c9c194896694cb29943d18a6894db03cc0ff4a6981ea51b44b14a65935e0bc40b689ef01ea0d1c51587ba94ab04e40b34a2b8ee60dc490249f3823e27ca4fdca0902f627ea4dfc9b302f626fa474c37711d21cfa4d7d4cd01ea068c0d2896301e6096c12f836f28d1258e4d7896304da26624d7c26904d625ba4a7c011004204a2430cabf120103d61bc80f482bf253c367891e81eb064c52a89af01ea1dc43b9886102be2b9423389e082bf03d44d78a550326057a430c0210022049c2da85c70ee21ba44ec8a2b023a3ac20afc0210022049c0c785b50b8e1dc437487730702057c4ef89d913ce247c2a1835d113a50144e1813110c129561c080f528b618c402a49af81ea0c3c4d78a5494bf0aac36482a894ab0c3c3b8838121e526be0088021034e068417789ae94a316d42e386ec81eb29441bf81a50032069c07a832294a30e04a664a4f948a2b744f086d11555291652289cf0d9a277a525c0e504b5291636786d3154d28fe2a88a31a7563e1a515cacd13b21b3c5694a238cd60d14a764a1b9d2e4f224cbc34b069a265a430c1a3034e218250ac34f06a2256a506c54b140f0d2c4e049ff8346069c1b481510e360b7a4dec9bd149927be4f7811f13de27ce08e89ce93df064c0c889ef0f5e273c513819113e6255449487a912b527ce555834f124527be3d787a90a9627bc4e388c713cd27be19893cf28be200c520895510a251224f5c9eb13de42841f3909893df0f741f0909a93d73f5c7ea83d91fb1272e7648a9a93934f3c51349c1866251724dec8fb0fb654ba4dcc7a9032926d60088021034e06844d7c129055126b62b1856f0ada377a4cdc48f25292646305930e9317075493f431d82de05c401287f528510c6e19d898b063a0c6c9e8498f82720d542a294048e33098438c825a863b263c4c58991063a08c478d431d86c20c742fe91e693230d8418e91e70bfa263c061898b131e08c415785e706c219b4077852c931f083c8fa498b841e0c7419d836113163b04186832293170c7402283611dc204a218ec33b0326262c18e804d05561dd43b886e70eaa3c624c5c31d009a0aac3b887730dc61ed24c1cf6d030925fe40191da92f7085ca9849718ebe080a4b6d1d321d525a625a814909e9257e391871d080d25661a8894da70223ae82580f08f8f15143e34711a80223ac3884939841e24e249fc20f249224e612d92030ab208d2463c32b118e03c2497c1152a9524a61a88923864e1544a2e491da5a2061248cd1d121d5242e8db90ea91fb0cac8ee91d8898f152c09284c68eb704ec3ad48eb91262042470c02d00b24aec9b247e9845608bc19146bf8c121afc203474f8c1218cc3a781fa8e2f18143f490ee8b7316dc17282770b7216b438b48d780e64992462c53f0b0122de2b1924a8e631adc3a18730915301242fc83b30bda1e3242ec63f014610ca002c005235d0a660028298908f001473c4825800a536a411c0051e0d1fc60028e9e8fd7001498047e7800a397a073c00501cd1f760028e9a8fa70014746478b800a3ad23c2c0051e811ce60028e5a8bef00142fb4483800a120a1e3c005078d1c660028fb88e2f00147144675800a1c6231ac0052849172600294188a9300149e64525800a4b4a239c005258d101e00285c8804b0014012412f825e41fc23a918a825f11cc23b9072813b01b431a4055825e027430e8055009a07f218bc5430ac21ce2097c09d0c3a01540268205013a04bc07e86a311d504be18b87770ee604ba1f4c54927c10c5e02a809d0c3a01341908317040a) (q (ReplayFast.packedGroup 6 0x4e72119c2e50f0906962ef8fb08347013414941a186421e2a0cbc575251625ec4af415f84fe1b0a07ac919115900861a2866b2371006600c81a5034e008419e94ed0c92000407a837901b103d607a833d29da19240d281a1046a02ac78081a503420cf411a80ab018629c42a7819702ea0454176815e81eb03d44f08331034a068419e82350156030c538854f02f2065e403887d034a068419e8235018629c405594ed0c92065c0c98ad2832f380c54740f5834a068419e8235015653b43248f00804300640d281a1004253b48e2834501ea0684a768345148206948e2819728be289a010c1a3003206940d086490466170c1838349046a02ac0108a2304d622244d245c38c9200040d281a7004203663b89490804303641a0819704d600844dd89b303be3e1a2dec649058d08ce32481a3003216f405582331e022902119c2330c9200040d281a70ee2288c1918a190692153c2e1892b03221cb451a8637154a291a2e1c1a5034e1dc41918349133205f40ca85c30f4a244a2e1c99901aa287a2dec649003206940d08235068a0d045208a3f138d068e2de8019034606940d085c3067a23a647484d28b87068453489251482170c48f880b143223ec06194831f0d249649581a5034e1dc41a294ed0c920004191836706de27b45238195113a1ebc51d491f8672170c40588fb1c7d170e2a881a5034214a461280ab23e6271a2dec0190342068c195891f069e170ca24885110ae3a5c43f89250b7a15142b18580924b06940d381a10ee20d1451194ed046a1924055800111120c8c1b78a74923f29a40d281a70342247c3b88345144653b411a89370c9202ac2a780012a2e543a48fc1a114d200844aa89491d2e154445791c31275245e1b7832291d303bc11a482d8656286a2e1c8e9289116d61958ec881b3170c2da81a5034208d406c94ec806700cc41649139256291c2b791cd27dd22262a7950e8f0f0d9c16f463793321a0452345d38656153c0bb45c78d02237a2dec02115a5065e07a89c682bf069c0d08341055103d6010832b032e293c0af89d913c2273c2a280f511f223eca9d887f0fb6279ca9688c51eca27542b189c31362247a0afc197004216f40af8ad28b7b293c19585450ba616f491182ff28b916f62a2832b155647ec3c3829b11f225041a8834b10fe2acc4fa952d13622a6a0cbc32b032e15142de8aab13c24f3c40188af0eda2b044a7945c8b7b16f44e789f32382555c40189d510a222bc43888c51386158c4ff891e8b7b517c2a289f323822704401834f069622bc4a089f50eda27fc54d419780422b4c4ec815fa8be2a82010c15f0042171c49281971226068c0d381a10b7a18dc444830705ae1c9c4a2488983422224136896a91130cac1a58f6511120a6a489c9250b8e25320cbc9250b8e25344928021032d171e4f78021136a0d0418383750f52244a010c02105e227ba010c925129a24942da80110042171c0d381a102521b9c48b82b0924b057c492894f869e0d441a5895515ca26c4501492591fa2aaa48bc34104da263492e89808ba72b744ef945f154d065e1a0863682bf24940cb81910ba61544195891711f61df40af834f1d9251744ea491786561f6c405944922ee047448f45d3834a068448b8529015647cc2e94917901623ec7c38649034a06848e285d38ba60d3c48b45d386560ddc42891d50ba63b2448b494d948a27cc07441978f52065a492cac106563b24492492f85c6262a492c19112a9244e0d181a512c651a412e48898d8a214449782ae8c6f069c0d08a5e8ba722844c245bd86a20cac2a885bc832f065c4f782f1032e27bc4da8341003116f614d921d118d065e1958197124a253c1a885bd12262b7455e856711fa24a407882c70536213c2e991c90f2e4f6c31b87050e0222222dec94f06a216f44a68ac08b7b253c1a885c70b7a1cac19581a3034e06842a889590536231c36286cf022a275415883070322528a4a7cae5128b2b84195894f10a251244a2494fa3aa3fac5594925924a2b1c5048ad1109e474472189458322256a492c35101e2213c8e48925270227e48158a80924b2af43f78a0091d3213c46cd1d12392253a446c32d28911e1e2a1832d128a2232374c9bd05fe4492194c563253503d62a18f4c80330ca44d780f50032299451d8a5105c62804553829d869623f214dd27b06ed006619486c5135e03d42da85c70e6a006437482e305360a743c38a4120be27b447791d1253615b450f478786560d3c1bb884f10a247448ea86c520be280c94d856d151d0a7614e892b148227b40c8872d0aa228d4a0b8a46853b0cac14e81910e5a1e1a14ec955053a24923c3c9fb1eca21448ea905f15a605ec572473d8dfe1cea396c16d1455006639a8329135e16d42e3801905c61bb200cc01911b21cf4533832b11fa272c4a0401981ea1cf44d783290e6a06542b888d90ee216f40d180190042171c3c387a50b32285447482e302aa1cb427a8535240a0dcc1958377109e21448e891c9100625bc4a78a2c92df476c559494fa3d64d7c9f648e986521cd452848d98e7a0ca44d780f512de0cd449587350b6a171c37682e315111cf639a83290d8a26bc07a81a3034e06840c888d912de28d453982e306d2271c98b811d100a1ff43ea816702d604c403e82df0e7a07fa46cc16d065223643c38a2a91b3) (ReplayFast.packedGroup 6 0x169e00185450b4e0bf44a145a7800615142b18581115e200c0be85a307ee06543d391d91569168e00185610a8a0e2c1c4876b24c10f5692283d500e6117a001c3f700062b6455189e107ee168c51b832b00062b643b5838b0712152c4ea45a585c20c6a2d1c3f71546047c2a583850716168c44784c48b470fdc0018ad9136e27ba001c3f700062b542d187a7146d168e1fb89c91545167e1b5871f0f4115361a7950e876312cc75741b184e6488a001c3f713b20fdc5678a87036227d42b28ab9000627f40a8831313b6517c551400387ee27cc51b85510ef216a42d380030b46167c2d2834b0a9a270413688fd0762001ca8749f587ee15443b4838b071221dc400881b1545252e072845e83630fdc4a58a8707ee27cc51b83390aa21da41c583890ada06c24f9c3f713e61eac56749f387ee27664ec8aa293df063c4a549d986720e1436691d9272e49d22a6c3f7146e2b544ec854c936f0e2c1c4876b136d27b62bb8635031927a6109821106f9254624a91c311022542227c44f10e1279e2af893c93c315ac54349d9891e2a1a4ddc55f144126c61b887271f1525461c383890abe12024a1c38b0712158c93048738b0a21cc458493181c20374012488587160e242c08885115a0bf443b490f8d8a0ffa442c38b0712006c181926090eb0b944874817824221d21fbc81703260fdc5248a29102e0e141c5811f0a96131444a880b10361e9452143f7902e0fdc0c98a13032224b4510856f070e0e2424989b090eb1b442644855a1d218ca40bc81707ee250a40bc1911376205c425c9c914f5205e195834f102e0ddc42a8875070a0e1c311849307d9205e1fb893114b6221457181910f4a254456f855115161da41c58389102e15b4425488592620fdc52d8885151524c63d489bf03220fdc4ec8931110a24f24ecc9d907ee1ebc52e8885152127662b7855113b12216249856b070e0e2444249df8a9e27024ecc32d07120e2c3b581b093ab21dc40091d8937f272455a491b869a0d3c48d49b78ade21da2a6c385071215324a1c9c914a5220e4df88e4902f0e2c1c383890ada124c42488830d3e12021fbc9b7102e0fdc0c8895d06a2250a4dbc3f703221e944ab89b70f5225424a1c8fd128526ee4e489428a9b0cb42a689ba939f272455449cb8da2131a4e4c3850716271e2a5811f0f26476a4e1c2f91f7d26fe4bf8850937b09dc7c749bb8caa4efa4dbd25d128526be24790dc902f064c1fb819112590fde4db881707ee1e944d749b787ee1e941a7881711fa2ad240bc3f70f66205c51093d30ade1dac48089990a9628a240bc8eb06ba205a475c8eb27a5221644293a493634f4c442c67f11091f5e3eb8480902f23f453d47ad902e06121fbc3f70f5a064c52147ad87ee1eb4573835d13611eb61fb87ad14860d3c4d8c8fd15590fde4db89b1136e0fda44cc84f11190fde3b4889907160e242a8833910ee2124400884f11de203c8bb91d9184a1df494d86c507ee512451443f7822a0fdc9c689e91116282a1fbc16107020e141c3913322560fdc7fc49b78ed20e2c1c487a90aa20ce44db81b10ada29ec92e8a8a936f1ea43d68a3d24ba28a24dac649244d06c643b81b0936315b42b78a94935f064c524489f8caa3e1a44cc38507162264448889f0a9626c244fc4fd113222444da8569135e227c40b9507027628a43d6938d156926d654e89b38a9626ca44cc4fd113226d428789af0a962a724dac4fd136a15b42b48a82936b22641c58389135e2a744d9888f112a21dc405876b15921eb48ed8a2e93670e141c589b1823e13124d7c38b070e04ec26c44cb86764b2a264c4c90a22132a470c2bb11c126966f68dfd28be33ba487c277121d26661c4838b1091265e193811d132747740b9498d8cbe101a1f4ca4d07d223e428a887f1189262e2aa878c931352146758de90da637e22e8c627036647140d285d104261b74203491386ce0b9c9fc48cf81ca097a304c48f274a19fc467405f8486017c0e6445b8c12116a00cc0191225250600c8940832f00640cb495f8032257a2dcc0190b7101c600c80708d27006434945c180321702220c0190881001600c80048533006414c48258032209235ec0190d79261600c8ee48fd700643f547e780321f9a073c01901cd08ce00c82328e73006439c44838032120a33ac0190ce9259600c89648c6b006431a45c9803217222a4c0190a91101e00c8406804b0064012406380c64cba4c0c571248925f63898e6080670254019496f8caa0b1a4b5c34121c925a61b680d892c7155c3c6495b837e208a4acc203008207f24aac2cf05960c8a004c05d012a00224a7c27d27e125363628ed89293003c005815a928b16542079272928305bc2a4830c927f1584787493b841e087a49bd555262d24ae24a8392924b153c1a789c0923f0d9c3ba877324921ddc107825b08e74844239491386ce083c12d81e10ee20d14489854902de50ba489c3450ee20d9c107830d250624fa486d08f02c23fe242ec367063209fc38c47e986d64c323e8c04d0fd11c2e2a5870a85a31584168479582da3e523c5c3e50fa11e1618894308d7f016498341a7834e1afa396c57712d11aee1af879486270b9448641a18626068231ec45710b918de187863c8393198c72b419b833607222e1c1a70d750c86193942a85270d547bf40118022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x493a56cc1a304692b5639386ba95a715141df4abd957a31da567c5df27d5147e28f9308959b0c640898524959309ec4fd4ac7886202a2527c703149d2b0e2ba8f4695832db4aa18d16957b31eca0b8c3a95731c9c3da4ab7842202a2527ca4f0d292ad63908406954712cc5514ab3a5b613ca557c1b314092a969818aa4955b0f2c03d4aab84762a443364aa98796076c03d4aa78296253a552ce5514bd2a8e390815e94bf080c52f81fa8d2714943494533864614cca5084f48743148428f83a0954316b48834a9d8a6a14ca54dc361041e0cf49138a910a5a19b2209c413152f1a7c35391a2904305bc41042b9857208e254ac1b31d6647d2549d0a3202a05848684a91847617ac11a4a2b93aa28aa547d46b14551b062af83328a6714cc3608322951b150c2a08c6c951713ec3a484f2951312cc3608eef080d0a46139811d05212a1e6b4881b1af9189631288c481eb03d48e14a818dc22a044884a8384ee1c6c1b382e5270e0ab4540d395253929f62ba86610cce1f744af928a94f74bbc94e4a678f36299a53cc35106962d0253ac515118929ce0788c6e909b374c6e7884d1a3129c61a8834d18f529be1a5834d187518ae08f8dba8be70704371862b0be529a62ab882494cf07244af44c78da214542634a658fce065a530c72705b5297e2f2863292d3083c4b44a5d86b2291252dc0432109294e0b792e694a312cc5154a438e26290a527c2130475245e3b9820f122d2926981911c948f157c4cd42838b5a16c42d78283253d29162b194b2948713dc730903508bd29063ee85f6947b190ca454a3b82a6052c0124a3782c2435251ac525047526f617289bc945f14849a14a2d84ee0b7a515c6690cc6101a45fc7290e4222fa514cf0b09e5289e37083fe8a0711a4281846c882b0f2431484148eab1d543b182ac94471d0c3a582ac852b013414a4a158f2e28543458c55109a30d2510d0170f1629bc8ab4a1f86b654aa50dc14f0c6a149405443e982420fa2361c4b30d85286600e84b506f928566ad884d19ed284e13e80d89417135c59142b7846a08e42ef82b694134c5c6724a058b8a4d541574a03836647d411c87831d651e1e0f18786940323f460647418da21d022d4c5a904b52206440899a93ff044495449fd8da2048470349fb8cce198420349f98da20484a4e49f78d06266a4facd7129c233ea4f9c5b1220111261cb844893df0e9c23549bb869a26ea0cdc20b0335278e2b189e28f971f2c2d549e79006471a4f1c55f16e101461d38050840308043a982ae9237246c5c549e18caa195c5fb49db86560c124ecc351069634ba4eac77525051f061a8834f171500263e088188007000c004419b8006066a3e7c0030f9d1f0600187c08b57000c2d548638006218a45dc00311751f2e00187ca8f8b000c3e249d1869e0d3458849cf8ada27261aa8139023e4cca4dfd199298e458a4ddc34b187d26de1a991de8d131a243c88601090126ce7108e8705c6232a4aecee123d2056a4abc4d719a925461768e2086670cccab3494784ee20aa4a1cc25194524f62b68dd4925b075425f80c91d95249e09886f30f3a30b2490c2e1285a22b248dcb870df62ce245ec79d2a0a1aea442c56d0d0603548758813133521ce36482aa909706cc74b4615841e51c410f86790192266a2d4c10f00ea056a2d3c2ef0635168e246868b29ed135e24a867f29ed130e24a955c8807017406583ed900647541f643f786b2125406a955a87db000c19c855122ee05e471f810300624d621eaca6111fd0e2e407890110d64e341c4c6f302621e721c3c3a728210e1630a83d480070fdc2d38003139e28f2001c003070a212c2d483858b4e000c4dd80030a8a0e2c1c492610986000c2a2838b071249842c088ad112e169c1f68a130b460e141c384d71eb63cb420484031ec23d5439b86a11ee61e6c7b544d78b4e0fb450985a307ee0e1426b8f3707e222f47bb8f910d421cdc7ce879b1f49135e2d38003070a0e2c1c383f307fa3cf439b84d71e9e138451744c38986169c1c283871f423dbc7a483f307da284a261c5a7000615141c2838b0d8a21cc2c088af1122130c51480030a8a2214439c5a70006157c51089c90006157c53d45a98006151444243f787ee168e2d185a7137e29221fbc3f7000615142d487131cc219e4439895114f521ce4e483f70b521c4c73086790b4e000c2a28951144116a643983f706e2169c001854507160e1c2d488ad115e225c4018891184a26cc4e88a29153a2b442ae84d713ee136437982e502624e1a439c8511006169c3d188730672246c8ec8a289237000c2a283890716213c3d188730ed221dc425c55f109521ce2d38a4313922ab22d4c5a700061db454e89c9145d0fde1fb88730b52251a439c3f70b4e24b400185450aba22122d4c3f7000615142d489e70b0116a61fb85a7125a0cac2d1895d0006151445788b910061f6c568892706d61c9c6128377124224bc48d43ed80060e141c38623093a21cc1f645a7800615141c583890b52169c3b492610abe0fdc0c7893c8b531e9c1fb85a3031e25722d3c3f7031e255a1fbc0030a8a158c2d385a9128616043b48303115a22bca0291d1100604c41fb8a430276309494d8ac313c628144ccc7270f3916a62d380030ac6168c2a28ae70ed2266445788e687ef0dd40be83f70329) (ReplayFast.packedGroup 6 0x1c2c6e949a98b0a22c43fe854100fa326c63385ab8cfe31c458689a90b55319e6338c84993716ec3418dd318cf047c0b54c4785ee47646424ba3988e550c58c4b9f96f2550c6904243a23e090c83c4aa98f4e004a54bc18f002529e60448aa88ba30bc42e84a598a822962151c6a9152d0a461988290852b0a8c14a44c38abe130a265c35f0995260e1a78a78925f0d9c49745b986ce16e214dc32b05350c761a78982862b0c5418e4071868201c2546c34d069630e2538c17b16d928d6a978cc110e2326a4a7c34d06a20d3c58c48b786563c3a009c94f116e004c632834d11fa369a009c495002528562a28a8692c3270466e494f8936004a48cc11d266522de3e5801290d333946ad47cb892a126c6a3457f8ac622dc2bf8139115a246468e465b91e62f8a327c655293102be2948f87016602bc327865b0f950e6e4798bd687330e6c1cc87ca907322e43ed92ae8d67040c0014685aace157c58645ab8ac615042c188af100622b48e8870b23b202cc17b8a45030a04cc00145a3984a2c7213ac2e3036649fc0ee88e08027004c876420d84f202fc0944151a9be35a2069c8f3184a2eca009c01310d2034c5cf8c6d151a31942af8583115e22e48ea87db10e230e4633852f07d231ac4de8c268027034c43484cd142a05440098a710a82157c52c88af23aa200c45692392392108c47991c123b62ebc5d68961022e53dcaa494230d12526434286b5107216aa009c01304ce30242388c00802715042af85a304ce004a0a8ca150a822e8c70b85410abe296445c87db115e475440188ad08460874266832b238253bc8ed8c25022a045c0578e050ed252647a6887110ee193c3598839041a09d434380f12a4230cc0a89255129e038451a4e0581e2325a5d1ce0b069a1504195896f1bc21584a9e4a738682279a538cba3013231e250aca1504d631e42388c70942b15042af8a59115a48e450a88b90fb622bc4018e0b1c05004e60980130afd21a643480d314e23814632855f0a8a160c45c87db14e538161a685451c3215142af8583115a22bc8e488031e2e18ac8e04a718a8221a40698e0514e2386670c856111fa374a70cc32b2a79385e63d8e158ac200e42c14e058a8221a4069855f14b222bc45c88030fb6382c7024e11a3b638366128c2a9c1715042af8a5911721f6c4374e07a3b64e946424e0581e2476c64248699c0a034c4348a6f84d609b45d148699c0a1dc4069826b06560e4c2c28c29117221a43ed8a6f06ed3816702855f01a6381c135826d1741381e3b8826b0a8a0cac1c9801b184e0d2c4348c389c0b034c5cf85410abe29644569239142a22e43ed88af1006380a640d1db1901380e56891db18792e7e13580d2950f0cac00d40d381a62a1c545ca8b1ab928d68ea8f870c923a5c2a48341037e28d2545c4711aa92a1e0698a8715152b7e2af8a59115e200c5cf4a8b8abe312c5738c56950f2a2c0698a871aa2157ca5e857f115e200c40d8d48950f52f456f855f150e15fa56fc55f0afe22b491c897d0cf22b7c064845f026215fc45887fd115e475444f94df1acd37fe6ad8d5d19cb49746aa4ca39aa2353c92e8d48973f509c47991d917b12a1e45688af2392200c78b8a869517034c15d4a1f86e202fc05c80ef13d928562bb8f4724aa19e450f42bb8af61efa069c0d30b0a22bc40182bb077f2f541798d488577034c2a28c4b0b76354c3d183931956351c3b884cd10d235246258cf506a6161445788030a8a16ec6a9855f023e0efc8ec82fb057521a61b8857702da05447a3872704ee554c3098a2c8577353c2c288b10faa1ff445692391062312c341855f19ea059c098816b08be00a40648487049a0aec38b86230e7d034e06987a310d2316462685410cfe10445458c3490d3034c3d1854110d22852545c55f0a824954064924715bd28562dd8d5e90d3034c3d185770846157c2a08a59115a22bc45891c92472200c3fe88691e2e12041da8d69023e476417e8877095247b454540d38a82034c626855f0afe22b48e49239173e316450a9255019219fc56f4b9f8aee313c626855f0a8215fc457880311e62e7445887fd115a277461184230ee205b408f870b23b2059c05582fd026221dc22f84a901ba0df479d40d381a629de2bd87bc90d31a0c5cf44e5823e32ba069c0d31ab616141c98269115e22cc4588cad17ae200c46987d509ca21a433c8a771cc121a635686491e763554055870a89cb18743118d3b012226ca069c5410abe296434188ad2472266c064845f01a6033c211848109ca04c42a0855f14b222c43fe88af100617d64798167023e2f62272c8b10ffa032422f813102ce0d142bd811b022e047c064845f026222c43fe8a250f8a21a40b4807d0192117c0a781490a920dc492a85771cee133427280ff1cc2129c52783d70bea43ba272c71d25aa139489145ab8cb616aa50fc0c915bd28562b08a1f142915ce2b08572973f31343408d5e8c8f10c4323474b8e961d8c9a44ae98cfe10424f3d1d513cd22fe19e827709963bbc2928153117e4e1a573c3392acd279e9b589e695cb04c44cc457d8d0215f2571c6950ba92ae638d8ab891c32b6c34a42418c062382017c02f04812b863418a4695bf157c94a4adda13605848654adb84263b1227dc5750f3613ea375cb5516be1bac9c5437d8f1219841be406f80de)) (q (ReplayFast.packedGroup 6 0xcf4107813d1c561dc42c087a71c2e38be18d8ee11cc6192433380011ce61b6c2a480e30e3138ae009813d0a8238a47158e2d85da0c6a715d543194d38a62b18e2a827b083c19e83610a82169471487a700320324071894101b22754138827d038615240f1823504ba06a433c947f19ba04f48e14e2b93a623fa714c5630a82160445688af2472200c612861519b5389e2b183610a82389c45688af23a24724a32880325364e34435820f184a23cc09886f31c521e744cf8bc69c5315044cf8bb69c4f158c47f4e23984a23cc5764e1f85d2088270dcc2511e62f0270cc13906aa246270bc8ad115e4744401929b184a32a2705c49b1182227a702c3390ac6559a635c49b0b092a5e52980248ae7126c2b94a45811607fa289c80305e50e866128bb484eb2314067d23305e5004e0678013152e0e846328c6f0abe12542c288ad115e47448ea82751872063c94d8b0a84eb1eac635836518ca1e9c3938ac318da4fcc2618c2717420cec13a43a1952e033c00983a1031e150c287851312a61254341890b16da1e9ca5f43a1952e033c00983a10f5636c48e188ad23a243ac52243a18026033c54b83a11c0a063c54b80cf00262dac3d38b6c9c0b38140c78b692386130c4578af523aa4fcc4258b209c0b063c5b043a186b20e844a980d5280d0e861ac83f71b5a36c436b9543280a22bc686813123aa1c9c1d04b0d892a2d8254bc0cf00262b4c63284950b0a22b48e493d3152d2b4e2a2857c8d171a2c9d34a97831e2c2a53ccc25184d29160c78b6c92a736c43d38dae917f2d846d389671a190e863ce93f31989033e24d80ce86670f241d042a7a4ba2dba083c87d20a9033e0678333020e004c0c782a68d0b48cc52c42a7962e0ce434240cf8026033c3d58333020e063c2a082a70b06229e2af856116f10a9e2a088af23aa16ec344413d915a48e452340cf854e0ccc45f81070026063c2c288af23aa04f42af80ce827b227c5bb40cf87ae161445887fd115e47544569239114e227c59f895317021a0c4cd811f15a6033c059813c914f2ddc2388b6e854f041c1538013031e0ccc0838585115e47544178ac30e4e2c343ce482f913e2aca199c8a7066615042b18583115e004c3d591d5020e20bc2a0899f1c35229e19985410ac6160c45791d5020e229c4d4c541113e3812453c013020e0ccc15385410ac6160c45791d5114e1c9c5618013161a2a5a453c7270f3a2a5a417c89f18f10cce19980130f56041c70b882e8aff150452288a713510cce2a085630b0622b48e890eb117e041c00983330afe0cec2a085630b0622bc8ea8a45114e382c4d4457f8026041c45f83330a8215fa522d5431a3d26a6aa18bc686670a9c2b185410b0622b48e88359030a04c452290eb0e4e1e7413489a9176e0ccc60449a98e4e2b0c0648365067a0e0416d82d90c2609f45278a790a9122fe4d48013020e22fc2c2818f115e475444f8b16935315042b18583115e47540098107135222fc3d58e191c37227c64b4e198a82041c45f8e191c0a15042b18583115e475444f4e198a82158c2c188ad239221ac37991d1271a04c40098107117e1e742a085630b0622bc8ea8a969a6f4c5c59148bf802626a40838585115e22fc70c91d50f56063c34448bf917e004c4d487ab020e20be41782ef0676161445785411c3234da417c5411c32550c4174e198a8216ea45fc013020e26a40c78585115e200c3d580551c32386c38d82e906be4e1c0a5815304ee0cec0c787ab048a3bac4a08549057206fc45f4e1b8b0a22bc8ea85410b762e5ca308b2e9c3326a470bc0130e361504a6b81310f3a161445691d121d6158c08387ab0b7637841998cdc9c170e044f34e05aa86311269bce052a8634da702c5411006279caa1886c973f0e4c6184689913e2e5a123c07502a9091634487c4848703cc1218247048a41922bfc585115a474487583592a8615fc64f93d91a3d2c36176833b06ca09d40a98ad504ee077434a864521ca2bae0b894d501592af604580fe95670e4c5964aa98caa19645804a978726227c61849a9802615ec28684a71351041e00987b1020d070e2a489fb047608e410985250386101a4cac393165d21b64798bd0905f0e4c65443c1956613c2083c107002615ec25383c10af614344d447c591e62c0a344c5410ac216ec1ea8aea8b572c645d7856307a904f60b3816b027a04d43e28994820f126c083453d8b923aba083c0130f622aa400985ab152e0e0407d8379020e2af42c288ad0a7a29743448c7b04420e4c13b8c288d1319fc705453d8d061a041348e04820f13342a08b9f020e2c3429e8c7a820f16144578803115a48e48e483d70a82157c2118a470902018470593d3240e4e2c3448b150dea0bdc1e2942323b205dc4368107105d382e6bf8393175e280c6194b9f8a8216ec1348b9f110a38166058393140633725cfc5bb1c092af62a08e0b157a16ec5cf4e0b8b0a22b48e485411c162e8c9e993b9160d382e2c288ad2392474478b826921d63816581839314062cba672c11f1909326e63b899f1929319e2af8a5893530e0489e45ab9552004c54b8585115e200c45691d10d2e15041c085ab0192450c4d48a5d23d6311c5224a5d961a19fc58c49a98b761a0c52e8b788b57161445788030d2e15048a189a901fe02ac63385ab0e163212633c5bb0d06) (q (ReplayFast.packedGroup 6 0x4c049844716da2d842c2855f115e035c19d84770f4e2daa23bd1d51142483457a44478126004c2b185450b0622b445791d110064a6c23b8d170726327419d85f5088e2f122fac7a7241a345223bc477051f16944018545051e1e9c5ff82f31b750a3e2d282e10676200c2bd87b5051e2b0c4cc95190fd2054c05580ad21c911de8ea839319a21e9c66788a12ab22ed2083c0130126041c58691bd113a11dc2fa8d0c88ef151423b45f58ac21514464858112423312083c013012618ec2c28545115e17d408388030e6f2bd41798b628c770d7431d8585115a47448e4938d10d604c439b889d0de61e749c58d0c8e6f4f4c37ec393198918ee6d68545133d11de1ae93a708ee501a2facb69282e2cd22e1ce391159041e2b0810709c722b42c0444d984a2c82223c2f31a1d0c066128ccc851f47545fe8bfb27e6251c5da413d915e22b4170942d10522daa083c5610b4a3c0c06bc8c91641024e24d8107027a150400980e524aa0a3c04987a301ae0cac141834b1eca215c43f85830abe23c471e8e1318110a0e0ef8d7f1469077e5e78bc70abe490a06bc0e508be04c492a836d041e287c12d91f5038e035c1908ad10a82214442b91d510fe160c2af864f19b5035e2a080d70abe2964457880323aa4c5c3278ca681af150468f8c9f03be193a049c28f027a004c049826d01ca49542c288af1172200c3ed8ad11211024e147813d020e004c072845f029204c42bb818f24aa1dcc1b6816d0a8208fc2bd820f143e4f5412d867923ea071c17a87bf0f360d1406c823524060a0c54e85c303d206d4324837d01fe286c04984a708420f5c06b83010b0a22bc45988b110f6234c3fe844d088e1ab40b480350c3e269c95f84e322721cdc89d40d782fa15042af8a59115a22bc458923910f61ff45238481089a018406b87f702d21f8c9d743019a3a0c8466c428f8602230c1474301827a004c0c781070a821e8c75186790bea157c2118a59115a22c491c883f0ffa291c240806115be039422f8131031e49541b684cd0af6083c50f825b23ea071c31d83008d83227c65b463b85821804310c16902ce01f401580ff094e0f5c8d345f58f462a2a180cd0119ee1b0464c428f820e04f400980e508be04c40c78541195238542c288af1162200c3fe85f50026161445988d3115e20ec456883f01ca117c0a48131031e49543b9836d02da08fc1078a1f14824f541a280d904b6387c33c8235240624e413881b5038e06a432486af057a286c160830105ee108437e863b0d5a09bc3108737106a0a3c4e288629c2b063c3b9836d02da2f7c1078a1f14820d1406c8cb5290208d2654c18f057525862548876892f06e4102444f8abe15846af41078936004c09e8107089e039492a89610a823852227c36d01ca4a040a7814924aa150410792490a92096c33c91f50cb6125c227465b8c264a040a4814f1951113e0729255041e0db49408149029e15248fa825b038e04c422741078936004c09e8e45031e150472b8be30cb619641ea80b5020e201a72bc013027a39142a085610b0622bc40188f30a82063c07292550ac2160c45788032a2222b48e493b917ad39161b680e52502053c0a4818f041e49242a4867923ea126c92a85411c8a0e4c65c4ca9868a484c0e14a358132347a4b0c26d17a20a746094909a3b62f2224bc56106a253dc3cb8489092e242407f87db012228d2227c54119520d2c190896119e2157c2278a5899533484654855f13a6296272ac09101fd394e4578c669c8b1584208858313a63262720c1d5043e097c10b82a10e521a4271ec655181138e61c0942c9c6b0d9c9654e31a7722d1a717c0df01c60092715c1d521e2087a714c2eb03aa02449fb413d827a43b2713c2e5268d29f644f8d5c94830d141b7820f1dc229042938001061a192405f91c50f1a17dc0e086df0fcd29061b7820f14fa4d048e280bf0382290270fc3931931386e5bb809915ed382e4798be323b6304a575cb37282e2dfa436cc2511e62efa09ec13d0f56382c009886d15d61ec45cb4aeb90da2ace2b087b1110223fc2d388af157e2cb2436c7ab10da158c3d8854107aa23fc61088af0b4e200c6128cf090db1ec42b1836110da4744a32929b0632083c70f8aea90db158c45688fe8ae722b445791d110064a6c436413d9c16004c09e85731566386c5808e238936230e46188f2956715cc1b0833d041e2acc3b8849b0f4e38bc4ca4ab3893638b45594e1b8f4e1f1424d88c28ae715042b08e230ae62c6c70d941707aa2bba58dc7710ac20d842a0833d041e389ca0b88c91c5e2c6a713c541167a126c208867f16e915ce2a08b3f0ae62e4a711c5610a820cfc2c088ad115e472440188f31c4624bc379920715ed386e1ea8afe91030f54580433f86c2150419e820f0b4a0cfc00c80c901c6250406c89d504fa070c0f185b30cf223242c0888116450cfe4648b2c8023054c0a58010827b158c70580130a82389c09e833f1c36550c2c088af10061e9c4364e1b8ac61504aa18aeb87aa2f3a19fc5630a822bac3b8833f0f4e160445788031c3609dc1708e29099605c4a6a80ad02a64f7a714c2e104ee085410b87f3125e054c0a58729002300440124aeb8ac615047148581115e200c4798c21177e1dcc561899915aa0cec13b82e100ea09445758954827b158c00983610a82) (ReplayFast.packedGroup 6 0x47a233ec5410aba160445691d12a0e2654457880304ee0d0419581790156248433e8277123e325a33ec341041e19f43ca4995869a2a1a490c277172e247e171882a887709dc23b8b8b0876322c3ca80e5123d10ee1a683bd91fa379a1ddc27706d205b406c821106823bbc21d40af8a822484504855d0b0222b445791d11006541c50d83bb01ca00642a08a090aba160445780af091a1d946f043bb984a2cba057c9210a8215742c088af1006286c45691d12a0e265400f86790a8215742c088b90fb622bc8ea8803115a48e41958c2523820ddc4f28cf119ba045c1818423090249841de83bb095e02ba50dd317186528262a08ce9184a200c4578c671bb124862a0834d1242249e2ae8a8692432704674487b8c9e2eb243ac31906160ab2432cad1187d019603281508f8b29644628dca8d13135c5db40658a820192310c4d719b5170e37088748b77131417e8e1c8a471c1c2914439887213122d9c1e30b6516ae11d8239063208440da84ad8fd60b62122d0fb115908ce61f929b16210546009857b04660914a0a8d71032a1db424d83d5115e22c45628be323aa1ff465c889f1afa12b4681813f02a104660d98a9502320aba2b9c11f1ad112b63b8834102da0da413b8e471dde084453b843b85ca1b8477593950cea1fac9c34245802615040c7950d0b0222bc4018245087612b471685730f8912b64578803184a385c597443b831e05642a0950d0b76160445791d51746187c34487b11746187c5a0813f0e5e188437f8381219109162a0950d0b7616044578803184a23cc8ea8245047e227c490833f0f8a29ac17b91d918250cfe2a08581115a474400c843b067d09162a0950d0b7616044578803093612b42d5861f048912b62a0950d0b7616044578803095a2c646238a6a895b0cf42a0849b2a1a160445791d50c3e265434482e1095a12ec94e8aae895b1ec413b82e106be12b22ddd50d0a822e2c47f83d5115a22bc60b91d11006475494d8c25113e34bc6748df706be169417082770f62322c1ac9405026212b643282d90c2e1cac36f8be884671504009857b0ac2170c0ca887b0b0222b445791c924721fbc119849b095a33da119c3690a8215842c088af23aa200c4569239239205b44798c250b76039424d84ad113e2f5c92480190cf232dc45282331af116ee2a085610b0222bc45692392392126c2dd84ad189921ee2b08541093623fc2dd83d5115e31445ed91d506da039444f92491ade19e400c841119f5170e2b08541031e170c37e8581115a22bc8e4880323aa1fbc43d88f3093616ec44f8aef160e2cfc5598b1a90f715042b08581115e475440188ad2472472437e88f3093612b444f887b067e2bda43dc5410ac2160445791d50dfa22b48e48803113e126c2dd8b170f622c549c08da3161d170e0c7856110f6063c2b08541124e23fc1ea88af0b862bec40185a510ad249e2b08541093623fc2dd88ad115e2c448e88803251a4e34612892692a73a044ae44ad8ed6108c33f84ad240d24866788c970b4a3082461c541118604e424d858890f7150443d877912422ce424d85bb282e2c445598b86924315042c088ad23920d74aa1940727da032433c849b0b760f5461f92d9179521ee2a08581115e4754461954310f5230e5738d2c917f2b14616487b913e2e22430c89f167d215e6128b26906b538437c8cfe8fef1fbc583908716791f8e2468d568f13123469b46fd86ba29aa310c62117291b5e2ae863b8abe3762310cc951bea187e1ac8a6a827b2d2c5c4813d164d111e17089e68593200c5048d6d1be604f61708a7281af19fc46f409386960d3c59a4061869e39d201cd4bd2a8633d2009c013027a039492a80d700c2024c01c82c90f46111a164c0e524aa0b2430f8545238622e413687db17fa21c45e242c98a8a0db40729281029e05240989255041e152412d81c723ea188498b832110060b246864621999e327466293bd10e100e606b85450126158401c88c509ae369a30fc26d17e511de19585450ac60d3c00d4301a466470a06bc0610026024c06b861f0f46354c23b8b4506da039492a92810292053c180827488ef1e8c23b8d528c3f035c0498d510f9611c46a445f5984a32aa23bc545133e351a13acd5317aa35242b08274888f345c1a588fd1b750c0667a83570ac2083c92485490cf247d43cb8861195501862a280130126035c09e80e524aa0184180832b088e215c43f91c31a1a0d2c47e80932386369a223cf6504da2f12180c36d250204c45ea83352ac23522030c013012604f4223877106da0394940814f029204c492a857702da15ec266820f068a49242a4825b24062a4411a86790c2647d43248789151207a429d80ff084212242a28585115a22bc45988b12472200c46987fd06021bf4356855f0902121430f80610c41111e2bd80d70f7d0a3e5388b44827b43b406bc18f0126035c3d5813d16da1eac2a2828f238636c2147c563115a22bc8e8880325364c5c68b8cd10f620ba419d82771056372209ec0d70a8a004c049828f161a2d848e1867f115e10444018b35089a1ec409e428f81ae15140098093133e22fc3d882e91b5e50b4a0d88ef11422fca083c6d724620fe206bc10701ae024c58685452a860a3c24a8d0c851f46f40498545161a158c2c088af23aa004c24a895323f60a3c66240d7820e)))) (q (q (ReplayFast.packedGroup 6 0x3d945b8861516710ef633e834d06960d3c3ca8585115e200c1de89430abe22fc07280188f2b278c4648b268cfb0caca9a415181a601942a0801302a215742c088af100619f43ca87e3041e53bc41cc0ab23e91f8e2a0855d0b0222bc4488803115a16ec3e2c26b19051e562a0855d0b0222b48e895070f8a1e5424d87e3105f039449d47e384d62e7a33ec55d0cf918ee31d80d28f970d04723479591721f6c4578803065630947b28ca68e630d34a97464f867e034a2d1c34d0a82249a19fc37521d905463b985410b4605b41b8833f041e039422f825b00ea25740a888af18ce375c1de920f0c9d05462a0880323aa193c0a8433f8e62157c19f8a588e6309ac639433f915e4754135833e8b47278c2d1867d865a559a31dc3750575168e23b8b888aff11dc5884283827e26da09ec2e12475034e09e801301a60a0c2a0855d0b0222bc40188f30a8215742c088af1122200c45685bb17b10a0e5ed87e311e5034e0c7806501a604f42bf87a705050b261b2892c850701942ae828315ce2202141c5410aba160445791d5115a47445358e4305ee168c31d82c9091a0a0a31dc5410aba160445691d106ca0b8449645a38a8229ac17b861f0aba160445788032ace23cc5d6457f827a01943d3801313c623fc4578803060623cc7028c14860723cc57d40d3827a15040098303031e18ec2ae8581115e200c0694303827a004c18185410aba16044578891100622b447985bb184a2ee21eac86d184a073c7c3430393c60c0c6bf88c917750c0e1ea8c02859315fc70d4233980602646eb413d827a08cc18180650a82004c876867d0f460b242ae8581115a22bc91c91d50f2a04fc398837102da1dcc2d1820f01ca254a2d1c341119606cc17885a28f2b227c680473188be032407b87cb14fa43445238679150919f603290ed06e205b43b980130cfa1b0610780e512a6117a33ec01300ca43b42bc83710682150415d867d0aba160445688b124721ff40d9879502d2059c03e8115136643a43988adb0b921b04860473186e215e48748e610e624d2c73e81a705611e56098813f08be30d406489f719ed19f6628849b0b0a22b445892390ffa19f422f813102ce047c6b046c195920ac233ec0c915c2355a164c2c91add168e7e181fa8607063c71680650f4e0c0c2a0855d0b0222bc8ea879510c204fc009815911621ff424d838102d24314861807d128a3882181c18f00ca004c3d383031712126c2388b7a846704f403280130466150431d867d0aba083c1b78581115e200c8ea882f2a86168c0b680e508be096c360807526e6036233ec5410c7615742c088af1006475436087a30a8215742c088af100620bc09f88b10faa1ff433e88cb05ea05a403e9317196a1bfc773873e905f4c5c64c4233827a08cc41780650f4e063c2a0855d0b0222bc40188ad23a21f145358e0105ee032454d80ab02f120be009818f13c6150447f88ad115e474440189432536215a119c13d00ca1e9c00982330f2a063c3e2c5410aba160445791d5105d1e562a0855d0b0222bc8ea861f135108ce0c7854113c608cc3e243038ac6230a119c8ad115e47444018233077a43ac42b413d80ca1dcc2bd830304ee04f42d28795032904f609e830300ca004c43c8277068201941b58921107215042ae8581115e224440188ad0b762d2430f8c4e924315042ae8581115e22b413b83410366224440185bb1ace247e8ea88031d2121e613b834106d60b246b790ed107305b439dceef05c62fa42e4872503ba49fa164c49b08e2358209ec303027a0b8403287a7031e0b242a0855d0b0222bc4488803115a0d044f385bb17010b262a0855d0b0222bc53582f710060b8413b834102ee04549e8413d86060b8403287ab0f4e063c63582850a82004c45791d5067e0b24a6b813c8593004c032836b02624e1c37988af11621f54401854105921cec3628118867f227c64443038606004c19f863b0a8215742c088af100622b48e888390192039470085a29073475440180190d811f8e4018e531aad0cfe181806500261f8c0c780650aba20e43bc833e907315042ae8581115e475445691d1041e0cf41b5882f1c02032412d8a9b03c215244a0827d122d20be24d882e8fc71f8c0c789e28fc7150447f88af10060ef42468ae707261e9c673478981de117a181c06500260c0c3f187888d834c5c36047e3860615042ae8581115a22bc0c7889110061f8c65785bb89564764385811f0b751f8e2a0855d10f11e260c7863b99621f8c1c943038a8218ec181867d8aba160445887fd115e200c2d1861f2896047461143038a8215742c088af10060c0c3c485410aba160445791d50f4e20ba181c5410aba160445887fd2896187c33e85410c3e15742c08a6b060622bc401842324c212ac706467d823a30a231dc63b13c623fa31dc8ad115e4744401863b262e2c9a31dc5410c7612341de463b8ac6150445f90eb077b309466a4151984a339a057c27705c606cc15492c117d101960328151002602bc1de85410aba1604457880306ea382a21dc55d08750ef660b863b11e6200c45788c51bcd02be2a080af077a15742c088af10060cac8ec8a87069634a221dc8390b010ef64ec83bc815f1504057843b0aba160445688af23a2200ca8389950cfa1dc413b832b02f24764055891f0f2a321248fcb19061a) (q (ReplayFast.packedGroup 6 0x51403288710a523e1c05586491e760eea01cc06500e200ac04985452a5a22b48e888b90fb600e445791d51006157468a8cf529320514038802300ca004c1ea403980720e8416491bf10e22cd2049c02b00cf01c403280131a22352c1a588fd1b6500ae01587ab004500ae038806500260a3c1de8093027e1514a9688b90fb622c43ea87fd115e47544568897107e15740b3816900560efc39e849b0dfe354450b84dd0e7e0b047c386c70d96019a1dfc3bf1a9d024e03280710a8a0a3c0098023028a0ef4049952d115e4754401855d1a2a33d4a4c83d5942a2a341c186c11789024ea9688ad23a215741648039065a024c00d43bd9a22352c1a583bd14290a3e0c7854500260194038828f2a5a22c43ea87fd115e475440188ad112e20fc2ae83a107aa550c49a8b6b16d20ce48bb877d1f0e1bfc08d86c70d960b0426e873f02d2019e302806707c6020c3f0864b10c50f562a2952d115e47544018d15166a3e1c30f85290c9230e40559227020e2f12147cd112a860a3a0a2c07100ca004c0a2818f07de157449b83d487df34442a28cc9140e352a1eacc9d19560efe1a58a14874304fc09d8b34807300e45a242758a865262038c02300ca004c038827507420f543b688af10060efc8ed826d0e762fd21dfc8af10061e9c39d83be87ab1e9c0b68d4b06d609b430a8bf6874301c413a8065002608cc2a283d50aba54b445788030bea3094195801b069a309c136882f07410f5666488c9077b157c6d44389823a047c663427580e215ec0ca82338f4e008a0a2c54500ca004c0a2952d115e200c2268c2514d60bdc8ec8cc6828b2d942b18233199101c62a2801300ca008c13a81452a5a22e43ed877307120ef46a8832b05c64abc1368c6d00e22ff21dec8af23aa15ec42583bb077a1cd43df43bd915e47547c388030a52089c5fd826b0e2a24bc5d043bb87f22f521c4c3890a8a004c032802304ea0514a9688af100630948ea8cab199e52640e7826b105e29e21c4c27521d90b265b595071aa105162a28dbf1a9611dc5b2814519920b246de833f17ee130c6d4433f8e2a398420d861304ee05b41b587732aa50b266df925d1b65051698b8803115e051213ac18f0a8a004c0328275067e09dc170833b2a5a22bc45691d10aba008c032882b16d6187c1648c6c867f1514009806504ea54b445791d510061134535861f05ee29e46128179199e02ac1fc877f136a0e8213acdbf04ea0a3e0c78b6484eb158c1de423387124c5a0a2d1c31b51008e0328023002637040a28d530a8a1db419588af100618ac0bb414580ca008c0a28545031e2b020a2c02300ca004c6e085450eda22bc4018891184a334417082771b7618ac179940117fe1b145f44023828a008c03280130466091467a80650a8a135c68642458ac20d5c38383d50a22194a011c245067e0514147806500460da41f7834304ee0b941dd82750a8a2a04413842a87df01942a2952d115a22bc45c91c910061f6c2fa946306a24e2c662402387de170c08a85450dfa54b40118b4487df151437e8b4507de2c8219fc14500ca1514a9688ad115e4724401833f0df20b449038d46867f353c8ed8db6848b051403280130467352c2a284d71b5105160c78065002608cc19f80650ac20914288853f028a0f5459a4145828a343a122c6fd2a5a091459a433f8ac22d94688929b23a222b419f4233851e019411985450dfa54b445688af2392200c338844d1616169439b423380ca1584009854516ca08cc3d88dbc851f15140098065051e1504a9688ad23921fbc45791d51006168c31d85bb0a4633d231dcd5123b636e22ddd1d5100605b433883f90a4617d46258bd504ee47a41a0804d123d168e0c7828e8a8336fc2b0818f1a960d44a9f86a9058d148e1a894990d3e4e9a147c54500ca148c37e952d16d622b445791c9100647543f78671089a228459a8b0b15ea169414745238ac2019400983bd1b7d10ee2b088011006202c8e488af11f64fb49f2858287ab1fbc09f8522877b18946d94389900622bc19fc8c51b650c0e172894684670d74a0b88c90ca6501468883891991077e08e92c282a304fc09d8b3081a70b8c87f406581a605440ef801300ca08cc3b688af100622e43ed886f06563d948ed8541184a23cc19f8ba5121201940a88bb901ca0b8c25f423388ee08cc711830306e205b4195854118062e9c2af8a5901ca006c46488af08be0d2c5dd880317960d0c3c285d326220b8c497811525661ce2181c32b0a820d341339421180508ce1818b7113c61a120efc63b02a2034c0328013046615043b688af10060cac45c87db1eca23cc8ea843b077a0f540ef887b091b075420d443b900623cc246876518110ef62a0843a846708cc2af8a59115e200c479832b2ace30520a8c01300ca034c0a883bd0b46193c2dd855d0d8215042c088af100622e43ed8e030e770dc40b68615868a185233ec3710b52117a2ddc0650c9e150400980d302a20ef42ae858111721f6c2d188af1122200c456832b0b763094a778f65015619f4650820f06e205b41a289d524063c844fd467d8a8216042bfc8af1006384224dc34b13863d921dec49b0a820ef4135857f02da0dc4360858511721f6c33e46c186e205b43b986c08cfb0d14432861584ee1cea2bfc9e30afe23fc45688b924721f6c4f1832b08ee) (ReplayFast.packedGroup 6 0x196c12d419f84e605cc107834506de3564612947f046620040d48d6b287208d450f8b4c826b002409a87a3010251341058173001204d43d18081033e51341078195072203941b6825b038e196c1b6832706ee0c84427813f0c7a47249dc8dd4833f51340cf4135826a1ef20cfcca513be344a09ac009010204d41a5819f041723f466f419f80120dbc0b9820f032a039422f825b0262071c190413582e6083c1a28ca51a26153c4ef82ff1d1251fc0b680e512d206a433e8a1f046902060b9838f00310026267819f19fa35341c58c530f4635dc65982730d02240c6b5876b0a9e0474198835302e651fc0bb8801100a1a1c41e820b0522176c00484ff02561a5c85640099466087469f8d6306620c1454f808100fe04d400492a68717067c2678cfd1ae60e2c65944cf833e3a0c293441b8122080a0cfc19f08361a346298cb31a9a2d342a7811d0d020d6c3b594f51002472491c8d590ad6108c247899b09021e6443b80c9099e49546b5468d833e0d44293c26b0a4d1596a2a938a8a4f1cec634441b833e149c6a68c5306ba106c6ac45278ade51641358f0f064e30ba0cfc19f0a4e1e8c1358c908a4f1e8c6bb44c79922377c4428dc6833f067c2938d771ae6314c6598d4d1ab22d34341854f184a200491c85651ad649540648d63098e266a2b2c54f184a200491c856500563b5c4cd45278e32149c1358c688a4f09ac61789df05fe1a320cfc527069e067c39b873b93be30ba39bc9250e6d067e0be8dab1996067c6344737910a335a38cc26b19191a369118c7e8ce3332c20d8cd68ca726b494d463d826204fc9408df08bef037ca0f41b19a6a06c46f645bb94a61702119c13f04650cbe0488d3e82e717dc0b9832f031e2f72197c173031e0cba2d2c3352ac10cbe2fb863d1aee0cd41978cfd1ab2358c8ec925327710cbe0b985bb0bee0cbc31e83430ee2391c10b85a51a9a155c36486650d1a1ef231ec5f702e60cd42dd80e50c790cbe0b9818f02e617dc659832f0b7603941b687a31aee194c67e82731ab219fc4818d6b250204c454f8d628ca705cc19785bb0f461b4a197c5f7196605cc2dd87bd01ca0cbc31ec45f026255846b14233823a3ae437f8565005608cc3fc45bb8bee09a4629438b8362358a0b9c5f728a205cc5ee8afd0f6230742fb8bdd26424bcc2dd8ba882e751440b98b9107162cec5b9865327710e2e0b9945117220e2c31e892f0de62dcc903865396fa144c480463d832a1ec40b98b8d28a22e445b9867f165218f417f922316f918f65c88b730ad62ca43cb890110064f3c5be438b82e609a45894173832a1ec4a288173292e0e2c31e8d311ef62054483938b1bb518f644e8d1b27a6240440182f31a490e2ea2881731a6a04e419a95611bd905ce0ca838b25e606540b9838b28a237b417082f31002474444b89ad04ee24bc3f986f3026247bc0c18df1019239021c5c19502e618f41c5880305e6194a31ed4510ce105ce0ca94510c7a4bcc67787b11bf605cc6f88ded135a0bcc911880105fe47440c380c905ce3902383c11d212518f60ca94510ce20e04095863d023a1a5ca2c90928ce309a4648428d8aae24bc171864f0ce253f20b9c11d065e04eca55816705fe1fec401883b02e6088c14645278a4e353236cc4a11ca91b4e07281d5043e529c467821724311b2e10d855708be39a407780f70cbe11b2364d5390f7919c61b786e50ce1167e9a9859e8d1b19d44974197832e197c3328a6512be1b7c1d841978aae53f47248a690dca1a3c0cb46718dbe19c43f3927f12f6078c2e446858ad224f2338c79b12f61ce2329c26918fd193e32f86650e7118f61348c2e8c57199453445f784da17dc60e83510c5518ee5898e35165117de2fb826d15fa0cac31d8ba901ca117c0989561181d18ee1a6862b91fa303a2fbc375251117d61b38e2a833f0c9c4b6819e86230c442e6c31904f61c622ddc38d180916961648d588a4f314c4428d58816715bc19583510ed603c478788510cfe19742b7832b0a9e0d44078950f063a231c42780b302064744001818683830d14107823724060dbc3b98ee1038217dc347868d0fba149c41245a386d6521a2a3c0d513ed1506107836f068a006407780e30fea480c54889d513f61f9c0f189148a470ce436993cf241e1e02288c1c110e64aca26ec95f0761067ea248377069a2c4a0cec19d033e1a1a257c67f0135122e211867f135d11be2b293fe889b126431186ac88931a0404d442b8a8e108c245844888371a04211848f01aa43721f7c56f0ed625844bb43e3a8f622321ead39502190efe0d991f5152a1b242e2409381260f321dec1e504bd0eee306825e8593153c32c80b511e61e7c237428f8b3644fa053c63d014e03fa0efc63d01fd05a61a286670bc21e32049c8d70125051610783671425024e308930304bd01c620f860b082d019e00580ea8057077c61240238056008c3d1807100ce024c0158779028a0a140328168846714448f04169827e15743b688ad116222e444b87fd0faa1f6c5688d4f0dfe1cf48f78eb909ba1cfc26d81690236016c2e683e3095e020c36c88db0fc901c6033809300e2019467a832b0eda22bc40191d91a1d019e0338093846600aa01cc8af05ee4ed2015c0930a8a00ac032952d11721f6c01c828f15a23542147d52d11721f6c45791d51006))) (q (ReplayFast.packedGroup 6 0x5b419783430aae08242af8581115a22bc41f88971006059c134802907162f7a0b3cbc305e633e2014c55f0b0222c43fe88af1122200c456923910620d4c1348bd9092a1a0c08f91d90e1605ac0b382fb005204c422f80c9090a121c126851b0e2e0f742624209831e15141b8877302da33dc6aa8bd706a60bcc10483351002200cab088af02621604365851908b90cbe2a29427065e35746b38a3923850cbe434855f04d218945ec42019472231201fc18f0f4600fc4de8200807f063c3d1803f040308042ae85452a5a22bc40191d5065e359c1798be0865f18941fc8bd8840309a45ed403f8f46232c011897d03620cbc178803f08be290c0798970807f0bc44be814f029217041cf803f1e56080407e808b2981080617887130af208041248f0b04061d7c278420185e2080201fd29d007e06e40fd444d827e1bfc26d4391827e1bfc8f088ac871f0c04179438b86a61bfc09f8fbf09b609c42548e92870706cc17887a303fa05144bc85d0866720d44fa42d18d06357a119c17904660ccc011855f0a8a15ec0c78581115a22bc8e488031e2e35a417982d117c50cce119817906650dde29b9298866715140c7833306b61a2a1b4c2f318410cce2af8d7d0c4a35a2119c17915a608ca13acc07282e2f1a119c18f1abd05eeaab8c1282f305e40bd8545185215fc8e1421b98621894615417b869a15141959421069a05e447e8cd282f309ac1bb817900450536070814c82f31514195836902f608cc22688af1172200c3ed817915a202ac1998557068615e43b9816d043609b45cd423386d2151422688af100647548e0823304ea14bc1c1884b174908ce08f8c8282f70da4119817b19150da61c782dd06d20d8c1c8897f07150e461368ba486d30e3c16e839106d214bc8ea838a86d30e3c16e832b187a0da46384391871e0b741958c4518f20da61a58368871f0dd439a8a7686ef09ac1c783770722321c3b688af100632021c8c7a3089a22bc40191c11c9a0e4419f811f1906130c5d2439189721db41c888ae897326ec47e8c7c889b15142c0876d0abe31ca1bbc377115a22bc8e488032382381c72643919172200c3ed839123810e3e135838f05ba15141c58803238239342af858111721f6c1c8c11f15a230f21c5c54510a222bc8e1838a871f0e3c2a289bd192a135c63b438f86565484728837687172b4461d43778a8a1f1c2c0855f18f5086e872859f0d96086c0a3c14709710da62af854500350d8e06183338cd63cea197c97d0e26128427f872d060a117c0a785c108d60e9c31a842f2546086423683330d290c1625080e1126217044f742dd85c626c2168c5570cd61b2215fc21125450a4e49880ff1f820632148cc210c4a304a119c76d115a22bc8e4880305a233948e0420d84da2eda087c1d506ce0bac38a94c5294e4ff49fd948f0fce037c071810f0c5a2564012420b86b24dfa0d8c7030b5a487a0cfc185030e05ce066805d07d9051673087470f7d044ea8e901480cf00340334087811a021c012400982e60024335811301863cea089c113031e05cc0048113068a030c33592030f4e40b434b838102561c1c66b8c2f16520e34677411382e600241ff80c30cd6044c1a29203028a0b743ab8697205a45220a2c7bd022705cc00480c30cd63cec0b983450012030c1ff866b240606543d18081847217bca0986ed149e1adc730400982e60d143b88009033e05b4040820f072203941b686db1272096c77081d70a9102060cf818f010103660898931031902060b980090366020437082f11d660512040c173033e00240d880d904160d4c10687bd0af20d8c0d9816d068a020479d85fd017e3bbc11982b10b9243a407c89b284674a743c440818f060202106cd7311fa37a2105cc5318fe3a0c47e408182e600240d9834506a6082c6b18db515a2222442880ab10060202105c1730cce198432480090366067c08f88fd1a9a082c0b395610ff21ffc17c883f11a63efc15f8d6b0de6137473089fb0cf2558c226832e841705cc3338661033e15e40048131027e117c6b580f309ba26cc87489fa81b333f474180d8836305b41b486150f79067e0b98195001204d61a281b305da280c50280bf026a0bb450181b317d24d9c36f86e50426101c07c9155279505168fa82f1108208345f4413584f204a206cc8fd1a4902068fa85d306323eba004c009031e1ec400480d9010232946758b29113a1e9c677408181020364004813506c205cc107819f028a09cc0d88dc3171a153ca1c93ba83630d5c1498b6716e6153c2b241459a262cec2a7946527750366004813506c205cc107823f068a1dc400c854101c625040a289d50386078c06c863b1f5633ba06cc173001204d42a08361041e0064071894101b209c41a281450a9208d40d4820b13aa070c0f18fab03622d9a105cdc70363153ca3f419f836237ea09ac009031e020409a8c2f19de2ca49058670826b020409a8dc718d22d9c1c68daa826b02042a78c251002472409a8b131722482c7a141358102153c09a8081098d04d66128801239240b49f640818f4e00260b98009041e04d46598d4d0a9e02043d18d77033e006467e827304160e441b6867904b6240c32d8d6a84172d34a448f7a833f03240728b4d291247aa040cd73196605cc107808119fa067c6bb8195286e0e44072836d1ad6) (q (ReplayFast.packedGroup 6 0x46aa132c18b0026133414280af0af6063c3df87bd051a0db4224894904c9117637286df0b921f9c98d426586864a7475e8264837306e49c785c488a30c6413d87e704b911360ec86290405112618c85a88027063c00944478fce3982208c8b10ffa537a14bc29729f909d64578803115a472442684470a7e0bcc13a438b81ca0db40f288cf0607096c90992110c22068215dc0e506da05b41078341003e030c36d89388533083c1a08efc8027004c15d415f9d66096a009c0230af61ef40098285015e15ec283830302be09962ab94fd1c921b9436f85c90fce10420afc0e508be00fc36083430af20db43c186650cbe0e2c0af868f21d2398414c86171292099418c844882bf0d0c3c186650cbe0e2c072845f007e1b042ab84070c6609ec22480c11292193c0af853101fe010c234444982624a749a882b1055a07cca8f8d910b4a2faa1c5c38b0d1e10467308617119d0e2e072845f007e101c1c5827b06d100fe03b803e8717030455e4369a53a0ac415681f503e61072181c57b0a0e0a1405786c101ca117c24480fd0942161404988af100605e42bc85570ee20db40b682dd29fa392446a85c921d21144a7442dd8cca116442a94e882f336441798bea80270a14057857b0026065c3de40d5842a4a8a057c0d502f2019401480af0f620b7430f85430a7e1eac18142dd82f200a403280d5015e1ec41b482dc86a72cfc1228b9685bb0b741a9857d2aae2e0a1b4c7ab015f0da419d80af071609dc17084110a8653c4a964411815e008c2a2952d06a6104445688af2392200c448908717060bcc8eb890f160510462be8b9487170e2c5c18245166d0e2e2ae876d095622b48e488970fee2e542268b40815f0cec05785432a5a22bc3a884cd0af6141c0ac9557166e04fc1c090c4815f0cec1c587a705ba2e04a9688af112202bc16e952d115e200c1c8cb8105e62c021c5c55d0f4e0b745c98b81167e54b4255839086d3151430f40d580ca00a40bc80d507160da42a280f51bae29fc02e438b86d21e9c2a282210afa37621c2d5431a5d0da60118369171209a41c58afa86d315142be87a7171504661b48dee81ab05e408c80d500c904d62b185450b0222bc40195431a4e0bcc5e740d5870a035409a438f887605da06ac54306b2158ca03858101aa22bc4148410826b11241c780d5026a1172224c38f01aa112222ecad31bc111262b185450b0222b445791c910064fbc223cdd305e6302a1c7c35909210e161c2838f01aa150c1ac940502622664208d54313e201721c7c38506b2150ca0343858f4e0d642a2940701aa5014aa181311332347a1b1c6830d022de208cc17900ca00a408c87ab0f620d8c16e857d0707004c5c1881b023e1894238880510161454244889311f613141fc8f87072a2c0c324933a86c70b741a9411982f2019401483630a8a0e141b18383002604641c78b7f101218921c7d25d15f20e2e06182ed077d04662a28b0116ee030c8e188af10060bb479d81190cd2198ca5c923715c50e0e1b18382870b0d4c2be9528870715141bbc0cf16ee0a9c5ba40cf8986470c0678b8086c70d8c3d385450afa04d458143638f4e229c2a283350afa160451c8b8286a715f45cb432fa0b20f02181cdd1071a37ba17dc2f317ad0b762a1853f170108ce32b83370891032e335954480bb15141ac8563280a501c2c0805d019622bc8ea88a107d9088687584952815086e24a849d16a9020606180fe80cb01940148b050ac6086c032808100522c143d38c330a8a267c614408180ca00a4582847718450196014808102f21ec43d5823305de01942a185630b020884457833b060508862b185430b0222bc19d89e70441019664b854500c908ce3d58b190ac21ec458b8625161d08862a185632a8616045cd922f115d08264628b0e82cf0c0c4574081805205e40408b150a8a326c2a28b150ac60cecaa185810f4e310c4578751192502062bd816704121ed409a856301020d7c13b82e10a8a160445688af0442200c5d782f3190902062b185452a86160404080cf187908260b387a70ac60cec11995430b0222bc10482dd088e497461e42dd8ac608cc2c088af1006550c6418c4523b20bdc535940515ca3222104c5630466160445788032a860cec104827705c220ac64182f31759059e16e8167162d0b762a287a7163215842c088af10062c3c58c854523b20bdc52e93a68467150c29f8c82841331140838b9a83bb1ca40ee86ba82f300a48764167a4ba2c3a032c99f18f100a60bc802900ca063c611406582ce063c0324167831e08240b38545144e1e8c5ce8c59066a313433f8495238610444578c35100612f42e1420998aa082462b925d189d08261048363173908262a28c4d071e313a032c0651895059e6268c570abe18946274081975e2eaca0b8b9a8053063c0b3802902f2082411982dd01860bec1a283ff0cd6020217dccb5196e497465742dd8f4605ae65b8cad0abe05aa119c269176508260328caa82cf063c0b3416b8c4a32ba0b3c02902f232e465685611e2e241c43f88c5195d051e0fe8959294900fe1c290631cc100a61198179007e00a42bd818f00460d8c3df403f831e15ec014833f11960e0a014c023007e00a42bc859f031e0b7413b83710ee605b419783430aae43941bb81470d9500a6011803f031e15142bc83710ee6) (ReplayFast.packedGroup 6 0xc5414b85f7037101ee009801102b21cbc2bd87b507f61ef41c08285015e0d8419d812d094203ec07e80f70126035403d80ad037218cc98283ba837305e4101802510461fc40ec9311034212dc29e41979006151429482a6802315ec0968285015e00440cb87bf06760e040dc8ac313321fa40a5815303be38d20dcc285015e00442bd81970f7e06e41c0833b0aea04b400981dd0a1a0a0431985e30bbe538c9b8827914f64c4c93385c114510a060dc833b0aea065c0bc83c301e6021407c840b01aa208c01284b509e213cc53d94b083bb0a1405780110af6065c3df81b90a8a0e041b7812d002602441e1862f05020c6413d92f508a21f9c20381eb1fc24e2415780c90c9204540ee83778a8a0a9c19c8e36854f0ddc5804281850a02bc2bd812d0022065c3df838101220f0c31784a10372151419d857506de0f1c38e84b313e60a9c27a84f102620fd4140846a854f0a14057857b025a00440cb87bf070202441e1862f06de0cec0dc83c70e3a17544f984b3094215141fe840909f611ac098828181560a9c2b194050b020bdc14042a78a8a004c15344118cae3c02153c4110b02157c40482a716ed1046457841110562e021e3c6e70fa63b447de82aa87870cec1b781791c76080c0eb8315078609ec41187e70bed0f0e0dc836f0fa60c8c38e82510ba907762b18039a80e00e42c041b98d1e1c8c2ea40118af61ed41fd87bd07020a14057812d0372004472081dd03aa03cc3198202802309dc1fd855707020d8419d808903ba075406985f712f600421d8c27706c20cec35d879d03c607840a587d303bf170405641b983be15ec3da83fb0aae1ef41c08285015e0d841d883c308b618cc982860d0c16097412f9349037203dc077935108d10f0e14280af0af61ef41c081df07621ed41fd85570676004c0bc9351078603cc04280f901fa035423584691046440c15582ad03d229ec12f921b28110f0e2bd87b507f60a1405787bd070205e49a8855706c20cec0968013154a080c2c694e903ae076418a82970bee25ec41180250b92101c15684b50d8629ec27986f30ab6239c45691c90dd621ac6cc89671a150ec60ef857b0f6a0fec2ab87bd07020a140578361067604b400984a101221134044897b104a17242038649076209ec25980010de60aac1e1861d03d64d5c22e43c3883e107427582c28113024422684a12426495c34881a1085a161c23683a701de02ec04483150fe10a5e9099257052e1f4a0efc57b0a1a12843da83fb0aae1ef41c08285015e0d8419d812d0026024422683c712f620942e484070c9209ec25986c30002137c35e82c30e421bcc2bd850d0786077c20c80c90c3a117622e847d186e263c694447d8a8a2bac5c1445d8a7e11742b18c37280e23141aa88af0a262f4222ec8a7118a22b4458827523921f5439f920717290f1e048844d0942484c92b8691034210b42c38ea511460e9c07780bb040a02241e387f087f716b42d7862a800b0dbc13b84bf21ca075449780d3042a0014a58415b82ca04ec1fd813f114a2d02044c1d70112056c101407b810a075c03d4459a76a22ba223c5610dad101607c80a88027004c011438ba4be4c3a15dc3e1230d0ac629093c48503533c457418d840607f407e80f9012253920a7c0e506da4a040a7814913da170406a41798116125a0adc25f04b6181c0d0402f8dc61b743a184468027004c14280af005e1234369402f805e0a1405780e502f2117c00987a305760db4296866f020a0ac2017c285015e05e472480e508be004c2bd82f1005e1d1c3a986270c5a0634203827b0e1a3abc4a4815b021a4e64156402f85e2039422f82b1090639843f386dd0e1a0a043b3815b273200ba158c2f11e564dbc71d417980260bc414280af0af6063c3dd8557080a0e2c1b686c90cca03942e6865f00261b841a182bb12222a041559395025211649e38179031b1d1c3138281080d05e607284590af614141b6818d0a56063c3b386f3286a233c0f494e902f203ec158913d025e361a158d0d721b61a84868417988d212242bd85050b0a53a445688af12ea47244018179027e0ac4a7d8d0a88b31284318809108fa1b62202c285015e0db42bd818f0f760d0c2ab86c90cca03942e6801325020bc454043699aaa19fc6b4402f85e20db40b68773005e0c8c22f8a850a0a1d54128840527ed057e0f881f702bd0c0ea8c852918210106020935a85bb085c13042b1827e33ca149c3350a8a05da132c92f03aa48fc12f41098c5218bc203403f83ca0c0c12f40138026008a017c31904ee19f2009c285015e039400984cd0af6063c3df8557050a02bc3de816d06da0d0c146845f08924c4422e94fd0cca2524132929d0562079c0f988cf10ce1a3c3f3853d050212a43b68557050a02bc0b6836d0686004c266828d08be1124988845d29fa19942bd88cf0fce1abc33c8949253a141c01f81310aba08fc45688b3117220fc44b88d30fb6136c26c802f0912127424a83691a76362c24d8d04805f15ec28386490d5a042407d85f9223a428c8ce9163202a130401741098c0215ec283845f129215e40be82930db2116416e8491090e419c0848fd2890f02549a288cd08f2121c7f74491a05e40fc7569052890f04242a28ef524c1099614280af0af6063c3de826512951216242869f0d4646a2242d1ad0d4e))))) (q (q (q (ReplayFast.packedGroup 6 0xd961b281e30d1e16ca083c7a7020d0ee60028bbb098633521cdc3f91771041e3d580050736063c1dc8387032e041c24a8cda87730e6c1dc8471000a161445791d511422ee21dcc39b000a15140c78b2d177e0cd410a811f19c10e6e1cd825307d212549ec8dce8737063c1298543073620244ee41dd83ba2bb20f1c20f067a489c1868a2a80bb1e9c05781e3005201943d585450772017459583f719b1017692e83bb1646273402e43bb81ea2c921dcc545165a03d466d41e38f56094c98b880b11f6200c45793d90a8602bc8e181e284a7063c08e82530763158c46442538662094a1cdc8c127e50e4630682da82af01a40ab408986721da409d84ab023e4764999880123a2225c23780891c010e3e5a382c915e10e1e24a8b22870b0c24a8a420b8a8e204c1054383823a1392180c3011af61bfc681437d8cd64cea1bbc0c30cd60d1490143638c4a2c921a9c5790b461efa168c68105a10c463cd84f48007000c23d80d1019a21dc3e784d10d6a12c20e0c77306de0a6477081c11c5e192433383110002479a199c36f08a10c563c7833286070cc49d94301899a20d216fc56d1215077e17581de857f152c8eb42a78b62137214cc0bf05310a5e2b186848527019461740af850a02ba05ec0bd057d0a463b8837c851b1514a9f428186822aba13ac16f143109965df8bb7133e1e9c5e042538a8a2ddc1808176848b1b3c9f3412586620492113c36314b9049629f81250429086e10d82272071086e1dc9108842b158c22c858083d30d3458b41e399b229346e741df86de1c5478941dd9646130c59641bb87ce404a0dccd7d1ad2517c65c4197892a2eda0c6c26103c60682081c26918ad01ee2b185450b0215f445691d1271a22bc4018545066a0a4ca8c80b1020647443b5835d033a01ea0bdc17b195905fe1368b0282f7267c65c40cf819e2ac20bcc36b05bd059e1cd8d4682bf08948a0415ba79e200c4578a75139504d688688ee825b1254600411986962cfa071c9e11829033e3b5865c811305fc23c84d880f7267c9c6800323d5004e2b188a680231dcc1b78ee10682030c008830d122d00461a0820f018600e414c823b152200440124005804615ec14280af002600140ca8341041e0d8418d80c3061a2b62028c1e31459001601180130af6065400287ab00f6014406780890ac6151407186fd02f63082071cc150c4a3032044c0cf00a2158c03d80890a8a038c1fc88f910fe2314a968de681c737dcaaa81188113014400282ef00f6158c14280af0a8a0224a1684e2819f01442b1807b019e0a4414280af25e601ec07141058a860ce41c740e38a8a04d42b18625179204e4194858911be203c34e954c819f00143868051050a02bc03d80cf01c6158c09a83f911de23e48e8887f0652231469440cf800a1c3414280af019e038e2dc871b025a101c3bb83b0819f01ec044c0cf0269014619d807b000a004c2a281050112014457d8b0102ce54b2028d50d0a8a01440718b96825b0cec3718a82820b004c03d854501125434082805115f62bbc1228b0280a30fe447c887f00a104161a98b8881c7038c1c880cf866e195c18b4089802601ec067856101122c043128af88113158404440e39006202c45788fb118a0fe45c0408980f6004c04440cf802601ec2a28383172d02262a280cf16ee18945b7407b800a1ec400990ec80a32314a968b7a800b0014011403f8072021c25080ff01c601440124039842a037c21780bb0151004607185cc800b00440098285015e00e41b7803f04ee0a340ea892f01a60b8c97c84bb27d24cd418a8004807f0a14057803906de0044009857b28a21efc19d83810a8a00fc457880300f606ec04481d7020a05e471d80f901fa04b407980d510460aaa096d1030bda11aa082c01326e204542a29177026a0a9a044c1bb03fa07ec2f080f302bd01ee2bd8285015e004c008803928a21efc1c0833b06de141c096808903ae076403d80ad020a037c07b80f3049e1fc40bc83870c6501ee0098545007e01ec457410583b2075c2bd85070db20354056863302f21fc410b82510cde1212044c01300220a1405780390af651443df8545007e22bc401838106760dbc09684510112032407180f701e603bc3fa820306464c4408282531de64a2ca58811502b6501c17b817682b7200c009819706ee089c1c88afb2aae2be2044c285015e00e400980110af651443df8545007e22bc1c0825f0d1e487c0c686330db201ee05588030e160c0a01fc76d13c6160201cc57b0f7a0e0414280af06c20044009803903aa24bc069826509764a740798745111500e62bd87b507f60a14057803f007203cc04881f1260a097a01cc03f00f6004c008872f0af61ed41fd85570f7a0e0414280af06c20ceca86812d011218cc98281d903f6097c12e8249019203bc18c846b08d2440c21082ad03ba04542a2803881130fec2ab8089089a25ec20385c904f614f41ea82ac807f01ec008872f0af61ed41fd85570f7a0e0414280af06c20cec096801302f206e403e80f3010a024407c803f01aa0c549a8882308d611a49889103084214c475782ab055a101c0f481150c3619e40ee85450026543414280af0b0222b445891c911b21ff40ad838483bb1cbca86857b0a0e151423e8581043622b413a8f77233e11bc48d41b982f2081410181d703b2) (ReplayFast.packedGroup 6 0x3cd200fcd7d0f6e19fc38d88df0272340200dcd67003605cc6ae80051aea048c0c88b51011a04e4680801f1afa1edc1c693d30e36315c4808e2710064f3c65b401f800a35d409184fd094a154c0c88b51011a04e468087730f522b0c393836b1af2007c27b9409095214d425a83cb0792272c2e08cb708da11a413b9553045102360028d75032202345a84173800a35d40c88b511ace04c4046cd5d023e152c2b68176803700146b3811f1aea048c27e84a51aa2006c6ae848f2145006e095808d000a35d409184fd094a06445a881391a0235746a8848f110a006c7bc8f7523d2315a046c0051aa235d409184fd094a05cc002812b1aa235d409184fd094a4c5494e92fb011a012c20f843d0ce6177c1a082b883a700140cbc5991ae9048e0028d750246065c6b34177923a0bdc9618176832f35bc0bdc13b023e52ac17b956082e743442478d5c82d704ec06b401b9aa2123c00d86732331057600281911ae9056e0028d750aa64edc1eb93c1298e08e40028d750aa635445f0801b016a41420a7c5df2651048e0c88b50816f1dd43bb8406812f1544196876911ca543c14d82c7109e21443258655100645dc09182890d0e025c05b87ed04d61f0a096c173030904960028b8517223e6c5894121800a4a3c60e4113800a3d0c5c84107800a517c6c94105a1624e3203dc0051bba526c66b40298052269c8a840298d8a22ac4d391528047044c011919707ce45ba011c3eb29e5007e2ba831080372f8432c8d50802700146ef40078d020482002c00500f6063c00d8561020a0ce403d8029000e007c33d81250a8a004c6568c99092a2ba200fc5450026053a003c01b0ac2041419c820100f615140118435002600a43b68317115a22bc32b86510c96472440191d5020e05dc294905f003e046c33c893f0f2222944e287050e02001a00dc0130036041419c8cdd0abe0804671410580f6063c0828545002604b43108cb6829f255c658412d820a1584014802306ee041c19a8201002609b465741078a8a004c3448bb2820b00a403d80230026006c6788377178209b40c78cb880f7004c096856100f604141b18b2c820b004c03d80290a8a008c1bb8aed066a2c8c8e188af10064764592407b825a041c014807b2836158431283390a8a004c014823f020a10ec08d81170a52000c477839a80f7041c096814f0a8a004c03d8264829f15144cf8023002600a41bb8cda825b041c2a2801300362cbc096814f115e470c66e414f802600a400d880323aa14a41fc8f87015626d45e0412d8036004c014802319e20ddc5e083350a8a085408f8ce2824b0a34352893e820f004c0838545024a282c58e41258a8a004c00d847702f5041e00d8cb908ee2cba057c26d1825004e23380af0036151498b880310a222bc2c0855f1a422b2c083818f0025041e00d844e815f119c0574003a39247443b5835d23d64e349f6886b033a000a07ac0c3244d02be19885450052006c98b811d1006085445785810abe02bc33d8b78815f006c223406586d2237a014c0f500ca00a408380af28c62afc42840af820e1584057806500524c5c40188af118a313a083c0af020d048633f8c4c815f01940c780af00ca00a42b089d3118a0d6c2a289c10242355207ac18f00c902be032818f0036019401493171006214445787311ad2113c4624065803603d405780651632158498b8803115e0822090c29f262d02be56980f50036004c5c180f5015e006c597853f118a514c45740f581ea0ec40324107803601944958c7a81eb2b4c057854501ea006c6e9812519b9017651d84f4803700140968121003601742a2814f02ba05ac083820d2386130c45c81d31761041e0838121025a006c2a2814f02d6056c0729255077254b445791d507f2065c2388bb882d7006c1368bbe82b711dc0ee414f8046041c00d812d0a8a0484061815b01ca05ac0a78495093a1b6465e414f8036008c41782210aba157c64f8cd5029e06d4416422180360cb441784710b0622e43ed8f65194105ae2a28cdb23860cac45c87db1eca24ec653415b803604b4090815b08ee0e1c2388b2482b711dc596412d820e008c1bb8121003604b41368196825b008c1bb801b04da1614457880323b62ee2090c01b00ba05ac00d805d020e008c1bb8cad176612542c288af10060bcc657410780360194135801b00ca00a402e80af163a0884656401b80364c5c40588fb1f0e1aa41c9401ba62e200c4288107159622bc2a2801b238604843d1810f1a3d04862a281071382006c1a687a318f1041e02e810707d24c5c40188af0a8a470c6aa4107a62e200c4578545003601748e187a31ab9006e00d8545020e008c11d82850242094c98b880304da22bc8e18c068243006c083847712562dd2083c01b262e200c457854500ba16042af8d5a8037041c11d82850046094c0ad8393003609b4096401b82421b4400d851513fa224447186ab0e81056e02e8393092a056c6aa4253868a030c33583ff24064ec4a0986951cc21adc37685ef0471006e29f8327118a006c45782ff1076527208cc34f023107a61a781e8847715ec02e87be820f43b402ec05d0046063c083833d018600443d3836504761514129920d101e22bc8e18b230652327a129cca72a862cb211dc10700ba008c061820f067a08ec32487a70a8a0cc498b8e0904a5)) (q (ReplayFast.packedGroup 6 0x86610c82a10c261a52202c7eb28ae0092131c0dd080902f616b82db04c60c2413e87eb0a9224c405e93290b551456a7482490409141615c84930a2605340028353073e1d7c3b1850524aa3b7c06e80f701e609f410292771441140e28980050a2a063c3df8005021e140a28ac18f000a113c1d8834b11fa0fe2224c45f06e21dcc0b6820f23ce47d450f84488a27063c1b64503876209ac23e44ff84ca09b417c436d800a1eea18ac26904da08a2180c315060235c2190c4930932351a15cc191034705b4002820109fe040c1b680e50572024c107825b038e063c1c981a3032e117c098832112761172190cad10642214477c81428347083c02a80050402140c22e8ad11252214474b8143034629ca281c005040247a44948142857309b415c4135826a228227fc18f04d60e4a15cc18f072506fe0df82b889f7124c24c8dac830f19540c344f3800a0c3a275d25327a502c62a8856f11423c0437788ef0162045c08f800289cb16b498544e3a18e42440b08ffa88532aa457a865716d50d96214877a848b0c3c366829e81eb001407a82090c92154412285a714620ee2122c20f067a030c11a81a9000a082419c80f50c920edc7c388f5107a1ed40088365077209141dd44df877208249ec83b689bb030c1df44db800a1efa26bc005031e1efa268c34106461fc44ad80bf0985104e32a86ee830f0ce444f86ef1e0223bc01891d1033a0614359818685470a8c20986a50d5646d2267c209113e0f0a129c65504a5056e100815b0286148c22341078402041c0a144c7959a51e2261c30921bd12f6061846b04925512028c56d030900261b3872900a100160028008897300144c444b7800a2692258c0051a5512960029496893b0014753449b800a482a24bc0051d051256002923c892300144c3448d800a2ea2243c005162511f60028c8e88f700146fc4479800a371223bc0051b5511c60028dc288df00146204469800a3292233c0051a2511760028d0888b3001467e4451800a34c2227c0051a6511360028d34888f00146c9443d800a36d221dc00516f910ae0028d24883700146b14409800a31fa1fec0051bd10fe60028dea87ef00146cd43e9800a35aa1eac0051be10f1e0028b58878700145b343bb800a2cea1dcc00516510ede0028b8c876300146ba439b800a35321c9c0051a7d0e2e0028d72870f00144eb4363800a2ef21adc00519950d360028cde865300146594327800a33b218bc00519dd0c460028bcc861f001460d430d800a2bf217cc00518090bde0028bf885bf00145ee42c7800a303a14fc00518310a6e0028ddc851b00146e64289800a346a132c0051ab1094e0028c688477001463a4229800a314a110c005191908560028b72841b001466b420b800a376a104c005171d08060028d9e83bf00145c841dd800a37f20e9c005192106de0028c1c832f00146d04173800a36220aec00514ad056e0028d80829f00146ce4143800a32fa081c00518bd024e0028bec811f15bc1a7813926ee4a6c17c932c810324ec07b81030122050c0ea94710126040c047820f23ea24ec1b3808103ea38bca7c838b02562a9a047c1b5011e02020a1c10303aa050c0da808f03f5050e1b381d5012651c400f830905ae4b940818e291276050c567844101be28ec91f414383aa106a081c09328e2007c19e8309041e47d449d81d506ce40d40ad815d0206181c567814f0c660ebc11c81df292a523c3a681f725be10f40b9838913d5040e0499471003e24ec0ea8103045e29b2081c093047206dca38801f02ba0cf4187830d127628f40728143032a065c08187e6832f075410182eb0f6d05ce6c28d39197624a46c1415da8e2024c0da823903aa4ca42ef8a448103020411c415b81ee24ea0a1c0f31275040e2c9858b25c238ba049c0ef1275020699485df03fd007e107948d24050036006800b053203aa00dc005032e006c6a1801f1ade35741db815d16a2124c09d809301ee03f40404093a2f6050c8684081800a35d40c88b511aba024c62b8103110a2f846a884a30101024e0028d5d1aea06445a8801b1a86124c0ad8d6f01260edc09d81d322f6433c25181591aa224ec1648be082b700146ba8599003f006c6a1815b1ace047c0b9801f1aa20e5c81f909d016a04ac0028be10036350c6b38d51072e35d479d86490932166c4df401f800a05cc6ba8d670a96056c0c88b510ae2006c2a984a308d210842988d5d0ada007c00581dd100247441f790eb253635f462b8d01011a1c9c93184f083bb359c00d8d4305e64f3c5f08cb70532315c249868305bd007e0028d750946056c2a981731aba11a4216842f0a6215c42358d67023e006c6a1819116a207741798be10cd2007c24984f5253a428a0eec801100a1ff40ee4173800a35d46b3811f0036350c2a5819116a202ac07c80fb0e16200440287fd112605cc06080bb03ba12a408684c521460f9c7ed41dd800a35d42b889771afa05dc52a8d0082ef1c9c02e41739ace02ac385880710fa35442158d5c82b7056c6b3401f800a35d40c88b5112be007a0adc0050036350c6ba8571023e056c0bb805503ba05cc6ae41dd81f24f04024845526a2294c2f192c92156428c1f58fda82e7006c6a1815b049205cca6384530a06124c85141778036092407d8e6f02e7086c11c8be0824715b4105408d8e46) (q (ReplayFast.packedGroup 6 0x5bc162807524a200f40c5863501463b4a0c5c2c500ea493c0aa801d018e083c082c19506f65374191408f83da07bc1a99303011e068c0c8808f858a01d401b8329038e04c404786f303162ccc0828d0a83170b044228843102a214c0c58355271a06142b68d8e83170e045688b4282df07b401b832903de0b1403a81c726ea186430b8265011e0e040c8845d032e0d5c1c9811191fa111a047c13102aa0444278855b0ae20f1c0cb845d094a4a6c408884305820af40c5827302860bbc0478392806f0ca4162816f03da00da0b7c57500ea232c197811102a900de19f82f102de00da1a9d30304c905be0c884d6806f0cfc1628075065215d40f3836f05da0a143b981ef25de49340aa801d02de04447708353263e093c94587f109de0d0c0ca826501de164c29d84850ce60b0c31f843512be172c01b9197035f1a8c8cd403786e2416c01b81ae86e31aac8b743538ee60dbc770816f003a06542ba877301fe031c9928553083e14ec981845726921e6c242433f87020b1417a89b90f5200ba194c2c502b20c560c8802e861343ac1444299842a121c78b81de827b0cec09e42338aa208cc20141d78a9e224440191d9023e12ac17e8439109107060399062829b0d041f1401185321dcc1b78ee11c5e083c12d81c100220d040a681d705d7250426842d3a76e07fa15dca1107f10aa61aa8687040e50e2141c549077d0996a6482bb095a4032129c315074234420f1c193001d0686aa7886a82b71a948a741478cae0a7a007c2e703420b9c0ea8005001e094c0f187b51c521d1c3a4820303fa051c07c80fd134202f4235815a834307540078361298a1c9425f879b01e6097410181fb0bca06820f1c00f06c20cf410784d3242e03bc30792271522078c994421f841e23a20ded3d9163d063e2aa8004801f0e040078912820f0c3446f81b6801f0aa407b837f001d03de1b3939a801f0aa4132800f031e087c0ea8193000a094c1b382830552096c07b80f3040607ec30389a1009606f422087b527ee0acc08e89eb020d0aa612882a0843f087c132800f0b82063c0c9800504a603dc079825903f6268410194a908d5063e0c98005031e19e41b38253041e25042a489d5240608d454889390c9215642209329019203d4995844903b90996132831904fa38bc10f4283864e0d8c04c835a84cb0d9c7894253925e094c169826484a7094c0c98005031e0b841b390ff05061e6c15490b70f6a1d1c10142a98f36001438d87b4850709dc170818f04a6064c002933515724b8a129c33b04ee24bc51182e103260014129426584ee0b843f9425384ee52c2115c2ed055108a6894913107ba3fda0c5c14f032e1bec22e4145823e0d3206ec66513190316194841b28be0ec205ed12b227a0f948a2402f805e09940c780bc817f200c40d82c6805f063c00287bb017e00bc132850301ba09ac12940bf805e0994281818f000a0e6c32a80c5031605141a993290bce1bbc08a811d017e0ca20a2c00508b2051411585eb265239843df86f30e260fa47c388ef107e47d4114828306510516465857906e200141758309028a07f2175c00505d5062e0c7818a818b063c062818b8a0600bc1cd86550bf50316281818f005e0e6c32a818a805f063c01780c52a8a06cc1948503031e13fa0c5c6ef023a3cec19440c5831e140c01786490a2900be1328503018a062c19f818f000a00bc3df433f8aa2125c4e085188317140c13280c301ba03863248f3a81bb1544196877f0dde0cfc47d81150fb609ac568846f01b30b8c34d40c58a260994061850309420dc42bc80dd067e192406286d90256062c15880e1098e036219fc6ef023a09ac14940dd831e001406e833f0f7d037606186d904ca232c2bc83710ee6063c002816d01ba038407984d104261efc2f984830f421a543038e86889328fc18b42658a260394132845f0a0a146c2248311069623f4163451b8a061544282845f04ca146c1888469023a270437782ff0c921954a3f84670352551228dc5030aa209941a58a070a3323f41a6445f81ca117c2818265105e0cb409885052ac20b1a282c26d04cb140c0c782650736141416f86570a2b1bbc08f841a8a0b004419484ffa8be106a132c18f0a060994072816d0caa0b2437782df023a083c194896b08910c7e40d880b11f60ce492e8e3f1a9d061e19c831f030d12be85e8161211102ce13580b288071a049f788df2656100c48040038ade000a0c3c56f0ed6153c32a8339095e061a256c3df20410aee1f582ba88631ce416b44058caa217a131c26314421e2c399431f8ade482218ac3a102722d92184d14b0f410bae75f932885a317b44c542bf857e31bc3418db0857f1a0433f8c6484c7288413183e707b2403a131d00307c2456a003c00705a2316210cc31f13d1053610880b9015210c4555410fa1021b3447a8893057d02fe3b981b329861f2a017c5030a2600bc05f820d28be0a3205fc33f09fd00be01785130ec20dc42bc90e90e2a00141a9814d043207ac0878979017a238411c8309017202fc256421985ae0a84184827d149602f42a48a4e817b0c5416f826b091900be17585050a261c543b3800506a60dc43b982b902da02f407287e9005e117c12d895512760d1a05ec7150ece05340028353073e0dc428a808b080a086413186430d2a16b4309927f0179) (ReplayFast.packedGroup 6 0x50444c8805300ee4c4c049801901b21a5c00383832159024e10e83010e5e024c0d9816f04a605442478d5681270e0c17a9096801b0d140c780a30f1a19240108173082e003c07080050f66008c0b480e50c66024c3d2837d001a04ac4f58389070612640538417001e09ac24c812b13d6008c30e80ef025e07d4066412f847a237414581490c1230a2053c21d01fe08c4080400d868a063c051802102e6105c007878d000a008c0b480e50c66181c049819106fa08740d9858b014e003412f951b020204bc24c8c64820308f483b917b223a21648b1400d801a03bc0868708814f00840b9818f082e003c080837d0ee214ec0538290814700840b98417031e008c0b480e50c66504c04981b30c0e1e0c79d80ef02fa105c0078197014640048068fef0b1e3fa20cbc417001e1a7c8cd83e722e505f620b800f22e246641ec918881271864306809282df42fc86685ff1fc9032e3d28004802f007400b80ea804305cc010816f01fd00860028021031e06443d28345019604ac0b7818b032e19ac1bb936d02f9065e0c783b3276e05a4102416f831e0d140b740cb800a0644010800d019505f634b802709c61a7c8a440cb831e06cc710816901960eca010c18f000a0d1401083ff0f1a199c0c8817d01fe0ecc0c5c1b511ba019a0bec021031e0d141ff88a8804300840b9c599000900860c78345004205be06188a882db064c002415d868a07d408486611ebd00861a2815d046a00849db415d800a03fc0c8820f042203ac03980970f0607d411c40238046107c007415ba1a21a9486d414f8932003a0a6c14d02b60a3a0a6c6ab0d46450a0a4c11d1865051684282d1075d050e29884b5156e0092099cbdf0f66307a096c02f03290446279826908f90166aa880590c064de2082d3d908f9040e08e811f177103de09586770972039c84a40e181ee038480483e122d503de8c181bb22c103861ec83dd203903469ec820c819b08a47fa8ff307c2449a051cfcf1fa20f647e64099862202642334097883a099400740938832098c0074075872e003a01ec37906fe0c8a007c097001e0e4c03a8d450f52025c007803d001e025c1c980750f4a351203ac097001e0e4c03a8191168501d6049807501ed024e00780971a7a15bc04980a3019a27246a140cd801e025c3d7839280eb05f404b800f01261cd403a4093812e003c049803d001e025c06880cd1a710346007809705722d0c1ae8d3b27160e344808c4910060ddc5e982f31a79033669d800f012e0ae45a1835d110a122c1648c49019200645e94093801e025c1c980930f5e350a049c2b90aa20ce400780971686283c69d93d3239e19fc48080d1019a237c04d865707d9003e0c982b9078e003c0518093101e051494d4093800a080408180f727b2050c40191d50a5222847c380ab01c2024a081c2b9078e003c051800504021eac0cb856f1392111a007c15d05720f1c0028201001e040c11981970f5603dc9ec814306760b8413b882b101e43ac0b940d59476502204bc097020a1e9406a409784d60ae404b8b0918c2267462e888d01bf09b4427885123a204b206ac133012e09ac631409784da0444099809717e22d7c107834f01aa36941bb8d8501be330c41c888881bf0d3c09980d51b4a0ddc4ef8d8481ab0d3c099814d1246330a04bc1050f4a025c42880df0656041408888e51eca035405140df812e2144195811128922d7204bc803012e2fbc0088cc1279e365a04bc11101be00440a4814f069e025a0a7c11123aa3e1c32480df00222b5c0828cbb094612f20a4c80327ae2c7a06fc0df15e504b62b6834f025a393a099c26d029204cc0a780b317c9053e099832b029e4ddc051414f829e04cc19583511e0649aa0a7c13304d605240598c5a82930cac900826d06560ae45f38b5526ee09ac0518c5d06ee3c0c44c8d8c826704140c8835111fa2d5a088c191020b0014100832d05720f1c0998447022204140cb82b9000a0804374814302920c4c172814b02a609b4141809282930f1c1a794b701ed0446051834b022105162b6817282673b241fb410586a2044207bc14f01ee064c6a040f781ee36544418b5a81ef06440a740e7823a0512072c7af0009037e446826d12e60d3c427885123a22f9c2b6819e81ab01541368af301ca24041358b0906ce083c49d80f701be2d5417593a5037a03545af40e5865a200c8ec8b5681ab1ea45ad40a3814633cc22e819116660d3c47e8d068147064c22e408f82660e6203accf31a8222745a1403d9a8234f492e8d42806f0c540f681ef011e107c0b78037016e0e941d485e9058a01d40aa801d0c6e031c07f931f054500de16281ef03da023c20e8105065213a4276841f00ea05bc0f39251006e00f405192ef249e055400e819301aa0bd407280ff04aa093c3f883430f6d039699280c70bf238ca06ac193003a079c17880d501fe4c9406385f90eb203949248a5324224b5a06ac7af04aa03bc1278323068e08e416185e90cda4b5c31f8a528147064401ec2c503de07b4047841d020a0ca427484ed083e01d40b79251007a0e9c99280a3029218d407380d481470b14082807524a2493c05186d8820b05b497789a281cb10cc32182dc807b07bc0f6808f083a05bc162807524a200f407f80e500de028e1278104807b001419481ef03da023c20e84e909da)))) (q (q (ReplayFast.packedGroup 6 0x40220c7c145031d043e5ec8bdb021e2f7a10cc599233108368cc917f2a46434a100c29b071a07720f9c3410a2107b676388e483cf497420440fb81f62b3a0e2d1c9022500be0178005037a0ce40e2807b02d2047c8ec90bb0dde20041db86490caa195c8e4804f07860c3406193410531071609c81c5023e10aa0e2c139005e00140de81c508d24f641448451010a013c22641c58dde195c18886490caa119c0619177100247449a081c3861211ba0dec2090272113a0d5c5fb077d069671081a5063606cc017821d050a0014104844f08fa04e40d587ab0b8e07720d5c633216a3f7c01681ab010503167ac824680f7001403d80c501cf0e0407b407b800a039c0de807b064e11a440d8801005e47441dc8f7b009e12da03dc0e7000a06f4a2f844f06624764400880b009e472447d81dd277201ea0dec3f908560d342a886ef04e6033432486550cae06a421e9545058d031606281bd07f210ac1a6834b124506f60de829d08d106f63748a0d089d034610580d1053506ee33b80e7025642ba0d1c59b012d067e83b9073025241ea0cbd16d230a042c80f418fa02603ac80e410584420414149418b8c164d720c0c00d154105f61c087be82ef49740b4417381be369a0b7c16f10a2200c8ed8bf482df239418a8af482db0cac4c9416b81920604419824c82d305bc21d81690f5200345c0816b164a4f645bf4169970605a421d416b887605b40b58b8304da2be4008826b161d05be57c816f04da2d220b4c16902d905be0c9843a82db064c5a4416b82d209b457c4169801a2e041a8826d15f209ac587820f02d225bc5b14169818647d44918b2482bb2a8c06e415584d212440db8403061905461ea81df295a074a0a6c00d0f6d020e1eb808282970f5c956414987ae0f12007c493001d05161f3800e82870f94007407f80fe003a097c3e1001d04a61ef800e82170f74007410187b6003a075c3d9001d03861f5800e81b3188c00740cd866251f2063c36b086102f62ba8176814b0cec11540a38b7e0a9a050c18f1049027e2f18e66811b15d4046409d831e53f2049c0b7108d022e606826d1ac1021627593d680f3474492c929b0621013e3d4804d8f5604b201ec30d03c609a4243401d8aa608e424f846c802f013c2f883b3009a013c4d1930307e2005c30c809d01fe007482c807903d6030c2e0846513420a8c05084cb007a12d4922403d8c3201e499280850a024912014caa30e421ae4a04842f147500762f8804f26060fc400b801d0766186404e846501fd0076981801707e2186404e80ff003a01342f8804f03d6268c98181e70052095c12883f30c32027400a8295038a08b44108126803b013402781eb13464c0c0ea8029116a007401e932509d227fa01ed303002e0fc430c809d01fd007602781eb13464c0c00b81d50052095c12883f10c32027403c804d062a03fc92781550646007411680c680530fc41514017a6060fc40f5801704b20a8c30c930f276e005c1278255009a013c4d185f10c32029c7178029038a08bc547402984f20a549f84017a76e079c026804f13464c0c30c85f120b200a401e808b08a6024c27380170aee389429d8a510389005e0148017009e4c0c1f981e70c320274094801481271864987408b809a17c402789a326064edc014803d07e20fcc30c930f20b2186407782b11de611b427a842d156900f682c83f30c3201e42a984610aae4c3c51787270e420b3438d84070116191401e87b88117191c01780ea8053416430c802902964c3a014c04f1346416404582cb25b64edc026930307e20fcc0f3861900f207ac012809f014a255404989a109960a943b3802901464db498780a789d213b416140a38aa60a7c11082670715024e04f87d1067a4db42a983050329022e12a82cf20b1021630c807913010166045808500490036002859b000a166400287a5001a0164335837d06ee0ffcaa285ed0d2e07cc733814c80b300142c5800d01e603e40c783450ee2016404580850122050c0078145043208d40fb81f301790166002858b0f4a003407980f90322064c072818f068a08743b8808b0122003c967814500b2024c03e862301460c8424c849313b6369a051d19703e207dc0804093804213ec19590a3023e2dfc7648de280b304ac086821923e900866b68b4f1af605ac6ad40199aae35c49e98b4a802b2434862400d831e00840b9802302d20394006860b0c66024ca08807726262a4c002858b012600640b9800d031e00840118169000a03943058633282201dc1be8991262603fc029801503ca0f5c3d2821d0d521a941358001014607d40ae85bf242610cc8128985095e17fc016917900b2444a051c1fb0462138a049c173031e00840118169000a0394006860b0c6605b40c887a506fa0d143b885710796024c05180a704ea16fc330815d13160a049d840a7928215240aa80ff031638bc292837323ea14ca051c173000a063c010802302d20394006860b0c660f2c0c8837d068a04ac05185490252062c07f40a3800a15c40c7877104ea042c2df82130145024e0b98005031e15c4010802302d20394006860b0c660f2c1be8771012609d4553827d0b7e084c09580a382ba4d9a049c00503220d142a481c301fe062c55187830d2500660b9818f0042008c0b4800501ca0034305863302da0f5c0c887a506fa) (q (ReplayFast.packedGroup 6 0x4754415884320be09c419986c70f920af40cd848c81f749741c081fb036600147c38f0111de02ac8e8810b0ce6139452f86d9019203ec215410b8dde045478080ab0aa20cec1c0861d062a138c0ac85750216066436283648333138c18a82ad00de03fc2079146822300140884197862209a42374191923238641ac846e831f1c3ca3a4189862a070c1dd414b85da2344324814a830f43ac009404b80960be2093c3750259012e18a830d1d9e0c42022c821024e012c02284c282fb11e49ec847082cb07ec101804b27e9058625589c682bb440c0ae415f82a60e4431941538056485206ec0dd0139053e1ae818682970bb40d5410b8056215207dc3551c9502d6154880080ff0c3405a83c280eb084c33a82a080c70eec4d583b8806b152c08f84ab0ace04ec1ae85a12a821d6c388880f10221c0440188910ffa226c38584c502ca13640eb85d9006a042c0a587cd0da9017e25c85070375015e01593048077154c9b6402d88c616ea015c14f005a178c3178057260607c4015803a80af053c016802b0bbe45042ef85e3029e00ac01685e5047a089402b881d106e206434c85ad0c5e07ec205862d00be090c34f918114c6447a02fcebf047e09bc1ba805f09b6166488e405f94c644c202bd12902be015a01dd1292262042c7fb402d81fa00ac2f185df0c5e01d4981802d1ff644dc085912c805b166c2f2802b0bc618b401d80051fe6439c3df802d035a1a7c1128375103a44bc41b8ebf047e09ba01dc59b0bbe179431784a72a8a10d400280752606178c2f0862d0b9600ec02f807f00c63fa203fc225048a48ac2c84075805618bc31685ad14bd018e08590f680bf45d48c6810b204d00ae015859b00c500ee2cb862f0c5a1432015c1ef03f2053c2f285e30bbe18bc11e803b005603ec0d688190d3201d2015c05f00fe053c0fc85e325e200ac56e8ffe80570ed403f814f0bbe18bc2d68153005608340b090a48057053c0f7805f25e2054c03f85e503f2178c01d823d0bc218bc31685cb035a089440f927100560e8c28484e102fa130451b417da116420c12090a882a701fc2f2814f03f208f42ef85e1203240747ec822505161304015818880bf17940a781f90bc600ec11e81ef0bbe18bc31685b1202a038c88e9199035a206434c86bf233640d483b805f0ede0ad430192d5233d038e8b19015021645ea03fc0e30bca053c11e81f90bc600ec31785df01f606b440c869900fd03ee07d916680ff07bc0fc814f0bc618bc03ac0750c5a18bc0a781f90bc607bc03f818f0d7e054c75f823f03a2073430182b502fa065a0c7d10f021644520bec5b10d7e4b540a9c23522d101d67ff900b1fda01d4531823f1d7d038e317936080c718b4031407580ea402c7f69339203501d608582350d7e4452015c0e300ea00ac17682e30bc2177c04e814f0432111432a801b032204642f085df013a222400d40e38b3601d6316802b05da17842ef809d0f7d00ae316802b00c700140be402b8bca053c071823d0c5e01d40fc85e30bbe178401580fb031e195432c81530256018a0a9cce1001a2ee2031c2390516042c7ec402b80c6053c071862f00ea07e42ef862d0b5a066422184450cb200ac81a80ef209100ae07f819302560bd455381cf0262054c2a4802b1771073e2cc8a9283330ed40fc9019041a058409590a481c718bc21a924080c707bc0fc814f0bbe18bc31685ad01c6001403182190b2a0f3411440638b5a16c400287a50e56003421a85e3088a196432680630332065c826951311d9066600287a50b2a484434f91b280c7178400287a50bca178c34f81cf00c608f42ca92112215018e30180050b5a172c0cc805710321a6403188bb0d62094c2ca92112361094e86a83d3031d073e2d683cd2422094a071c255029e177c317825901c607e4a9982290b2e03ee8bf810b2031038e31795330c5a095417a82590322111432a801b0cb20ad431781ef03f2053c2f2826301f610d421480e31266073a131c23d00ae206434c826301de099408590f51fd90996838805f2229098e7e5810b208108a6114902284b318b43df4255886a053c317862d062a0b9c0ac81930a1612c425390d084a73fc4085911a846f4c0c7f7414f8bbe053c2f182530d5212242fd846a829f1aa4316862f029e08dc129825904aa2fea12cc14f08e2064c0a7826d1a9d08de11b862f04b2003c0a7824c84b31aa412982558bf62b3a0b7c16f17a908de129862f029e17942ef85e10326095424e833d046e4f641ad82ed1d6509563778115023a0d6c17682ae84a7094c317800f03260952129c62f001e094c12ac0050535094e12a862f001e053c2f285df04a636bcaa2826d1811094e24485e30bbe178431785ad001a02744c587a5060e0c2c90882530816498c1598191273203fc4a780ab04da09ac4cb8b9884a7003c537825d03e21aa412942558c5e003c0a784890bc6177c2f0801b1a8e00344c5846b17ae1e94183830b242203bc13082691899094e12980eb025e4012129d15d028a4042127c56d1f0e203494d424d97e609b46a3424789d60bca11cd0a10516460a11ac10b028a4602118d1c9240e2d1a116c22d204508be86790d1025e3f8a116c12f231108ae362809c831f063c8c1901d021645aa071c65901c508a60859188807708f499e803b1ffd063e0c79161025e) (ReplayFast.packedGroup 6 0xb8413b835f270e1ed43a18be880830e04009804a805f004c017800f026201041c08a731202203c029804b008e01140078341000a09dc51d81f3275206fa029c315024a4e340a840138f56011c0078013000a254417680f9152a0e7479d4047808a00bc00783410026001406181b31e7604b44a882ed00b22a547ac84dd10b61e7402392a50f5652e2025c02f001e0c540238a731202203c14c8653031101160078211017247d2017c00f0022001409685a70f69003e022812d03c60014037807500be4974146812d00be01140f180531f0e23bc8e888f711a61bbc08a8f0101564f64037804b005e004c002856d2536060c23480c905da1b6406c800f0d5a19e423f8fe104be085c43a9303267e463a037c05f062a00140bb82088097014c18a806f1e02012c03f406f800a051c279404b808a04b40f1802f00a63e1c04c88ef11f20d548e887d9030a012c479856d08ed017e022812d03c6017c0298315000a11ec1db820b049e114202fc045025a078c3d5806f062a017c186406f805e014c00289ad094a0614407881523aa241c7c3829b27a6077202fc315000a08241dd8215026a077a029c005008a049c18a80530412006c279829b03c60cd42b6844f2536203c40191d907f1014e32b8315061a4964022812705be078c18889c9058d01160228053044200140f3847c808b0114027836c808b011418a800500a6121c23e87ab03a60cdc32b80b080a709a4022c48d05f20c541868005061e43ac05f880e8027004c022807a802704b4022801303d607c40f7860d062a0cec062805f0636494402981a5077e052c055894c80bf017c08a8045062a01bc37791770cae200403c830c80eb042c227406f89e60cd40228005089e0c5415d820880bf004c0f58315008a07bc19d80c503e200ac00280a5055e00f497a4045808a04b400981eb027a045413b81ef06760aac36280e903aa0444002801303aa011409681eb027a045413b81ef06760aac36280e908fa0c541048359229a18349c9835f03b600ac05b81c71282132c04982070e3e4e1c45e8131262a2b0c15b867902d61b62022c12d008a001400981ef01ed01161af801303aa183401580b703e207bc002875f0e8e1eac02f804108fa09a4098890d061e0e1416c83190089017e18a805f0772517c0b4405f8f56004c0ea805f03a601a614980850475017e00981eb00be3a5c480880f00c74fbc0c3405f862a055201ec75f0ec2005200fc02b0c65004e18a805f019a017c00981f703f200ac00f807d00c604b419e80f9043e011c01783bf0079018e18a8075032a0cf4076405f800a1ed40158013012218cc30385b702a607e418a806f0a16018c034805f018d018e18a84b102b203f40ad401f80260c54002801f00c600ac048863302a6181c272811b00de12c40ac850b21b21a7c86d406f8baa136a031c013003e018c034c02b03f202440af40638026007c18a80050f6a136c1b5802b03f2024498281530baa0b5c02fc27d02ad007e3a38627002607e4015801f054204b41af82d7031e09f4203805901e603e4563401f802607e43a381f70ea6007c0318315000a00bc034805f041201bc186405f805e001406884f3022209b400d849506c2017c0ee40d1802607dc0fc87470ea6007c031802f00d201bc06886ef022a0474157836281a300bc18a869f020e03363d5819480df195c1118f0080d340cc8594063862a0eec188819704da116401787ab06c2017c226403d82c6018a00fc31500d24934157807a802704b4002803d06f2004c0f1802f003e01bc3d581dc80df00f41bc801303c600bc00f80cd062a1eac22683810ebe1d4c1bf80b5062e169c0db86570dde045443a82ad002a01bc12d40b586721da413980b527ad033618a87ab03bd007e0f18315000a017c1dd80cd061a0cf490b84d301ea03bc00f40cd862a001410481350429017e3c7800506ba3eac9c680d7101e20548ea8907053622840904013807a004c3d582e90e8e0b6c09880410d76018c1bc82d703f606a4138805e80c70c541dc83170b8e0a4a020c315000a0104104405f823a15440664013807a1eac18a80470702004c0aa805e8027011c017801300c606a40fd4013808e0c54539880f0026121c9c681d28027011c539880f12020c5424d811321d64e3400940638aa20c54017806301a215bc2e381910525034622689ab062d017e24381d308de12347bd880d1141011e18a8005041206f4020c1dd0b8e11f201ec37901f60e0402080d3026207ec18a81b3007a046c56a81e3052e011c08a811126661bbc1ac86570919011e07d838100821aec0028277067652c2020c0fb070207ec08d81e300820cf40da804700be2b0c51d86070172293a02fc00500bd011e1c0804101f6078c0028105062a137c08d94c500560b5416d8a61034e4d8c0e480d1110a05f41ad404181f6078c0028105070207ec08d831513424fd40b280470246298400a894500ce0102091c315000a137c09884bb15860344a548057024609a428b82f6823700143da40fb800a1ed4017807b070207ec0d980fb0235051e23c82c90535046e002844f062a0824085c4f3066a0aea07dc38103f606cc18a810b24ba03ec0b4410b828e1bbc08f83fc81f70cec1c081fb036600ac07d86570ca2192c188925906aa0ce43b4929b2666203c408811b022e))) (q (ReplayFast.packedGroup 6 0x3e023805f00a6161c005851701f201c400380a1244a1edc0118109018202ac03c85392676147c0148099014604c4362800f008e0c5408f8169003e006c87e8bd8803f010c00f400f808e0c54074801b023205b2003c0530016145c07c8023267603049fa812b01de01e429c851f00be161c0238109244a001c01482f5228e003c354908c800f014c0059225004600ac084812b00e2015402383152822079403b81fb05ea003c03e92f90e72012c003407d84fe0c540bc85f52426001e00390ac80f715cc377405b869e3b2450040378122002a00bc00b0122014c00b802f2029005e017801700a64344049805300fa025c3b0807b00b6002c01b81f5047a4cf404187e10fbe49bc955800b062a05642668149008e1674916403780a600dc15a807f03ea4cf203fc053223a016c03f800a8127014c049401780a6005c049c02f227901fe99390f4802f01f40298017267a00bc0fa8096802f002c03d805b01061f7c03e8053002e00bc04b81ef2239005e95586990c0a005a03dc02f00a645ea00bd365027e0522002c02f000a024431880530046005c04b407399fe35945a789cf0035009e01380fe80db097c1b3818c80d74a446b4406786720cac00d405980de4dd41e580b7152d015ea24884f239215bc9bb8f0f274a0afc1268f031a19015620b80b0809b357c9488b4680931f0447e40459ab62d1c44e8cf68087143c2a640419abe2f8c1648d52807b108c2b684810f5a221a01dc023012e005c01b80a705a500ce0b08168804b12ac08f870b0a961e4a00ac00d0035003e1c1826d0205002e017800580a6005400280b4800f011c11380070b6a1d72002c02500a6002c07c800f000a4b3c00a804301e6067c21a803d01b6086c9a885cb006602fc8234025802a002c02193c6803f0cac18e400f802a027c00540058016005404f8015001e001412481fc800b002c00a83d101f2010c02f805326a24f1c2d885ad05620014236840b0e96011403d8a3b25aa0a8a007c0150016010c035800f03b2259403783d100be00e4079802500aa12d452982c3085a102c02293510b62007c12882570f36010200fc0530545003e00a800b00a60f4407c806f00864d449e385ad0562102c1e0400b802a014c00580ff009209249a893830b5a003c04b400b81de0054029800b202a013404b90b90076181c02f8053003e01b4027846d085a1a42026c00b00a6405481a803b8d4a4092005c00b01c200ec039903524ce1a948d5400b807640d400a805323361a7c8cc85e9001649b4549400b80a646647bc80ef00e602b400a88d7014e002a01dc053012e00ec0978057009a447202bc0ef00a600ec097803d079e08f400a80970bc60c540e3874f233e016497d90a3227a4e0c977876100ae0b8c033946f020501661178a9304824e842ed919c809b07bc89e403b80a645ec01d822d012e0164026806d809e488202cc057009b1a948c5403d8492005201dc0530d5245ea00ac03b002a014c01e80f30802016201dc0530046005431c805300460054079907b028641aa00ac03d00a600ec03f806d0152024c0268015012a092c1cf91ab028645ca026c0f9007900ee01e8401007a02a4049803b22b211d43029061086d00ee029803d03ee02a4075803b009a1352054c03d00a602a40fc913c8153014c01e807f0816014c8cb8611035d00f601e80530046062c058403d80a6008c058860b003e00f40298023272202c2049c0530126292404980a9028602e498191208173024c0548145080208da026c5dd04460132054c09326064442049c05300fe02c404981f12221024e0498053016201fc07581f1222d024e02980b100fe07c488e4059a0d641cc0759076801f4c0c20581fe801700bc02980630016003c2ef845b012613c49a490b9096a02c406280e50cda190407c80f301520162049c00b001e02e4017800b00a6024c0589085050e003c18a84bb0079024e005800f00a600bc20680c50ec2024a062c00b0172003a026c43f0065005681f8143209d002e0058053005e005405a8022802b0134205400b80c600bc30585df08b6007c3b084012a66499c9c8800b002a043427a400f80a600bc03f8a5b001d02fe8218129209d02e6026801e816b42e41d583d1075a16b40a080968163038c058900101d64032058c0e3025e05148ac40a580be05c48ff40178406005c102409980de5342049d133227a03ac895407f80fe458c8ac812922dd01fe03f917b0202465a03fc0eb0286461a01dc23d01d643da002c03b000901ee2eb8004803b00740024079a076001203ac133000901be2b8800480d313f400240638b16001202fc5530009014e2cd8004809b060427c404ba61e0ef2023c1930009011637880048083096c2398260805f1664002401384ba070412d400f800a16640d18005808204b4009800f062a00140178209077203d49d684ce805f04b402081e306c200bc009800f000a011419381dd089e3eac13981c728cd0116096804103c60d840178013001e506c18b80b5089901060178013062a0014020848703a601a423e404180820c540028209005e0802020c02f062a126c0208013062a0ee401793d7038a2002020c02f0026003c10e8041005e4f5c40091d12392018a020c38708060c5a017c005009a1efc009804d000a039a009c12d005e004c00780050082) (q (ReplayFast.packedGroup 6 0x34065800916922bc45a982f3100247240008e3116610006023800700a60064072800b00d2032c99b865f001a1dc43248001004100260048047000e014c00c80e5001601a406593370cbe00343b880050c9200046b48be3066a2844681802182ba2a8c1e4872909ee0244084803a8013008400c80e5000e19940068005008e22740118801004a035c1c691cf026203240048cf9189e057442e87290f0d002600c80e5000e0034002804705e64f3c5e18b9d176600240ae4025801a001402382fb1aa9008e005835d00d201bc023831523a247244bb91eb27164fbc9f684b301920114626867900d9008606580e5001a1de40028047062a01d46b28b4f1af60bcc40094031ab500660068005008e032c0108bdb1ac20bcc40091c9000a011c18a80188043032c00280470042008c0bd806a8047032c0068005008e0c545a48af116a60bcc37c8231100100860028047062a00840728b4e80430014023802101ca3592010c13b019600343bc8005008e00d42d28be2803f0ed423a8016800b001c3248005003e008402791db10062144402883d023e0cac18a88fd0dde512417f81e904da2e4c58089f900222cb2010c01f000a001c324811f0a96476c401885106560c5437788c728922e5a00fc005001a0c54065811f0a9623f4463834f02fd0016002832b062a3b240b44005800a008c00f802500420cac6f28007008e003c3db9449109e47440138d2704ee1c9c56182e3125e2fa40d840279d9e3742002c023003e00946f280070bce216c01b80270dce1d5c0024027805e018c00386490002011c18a80530eea12cc38689f304f6029427a87b701860d0448b802680470084011884f11c9008e01580210196001c3c1802507f600bc03191d10046001c32f87710c9200040058053005a0b0c25980dd079202440848096805b00b45518d291d9e374a016c00b00a6105406e402b801a011c0454025862a05a400f8047004a3794006808a804b0d3c0058025019633844e089970a1e02ac0f6802981921b62012c02500160cac095834f00a615b4135806111d6338c6428d29132e00e455381ed0156021c7074025801601a40038dd11ba619940114021862a05a200fc31502d20d3c2de8007805e001a00ec26d0055003e1788004800f014c00f805f08da108400e854b023e003c0038395008e0c5401280290036003406580e5004200b4447889511264724405801923b20bcc255804d05fa2bc42b6851c805b510c2648817045632c2014c54b023e011c18a90bb1036200440291c9112600a40279443003100a6a218d6c804b002c029801f0562017c9b6801d023e003c00383a7008e0c54012804f019602f400d90bb00e6356a012c00b00a6007c779805f08da1084158936d003a152c0078007074e0e540238315004a0bcc40088051016472444988fb1142006c072802907de2d1c9dc920716621bcc02e40299af649d440b86c5013a32e2012c01f003a003c0038395008e0c5401291d100522f8c5a98d5f001a43ac0dc934118b100a60038395001e0074029801f1de600948e4805f08da10842a58047062a0fbc5a38af12772481c59886f3005100960238801111e476440d83250036258c3629274803f00742a5811f001e011c18a80ab018605d440091c9003e00945788be306ba4e2c5eb4025800e003c00e811f003e152c0558175101623ec40091c908aa02ec07c800b074a0e9c1ca805f008e0c5402988a1003600b404b8059004a0062016c00700be002c00e811f00c61dc42a580ab02ea20144498455072a0fd400b86a9000214ec25484c4803f152c0558175101623ec0618047009e032c00d806721021bbc32b8bde803b003c023801d0196006c00f80ab01863c0432b8bd8803f002c003831502d2011c007801d1aaa15b402980cb00360e940278d6527b232bc02f846d085a007c62782691e762f6200fc0470196006c18a816926822f6445088ef23a24a6c67c8739125d0076023800f144a0c540b48d69003a2f6400680c3003635540428233195e4d04627401d801e002c00380471ad20c540b4801d1ac20da46aa88df26564fb41c68131027203244808c4f19f24754450801b0ee21b64037800b01f2115401681e11559007618a8169001e011c6b4813b00c9003e195800b000e0e941ca8315001e007c065801d02d2512442791d10066010c6e8834f04d6014464181311c92023404c840680870c5400e832b02d251244288803109e0d3c3b493d704da067406f8c011096334a019c31502d22a646f280df1b95007600f80cb000e013c18a8395001e23f417f834f04da00acaa281a9060600744e88011164d0076003800b018600741d28a67281204c455d402b862a2bfc92e8b008053002c00383a700be014c061801d26da035200fc3150016011c00f816911fa253c4c1835104da2c0c714814c803f002c00383a5062a0e54007801f00460d3c47e832b289221440678dd301be37bc00680ae80470caca24884f239247441a788fd00de15bc13588b726ee25dc8f593d30cf212cc0648c7100da346200fc32b008e0c540248b7b1bce09ac9bb808b18fa51cc691400f86563b24019400780be002c02985872676145c05580f900aa01c400380a1244a003ca08931300ee2a4c00f804700ce0c54354826d1e02016c580401f808e019c00d8411021d) (ReplayFast.packedGroup 5 0x240008003000e04ec00280470016003406b8d52801b0014003800900160004001813b099a011c4428423091e005c1da81e508960324006804118b2083c12f80130cf20d2401e400d891e005c1da800306ba19fc01e400b800600040238d471abe053c948801b01ca356a004c0050002011c065801b0012351c2028d548013001402380070196006c2a880030ad20024164800b01122f62004c047003600046a4804f063d001e0048007000a0004023804f0196328a004c007000a011c00482c90016013c0658bdf003649745ec400b80062214023800d00360004027831f0826313c00883828013001c0028047009e032c6ff4007800a000c000804700c600bc0038009001a0394020800b0a9e003c50e8d5502ce356c5eb811f1002201419a81a123a225dc1f788930dee1bd49c684a9084e10942628137011d003e001856f0cfe4f4c8e78423091e241400f87d68017000c00080471a8e3524123816e801300140008047003600246a9865500f500260018001008e053c6a38d4927a6494c40d4007800600040238d4b1aae35c4164814f002a2f6a002c003069e0cac00080050ed225bc44688fd109e06740b94005800a032c001834f000223f46dc8003069e23f400288f113be032c6088ce100221f12002c003069e0cac47e8009000a001a004c0030656512442791c9069e000447e800900164e946d3400b800236ea004c00d00060d3c47e80b311e2304a003c0030002011c02b8dc8800b02cc6f74003862a05a4000811f008e00145a284130006006a002c31502d200048ed880310a20024568800b000e2cfc00288fc800f0c5400381690002476c40588fb065638fc2978b6880170c540038009003a05a2004c00d01960c540b491db10062144078817e800f0024072800680130c540b491db101623ec0044007862a00045b5826d1602001c0078b2c80130c540b48001113e29340078b20800f000418a89df0232001604081e8800700341c74001808e0c5400280031692001402380010036173c0034003800a011c000801b06721544003864900061e3c377809b023e0da2001c003000a011c000801b000e1924377807b023e013c6b240038006001402380010036002492e8d608013001402380010036001c324800b1f0e3c0447780ab23a200a470040038012001402380010036001c324800b1f0e23e43ec88ef23a23c0437780310706045405583390aa2206c08b8d550ada43ac94d8c4f000633e46b48ac3154e00440e5803e8013001402380010036001c3248f8711f21f6418a881b169100060028047062a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39880 : (runProg 6 (evenMask 217) (s39880,get4 s39880 0) p39880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h56 h64 h72 h76 h80 h84 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39880 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R Z6841 u44 44),(R u1 Z4 1)⟩,⟨(R u84 Z1039 84),Z4502,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1854,(R (R Z5481 u103 103) u106 106),Z1854,Z1854⟩,⟨(R u49 Z2589 49),Z5879,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z156 12),Z3680,Z7165,(R u12 Z156 12)⟩,⟨(R u93 Z1299 93),(R Z4626 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1998,(R Z5569 u106 106),Z1998,Z1998⟩,⟨(R u56 Z2796 56),Z6134,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z406,Z3882,Z7542,Z406⟩,⟨(R u29 Z1474 29),Z5220,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2285,Z5661,Z2285,Z2285⟩,⟨Z3011,Z6434,Z3011,Z3011⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4342 u106 106),Z7772,(R (R Z745 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5296 u106 106),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5756,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3183,Z6612,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R Z6863 u44 44),(R u65 Z31 65)⟩,⟨(R u24 Z1106 24),(R Z4523 u103 103),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1871,Z5508,Z1871,Z1871⟩,⟨(R u56 Z2639 56),Z5990,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,Z7257,(R u65 Z226 65)⟩,⟨Z1349,(R Z4654 u106 106),Z1349,Z1349⟩,⟨(R u72 Z2069 72),(R Z5591 u106 106),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u56 Z2846 56),Z6196,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u12 Z475 12),Z4203,(R Z7612 u44 44),(R u12 Z475 12)⟩,⟨(R u93 Z1497 93),Z5238,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),(R Z5686 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,(R Z6518 u28 28),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4383,Z7803,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5422,Z1736,Z1736⟩,⟨(R u49 Z2494 49),Z5782,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3263,(R Z6643 u44 44),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,Z7001,(R u65 Z64 65)⟩,⟨(R u24 Z1149 24),Z4546,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1940,Z5527,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z6020,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3773,Z7323,(R u72 Z286 72)⟩,⟨(R Z1384 u28 28),Z4686,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2156,Z5615,Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z6270,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z524,(R Z4226 u106 106),(R Z7707 u28 28),Z524⟩,⟨(R u93 Z1531 93),Z5257,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z5714,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6550,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z927,Z4420,Z927,Z927⟩,⟨Z1787,Z5442,Z1787,Z1787⟩,⟨(R u113 Z2516 113),Z5806,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,Z6684,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,Z7089,(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),Z4588,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1967,Z5549,Z1967,Z1967⟩,⟨Z2769,(R Z6076 u44 44),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z331 72),Z3854,Z7492,(R u72 Z331 72)⟩,⟨Z1440,Z4726,Z1440,Z1440⟩,⟨Z2223,(R Z5636 u106 106),Z2223,Z2223⟩,⟨Z2985,Z6394,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z567 12),Z4313,Z7738,(R u12 Z567 12)⟩,⟨(R u93 Z1581 93),(R Z5277 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),(R Z5732 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3096 128),Z6579,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z979,Z4462,Z979,Z979⟩,⟨Z1825,Z5462,Z1825,Z1825⟩,⟨(R u113 Z2550 113),(R Z5837 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,Z6770,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z6845,(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z4510,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R Z5486 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z5954,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3703,Z7211,(R u84 Z177 84)⟩,⟨Z1317,(R Z4632 u103 103),Z1317,Z1317⟩,⟨Z2030,Z5575,Z2030,Z2030⟩,⟨Z2804,Z6146,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R Z7547 u44 44),(R u65 Z434 65)⟩,⟨(R u93 Z1485 93),Z5225,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5667,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3020,Z6444,Z3020,Z3020⟩⟩,⟨⟨(R Z750 u13 13),Z4350,(R Z7777 u44 44),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5301,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2470 80),(R Z5763 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3198 128),Z6620,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R Z6867 u44 44),(R u1 Z36 1)⟩,⟨Z1114,(R Z4527 u106 106),Z1114,Z1114⟩,⟨(R u45 Z1886 45),(R Z5513 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u84 Z2664 84),Z5998,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z244,Z3739,Z7270,Z244⟩,⟨Z1354,(R Z4663 u106 106),Z1354,Z1354⟩,⟨Z2083,Z5597,Z2083,Z2083⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6210,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4208,(R Z7689 u28 28),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1502 29),Z5242,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),(R Z5692 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,(R Z6528 u28 28),Z3045,Z3045⟩⟩,⟨⟨Z883,(R Z4389 u103 103),(R Z7818 u44 44),Z883⟩,⟨Z1754,Z5426,Z1754,Z1754⟩,⟨(R u49 Z2504 49),(R Z5790 u103 103),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R u128 Z3296 128),Z6656,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z7011,(R u65 Z68 65)⟩,⟨Z1165,Z4551,Z1165,Z1165⟩,⟨Z1946,Z5532,Z1946,Z1946⟩,⟨Z2734,Z6034,Z2734,Z2734⟩⟩,⟨⟨Z300,Z3801,(R Z7351 u28 28),Z300⟩,⟨Z1396,Z4691,Z1396,Z1396⟩,⟨(R Z2160 u44 44),Z5619,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2949,Z6350,Z2949,Z2949⟩⟩,⟨⟨Z551,Z4234,(R (R Z7714 u28 28) u44 44),Z551⟩,⟨Z1553,(R Z5261 u106 106),Z1553,Z1553⟩,⟨(R u45 Z2335 45),(R Z5718 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3084 128),Z6559,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z953,Z4428,Z953,Z953⟩,⟨Z1799,(R Z5447 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2521 113),Z5816,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3321,Z6696,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z7129,(R u65 Z116 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4596 u106 106),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1972,Z5554,Z1972,Z1972⟩,⟨Z2779,Z6086,Z2779,Z2779⟩⟩,⟨⟨Z343,Z3864,(R Z7513 u28 28),Z343⟩,⟨Z1446,Z4732,Z1446,Z1446⟩,⟨Z2230,Z5642,Z2230,Z2230⟩,⟨Z2994,Z6412,Z2994,Z2994⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4320,Z7744,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1591 93),Z5282,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),(R Z5737 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6586,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1018 84),Z4467,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1834,(R Z5466 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2554 113),(R Z5844 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3359,(R Z6799 u44 44),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,Z6851,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z4514,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1862,(R Z5492 u106 106),Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z5964,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3708,(R Z7243 u28 28),(R u84 (R u72 Z186 72) 84)⟩,⟨(R Z1330 u28 28),(R Z4643 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2035,Z5580,Z2035,Z2035⟩,⟨(R (R Z2834 u103 103) u120 120),Z6156,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3950,(R Z7590 u44 44),(R u65 Z447 65)⟩,⟨(R u93 Z1489 93),Z5229,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z5674,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3030,(R Z6500 u28 28),Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4368,Z7783,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5306,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2476 80),(R Z5768 u106 106),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3232 u64 64),(R Z6631 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R Z6925 u44 44),(R u1 Z40 1)⟩,⟨Z1140,Z4532,Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z5519,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2674 84),(R Z6004 u44 44),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u14 Z264 14),Z3760,Z7285,(R u14 Z264 14)⟩,⟨Z1358,(R Z4669 u106 106),Z1358,Z1358⟩,⟨Z2107,Z5602,Z2107,Z2107⟩,⟨(R u49 Z2895 49),Z6224,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4215,(R Z7697 u28 28),Z512⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5247,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2322 109),Z5699,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,Z6538,Z3049,Z3049⟩⟩,⟨⟨Z908,Z4398,(R Z7827 u44 44),Z908⟩,⟨(R Z1762 u106 106),Z5431,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2508 113),(R Z5795 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3303 128),Z6666,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨Z87,Z3615,(R Z7017 u44 44),Z87⟩,⟨Z1187,(R Z4560 u103 103),Z1187,Z1187⟩,⟨Z1951,Z5536,Z1951,Z1951⟩,⟨(R u56 Z2745 56),(R Z6058 u28 28),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z318,Z3827,(R Z7370 u44 44),Z318⟩,⟨Z1404,Z4700,Z1404,Z1404⟩,⟨Z2205,Z5624,Z2205,Z2205⟩,⟨Z2962,Z6366,Z2962,Z2962⟩⟩,⟨⟨Z557,Z4243,(R Z7720 u28 28),Z557⟩,⟨(R u29 Z1557 29),Z5266,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5723,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3088,Z6564,Z3088,Z3088⟩⟩,⟨⟨(R Z959 u20 20),(R Z4443 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1814 u103 103),Z5453,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2526 49),(R (R Z5821 u103 103) u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,Z6740,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7137,(R u65 Z126 65)⟩,⟨Z1254,Z4614,Z1254,Z1254⟩,⟨Z1976,(R (R Z5559 u103 103) u106 106),Z1976,Z1976⟩,⟨(R Z2783 u120 120),Z6096,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z383 72),Z3874,(R Z7520 u28 28),(R u72 Z383 72)⟩,⟨(R u84 Z1454 84),Z5211,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2236,Z5652,Z2236,Z2236⟩,⟨(R Z2998 u106 106),Z6420,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4328,(R Z7749 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),(R Z5286 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2409 109),Z5742,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6594,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4481 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1845,Z5472,Z1845,Z1845⟩,⟨(R u113 Z2558 113),Z5856,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,Z6814,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z6858,(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),Z4518,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1867,Z5500,Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z5978,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3718,Z7248,(R u1 Z201 1)⟩,⟨Z1344,(R Z4649 u106 106),Z1344,Z1344⟩,⟨(R u56 Z2042 56),Z5587,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6184,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z466 14),Z4196,Z7599,(R u14 Z466 14)⟩,⟨(R u93 Z1493 93),Z5234,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),(R (R Z5680 u103 103) u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3034,(R (R Z6508 u28 28) u44 44),Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4378,(R Z7798 u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1729,Z5418,Z1729,Z1729⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5773 u106 106),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3237,(R Z6636 u44 44),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,(R Z6952 u44 44),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),Z4536,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1931,Z5523,Z1931,Z1931⟩,⟨(R u49 Z2687 49),Z6012,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3764,Z7312,(R u72 Z276 72)⟩,⟨Z1377,Z4675,Z1377,Z1377⟩,⟨(R Z2133 u106 106),Z5607,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2927 113),Z6254,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4220,(R Z7702 u28 28),(R u12 Z518 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5252,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2326 109),Z5708,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6544 u44 44),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z923 84),Z4412,Z7844,(R u84 Z923 84)⟩,⟨Z1771,(R Z5436 u106 106),Z1771,Z1771⟩,⟨(R u113 Z2512 113),(R Z5800 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3313 128),Z6678,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z7082,(R u1 Z91 1)⟩,⟨Z1193,Z4572,Z1193,Z1193⟩,⟨Z1962,Z5541,Z1962,Z1962⟩,⟨(R u56 Z2750 56),Z6068,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3845,(R Z7378 u44 44),(R Z323 u8 8)⟩,⟨Z1409,Z4707,Z1409,Z1409⟩,⟨(R Z2211 u44 44),(R Z5629 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2971,Z6378,Z2971,Z2971⟩⟩,⟨⟨(R Z561 u76 76),Z4248,(R Z7734 u44 44),(R Z561 u76 76)⟩,⟨(R u29 Z1567 29),Z5272,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5727 u103 103),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3092,(R Z6574 u44 44),Z3092,Z3092⟩⟩,⟨⟨(R u84 Z969 84),Z4450,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1819,(R Z5457 u106 106),Z1819,Z1819⟩,⟨(R u49 Z2530 49),(R Z5827 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,Z6756,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,Z7148,(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z4622 u103 103) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1990,(R Z5564 u103 103),Z1990,Z1990⟩,⟨Z2787,(R Z6126 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3878,Z7533,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1469 29),(R Z5215 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2240,(R Z5656 u106 106),Z2240,Z2240⟩,⟨Z3005,Z6426,Z3005,Z3005⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4334,Z7764,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5291 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2424 109),Z5750,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3158,(R Z6604 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1035 84),Z4490,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1849,Z5476,Z1849,Z1849⟩,⟨(R u49 Z2578 49),Z5866,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3432,(R (R Z6832 u28 28) u44 44),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z6842,(R u1 Z7 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4506,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1855,(R Z5482 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2590 49),Z5899,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3682,Z7180,(R (R Z164 u8 8) u20 20)⟩,⟨Z1304,(R Z4627 u103 103),Z1304,Z1304⟩,⟨Z1999,(R Z5570 u106 106),Z1999,Z1999⟩,⟨(R u56 Z2797 56),Z6138,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,Z7543,(R u1 Z408 1)⟩,⟨(R u29 Z1476 29),Z5221,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2289 u106 106),Z5662,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3015,Z6438,Z3015,Z3015⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4344 u106 106),Z7773,(R (R Z746 u13 13) u16 16)⟩,⟨Z1659,(R Z5297 u106 106),Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),Z5759,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3195 128),Z6614,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z6864 u44 44),(R u65 Z32 65)⟩,⟨(R u24 Z1107 24),(R Z4524 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1873 45),Z5510,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2645 56),Z5992,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7265 u44 44),(R u65 Z227 65)⟩,⟨Z1350,(R Z4655 u106 106),Z1350,Z1350⟩,⟨(R u72 Z2071 72),Z5592,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6198,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u14 Z476 14),Z4204,(R Z7614 u44 44),(R u14 Z476 14)⟩,⟨(R u93 Z1499 93),(R Z5239 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R Z5687 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,(R Z6520 u28 28),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4384,Z7804,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R Z5423 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2497 49),Z5787,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 Z3291 128),(R Z6644 u44 44),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R Z7002 u44 44),(R u65 Z65 65)⟩,⟨(R u24 Z1154 24),Z4547,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1941,Z5529,Z1941,Z1941⟩,⟨(R u113 Z2719 113),Z6022,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3793,(R Z7345 u28 28),(R u72 Z289 72)⟩,⟨(R Z1385 u28 28),Z4687,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2157 u44 44),Z5616,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2942,Z6272,Z2942,Z2942⟩⟩,⟨⟨Z528,(R Z4227 u106 106),(R Z7708 u28 28),Z528⟩,⟨(R u93 Z1533 93),Z5258,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z5715,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3079 128),Z6554,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z928,Z4422,Z928,Z928⟩,⟨Z1788,Z5443,Z1788,Z1788⟩,⟨(R u113 Z2517 113),Z5808,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,Z6690,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,Z7091,(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),(R Z4590 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1968,Z5550,Z1968,Z1968⟩,⟨Z2770,Z6078,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z332 72),Z3859,Z7493,(R u72 Z332 72)⟩,⟨(R u84 Z1441 84),Z4727,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2224,(R Z5637 u106 106),Z2224,Z2224⟩,⟨Z2987,(R Z6406 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4314,(R Z7741 u44 44),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1582 93),(R Z5278 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),(R Z5733 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3097 128),Z6580,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z980,Z4463,Z980,Z980⟩,⟨Z1828,Z5463,Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R Z5840 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3353,(R Z6772 u44 44),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z6848,(R u65 Z19 65)⟩,⟨(R u29 Z1056 29),Z4511,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1859,(R Z5487 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z5958,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3704,Z7219,(R u84 (R u72 Z179 72) 84)⟩,⟨Z1327,(R Z4639 u103 103),Z1327,Z1327⟩,⟨Z2031,Z5576,Z2031,Z2031⟩,⟨Z2807,Z6148,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z440 65),Z3914,(R Z7548 u44 44),(R u65 Z440 65)⟩,⟨(R u93 Z1486 93),Z5226,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2293 u76 76),Z5671,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3026,(R Z6494 u28 28),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z755 80),Z4352,(R Z7778 u44 44),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5302,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5765 u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3200 128),Z6622,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,Z6876,(R u1 Z37 1)⟩,⟨Z1128,(R Z4528 u106 106),Z1128,Z1128⟩,⟨Z1894,(R Z5514 u106 106),Z1894,Z1894⟩,⟨Z2668,Z6000,Z2668,Z2668⟩⟩,⟨⟨Z247,Z3756,(R Z7272 u44 44),Z247⟩,⟨Z1355,(R Z4666 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z5599,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6212,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4210,(R (R Z7690 u28 28) u44 44),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5244,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2319 109),Z5693,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3046,Z6534,Z3046,Z3046⟩⟩,⟨⟨(R Z904 u20 20),(R Z4390 u103 103),(R Z7819 u44 44),(R Z904 u20 20)⟩,⟨(R Z1759 u106 106),Z5428,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2505 49),(R Z5791 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3297 128),Z6658,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,Z7012,(R u65 Z69 65)⟩,⟨Z1167,Z4552,Z1167,Z1167⟩,⟨Z1947,Z5533,Z1947,Z1947⟩,⟨(R u56 Z2736 56),Z6038,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z314,Z3803,Z7354,Z314⟩,⟨Z1400,Z4692,Z1400,Z1400⟩,⟨(R Z2162 u44 44),Z5620,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2957,(R Z6358 u28 28),Z2957,Z2957⟩⟩,⟨⟨Z554,Z4235,(R (R Z7715 u28 28) u44 44),Z554⟩,⟨(R u29 Z1554 29),Z5262,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5719,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u128 Z3085 128),Z6560,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z954,Z4436,Z954,Z954⟩,⟨Z1800,Z5448,Z1800,Z1800⟩,⟨Z2522,(R (R Z5817 u103 103) u106 106),Z2522,Z2522⟩,⟨Z3325,Z6723,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R Z7130 u44 44),(R u65 Z117 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4602,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1973,Z5556,Z1973,Z1973⟩,⟨Z2780,Z6088,Z2780,Z2780⟩⟩,⟨⟨(R Z352 u103 103),Z3866,(R Z7514 u28 28),(R Z352 u103 103)⟩,⟨(R u84 Z1448 84),Z5208,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2232,Z5644,Z2232,Z2232⟩,⟨(R Z2995 u106 106),Z6414,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4322,Z7745,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1592 93),Z5283,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2396 45),Z5738,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6587,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z1019 84),Z4468,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1837,Z5467,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z5845 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3366,Z6809,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z6853,(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z4515,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R Z5493 u106 106),Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z5966,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3710,(R Z7244 u28 28),Z194⟩,⟨Z1335,(R Z4644 u103 103),Z1335,Z1335⟩,⟨(R u56 Z2036 56),Z5584,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z2835 u120 120),Z6158,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,Z3963,Z7593,Z455⟩,⟨(R u93 Z1490 93),Z5230,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z5675,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3031,(R Z6502 u28 28),Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4370,Z7785,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5769 u106 106),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R Z3233 u64 64),(R Z6632 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,(R Z6948 u28 28),(R u1 Z41 1)⟩,⟨Z1141,Z4533,Z1141,Z1141⟩,⟨(R Z1920 u103 103),Z5520,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2675 u120 120),Z6006,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u14 Z265 14),Z3761,Z7307,(R u14 Z265 14)⟩,⟨Z1359,(R Z4670 u106 106),Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z5603,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2901 49),Z6238,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u12 Z513 12),Z4216,(R (R Z7698 u28 28) u44 44),(R u12 Z513 12)⟩,⟨(R u29 Z1507 29),Z5248,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),Z5700,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3050,Z6540,Z3050,Z3050⟩⟩,⟨⟨(R u84 Z920 84),Z4402,(R Z7828 u44 44),(R u84 Z920 84)⟩,⟨(R Z1763 u106 106),Z5432,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2509 113),(R Z5796 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3306 128),Z6668,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7019 u44 44),Z88⟩,⟨Z1190,(R Z4563 u106 106),Z1190,Z1190⟩,⟨Z1956,Z5537,Z1956,Z1956⟩,⟨(R u56 Z2746 56),Z6062,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z319,Z3829,Z7372,Z319⟩,⟨Z1406,Z4702,Z1406,Z1406⟩,⟨Z2206,(R (R Z5625 u103 103) u106 106),Z2206,Z2206⟩,⟨Z2965,Z6368,Z2965,Z2965⟩⟩,⟨⟨Z558,Z4245,(R Z7721 u28 28),Z558⟩,⟨(R u29 Z1564 29),Z5267,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z5724,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3089 128),Z6570,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4444 u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1815,Z5454,Z1815,Z1815⟩,⟨(R u49 Z2527 49),(R (R Z5822 u103 103) u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3331,(R Z6741 u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R Z7138 u44 44),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z4616,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,(R Z5560 u103 103),Z1983,Z1983⟩,⟨(R Z2784 u120 120),Z6106,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3875,Z7523,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u84 Z1457 84),Z5212,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2237,Z5653,Z2237,Z2237⟩,⟨Z2999,(R Z6422 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4329,(R Z7750 u44 44),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1604,(R Z5287 u103 103),Z1604,Z1604⟩,⟨(R u109 Z2411 109),Z5744,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6595,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4484 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1846,(R Z5473 u103 103),Z1846,Z1846⟩,⟨Z2574,Z5860,Z2574,Z2574⟩,⟨Z3382,(R Z6829 u28 28),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z6859,(R u65 Z27 65)⟩,⟨Z1091,Z4520,Z1091,Z1091⟩,⟨Z1868,Z5501,Z1868,Z1868⟩,⟨Z2626,Z5980,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z207 1),Z3719,Z7249,(R u1 Z207 1)⟩,⟨Z1346,(R Z4650 u106 106),Z1346,Z1346⟩,⟨(R u56 Z2044 56),Z5588,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2839 u103 103),(R Z6190 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4199,Z7601,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1494 93),Z5235,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),(R Z5682 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3035,(R Z6510 u28 28),Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4380,(R Z7799 u44 44),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1730,Z5419,Z1730,Z1730⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5774,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3242 128),(R Z6638 u44 44),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,Z6953,(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),Z4542,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1934,(R Z5524 u103 103),Z1934,Z1934⟩,⟨Z2705,Z6014,Z2705,Z2705⟩⟩,⟨⟨(R u72 Z277 72),Z3765,Z7314,(R u72 Z277 72)⟩,⟨Z1380,Z4676,Z1380,Z1380⟩,⟨Z2144,Z5608,Z2144,Z2144⟩,⟨(R u113 Z2928 113),Z6256,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4222 u103 103),(R Z7703 u28 28),(R u12 Z519 12)⟩,⟨(R u93 Z1527 93),Z5253,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),(R Z5709 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6546,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4414,Z7846,(R u84 Z924 84)⟩,⟨Z1782,Z5437,Z1782,Z1782⟩,⟨(R u113 Z2513 113),(R Z5801 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z6680,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R Z7084 u28 28),(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),Z4579,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z5542,Z1963,Z1963⟩,⟨Z2751,Z6070,Z2751,Z2751⟩⟩,⟨⟨(R Z325 u8 8),Z3847,(R Z7379 u44 44),(R Z325 u8 8)⟩,⟨Z1410,Z4708,Z1410,Z1410⟩,⟨(R Z2212 u44 44),(R Z5630 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2973,Z6382,Z2973,Z2973⟩⟩,⟨⟨(R Z562 u76 76),Z4250,Z7735,(R Z562 u76 76)⟩,⟨(R u29 Z1568 29),Z5274,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,(R Z5729 u103 103),Z2382,Z2382⟩,⟨Z3093,(R Z6575 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R u84 Z970 84),Z4451,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1821,Z5458,Z1821,Z1821⟩,⟨(R u49 Z2531 49),(R Z5829 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,(R Z6757 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3672,(R Z7152 u44 44),Z139⟩,⟨(R u93 Z1287 93),(R (R Z4623 u103 103) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1993,(R Z5565 u103 103),Z1993,Z1993⟩,⟨(R u56 Z2789 56),(R Z6128 u28 28),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3879,(R Z7539 u44 44),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1470 29),Z5216,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z5657,Z2241,Z2241⟩,⟨Z3006,Z6428,Z3006,Z3006⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4336,(R Z7769 u44 44),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u80 Z1644 80),(R Z5292 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,Z5751,Z2435,Z2435⟩,⟨(R Z3179 u64 64),Z6606,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4494,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1850,Z5478,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z5867,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3433,(R Z6834 u28 28),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3454,Z6843,(R u1 Z8 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4507,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1856,(R Z5483 u103 103),Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z5935,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3684,Z7206,(R u84 (R u72 Z173 72) 84)⟩,⟨Z1307,(R Z4628 u103 103),Z1307,Z1307⟩,⟨Z2001,(R Z5571 u106 106),Z2001,Z2001⟩,⟨Z2801,Z6140,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z414 1),Z3884,Z7544,(R u1 Z414 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5222,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5664 u103 103),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3016,Z6440,Z3016,Z3016⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4346,Z7774,(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5298,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5760,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3196 128),Z6616,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R Z6865 u44 44),(R u65 Z34 65)⟩,⟨(R u24 Z1108 24),(R Z4525 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z1879 45),Z5511,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2652 u20 20),Z5994,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,Z7267,(R u65 Z232 65)⟩,⟨Z1351,(R Z4656 u106 106),Z1351,Z1351⟩,⟨(R u72 Z2074 72),Z5593,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6202,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u14 Z478 14),Z4206,Z7625,(R u14 Z478 14)⟩,⟨Z1500,(R Z5240 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2316 109),(R Z5688 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R Z6524 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4386,Z7808,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,(R Z5424 u106 106),Z1750,Z1750⟩,⟨(R u49 Z2500 49),Z5788,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u128 Z3293 128),(R Z6647 u44 44),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z7003,(R u65 Z66 65)⟩,⟨(R u24 Z1155 24),Z4548,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1943,Z5530,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6024,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z3794,(R (R Z7346 u28 28) u44 44),Z292⟩,⟨Z1394,Z4688,Z1394,Z1394⟩,⟨(R Z2158 u44 44),(R Z5617 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2946,Z6274,Z2946,Z2946⟩⟩,⟨⟨Z531,(R Z4228 u106 106),(R (R Z7712 u28 28) u44 44),Z531⟩,⟨(R u93 Z1535 93),Z5259,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5716,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3080,Z6556,Z3080,Z3080⟩⟩,⟨⟨Z934,Z4425,Z934,Z934⟩,⟨Z1789,Z5445,Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z5809,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3319,Z6692,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,Z7099,(R u1 Z103 1)⟩,⟨Z1200,(R Z4592 u103 103),Z1200,Z1200⟩,⟨Z1969,(R Z5551 u103 103),Z1969,Z1969⟩,⟨Z2777,Z6080,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z334 72),Z3860,Z7495,(R u72 Z334 72)⟩,⟨Z1443,Z4730,Z1443,Z1443⟩,⟨Z2225,Z5640,Z2225,Z2225⟩,⟨Z2990,(R Z6408 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4316,Z7742,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1583 93),Z5279,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2393 45),(R Z5735 u106 106),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3098,Z6582,Z3098,Z3098⟩⟩,⟨⟨Z988,Z4465,Z988,Z988⟩,⟨Z1830,Z5464,Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R Z5841 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3355,Z6777,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z6849 u44 44),(R u65 Z20 65)⟩,⟨Z1065,Z4512,Z1065,Z1065⟩,⟨Z1860,(R Z5488 u106 106),Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z5960,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3706,(R Z7240 u28 28),(R u72 Z180 72)⟩,⟨(R Z1328 u28 28),(R Z4640 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2032,Z5578,Z2032,Z2032⟩,⟨Z2828,Z6150,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z441 65),(R Z3942 u103 103),Z7559,(R u65 Z441 65)⟩,⟨(R u93 Z1487 93),(R Z5227 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5672 u103 103),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3028,(R Z6496 u28 28),Z3028,Z3028⟩⟩,⟨⟨Z776,Z4358,(R Z7779 u44 44),Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5304,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u128 Z2473 128),(R Z5766 u103 103),(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3209,Z6624,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z6907,(R u1 Z38 1)⟩,⟨Z1138,Z4530,Z1138,Z1138⟩,⟨(R u109 Z1905 109),Z5515,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2669 84),(R Z6002 u44 44),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u14 Z255 14),Z3758,(R Z7274 u44 44),(R u14 Z255 14)⟩,⟨Z1356,(R Z4667 u106 106),Z1356,Z1356⟩,⟨(R u45 Z2090 45),(R Z5600 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6214,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4211,(R Z7692 u28 28),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1504 29),Z5245,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2320 109),Z5696,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3047,Z6535,Z3047,Z3047⟩⟩,⟨⟨(R Z906 u20 20),(R Z4392 u103 103),(R Z7823 u44 44),(R Z906 u20 20)⟩,⟨(R Z1760 u106 106),Z5429,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2506 113),(R Z5793 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3300 128),Z6660,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7014,(R u65 Z70 65)⟩,⟨Z1174,Z4553,Z1174,Z1174⟩,⟨Z1948,(R Z5534 u103 103),Z1948,Z1948⟩,⟨(R u56 Z2737 56),Z6046,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z315,Z3823,Z7360,Z315⟩,⟨Z1401,Z4698,Z1401,Z1401⟩,⟨Z2189,Z5622,Z2189,Z2189⟩,⟨Z2958,(R Z6360 u28 28),Z2958,Z2958⟩⟩,⟨⟨Z555,Z4236,(R (R Z7716 u28 28) u44 44),Z555⟩,⟨(R u29 Z1555 29),Z5263,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z5720,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3086,Z6562,Z3086,Z3086⟩⟩,⟨⟨(R Z957 u20 20),(R Z4437 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1812 u103 103),Z5449,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2524 49),(R (R Z5818 u103 103) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z6738,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7131,(R u65 Z118 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4604,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1974,Z5557,Z1974,Z1974⟩,⟨(R Z2781 u120 120),Z6092,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z380 72),Z3868,(R (R Z7515 u28 28) u44 44),(R u72 Z380 72)⟩,⟨(R u84 Z1450 84),Z5209,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2233,Z5645,Z2233,Z2233⟩,⟨(R Z2996 u106 106),Z6416,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4324,Z7746,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z5284,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2397 45),Z5740,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6590,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u84 Z1023 84),Z4470,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1839 u44 44),Z5468,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2556 113),(R Z5846 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,Z6810,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R Z6856 u44 44),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1865,Z5497,Z1865,Z1865⟩,⟨(R u113 Z2615 113),Z5968,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R Z7245 u28 28),(R u1 Z195 1)⟩,⟨Z1341,(R Z4647 u103 103),Z1341,Z1341⟩,⟨(R u56 Z2038 56),Z5585,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6162,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z3970,Z7597,Z459⟩,⟨(R u93 Z1491 93),Z5232,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),Z5678,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3032,(R Z6504 u28 28),Z3032,Z3032⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4372,Z7789,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1712,Z5311,Z1712,Z1712⟩,⟨(R u128 Z2478 128),(R Z5771 u106 106),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R Z3234 u64 64),(R Z6634 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,Z6950,(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),Z4534,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,Z5521,Z1924,Z1924⟩,⟨Z2681,Z6008,Z2681,Z2681⟩⟩,⟨⟨(R u14 Z267 14),Z3762,(R Z7309 u28 28),(R u14 Z267 14)⟩,⟨Z1360,(R Z4671 u106 106),Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5605,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),Z6242,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z515 12),Z4217,(R Z7699 u28 28),(R u12 Z515 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5249,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2324 109),Z5701,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3052,(R Z6542 u44 44),Z3052,Z3052⟩⟩,⟨⟨(R u84 Z921 84),Z4404,Z7833,(R u84 Z921 84)⟩,⟨Z1765,Z5434,Z1765,Z1765⟩,⟨(R u113 Z2510 113),(R Z5797 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 (R Z3311 u120 120) 128),Z6674,(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,Z7029,(R u1 Z89 1)⟩,⟨Z1191,(R Z4564 u106 106),Z1191,Z1191⟩,⟨Z1957,Z5539,Z1957,Z1957⟩,⟨(R u56 Z2748 56),Z6064,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z320,Z3830,Z7374,Z320⟩,⟨Z1407,Z4703,Z1407,Z1407⟩,⟨Z2209,(R Z5626 u103 103),Z2209,Z2209⟩,⟨Z2968,Z6370,Z2968,Z2968⟩⟩,⟨⟨(R Z559 u76 76),Z4246,(R Z7725 u28 28),(R Z559 u76 76)⟩,⟨(R u29 Z1565 29),(R Z5269 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2358 109),(R (R Z5725 u103 103) u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3090 128),Z6571,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u84 Z967 84),Z4446,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1817 u103 103),Z5455,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2528 49),(R Z5823 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3333,Z6754,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,Z7139,(R u65 Z128 65)⟩,⟨Z1278,Z4618,Z1278,Z1278⟩,⟨Z1984,(R Z5561 u103 103),Z1984,Z1984⟩,⟨Z2785,Z6114,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z386 72),Z3876,Z7531,(R u72 Z386 72)⟩,⟨(R Z1462 u76 76),Z5213,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2238,Z5654,Z2238,Z2238⟩,⟨Z3000,(R Z6423 u44 44),Z3000,Z3000⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4332,(R Z7751 u44 44),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1606,(R Z5289 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2420 109),Z5745,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6602 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4486 u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1847,(R Z5474 u106 106),Z1847,Z1847⟩,⟨Z2575,Z5861,Z2575,Z2575⟩,⟨Z3384,(R Z6830 u28 28),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,Z6860,(R u65 Z28 65)⟩,⟨Z1095,(R Z4521 u103 103),Z1095,Z1095⟩,⟨Z1869,Z5502,Z1869,Z1869⟩,⟨Z2628,(R Z5986 u28 28),Z2628,Z2628⟩⟩,⟨⟨(R Z218 u13 13),Z3722,(R Z7250 u44 44),(R Z218 u13 13)⟩,⟨Z1347,(R Z4651 u106 106),Z1347,Z1347⟩,⟨(R u56 Z2047 56),Z5589,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2843 56),(R Z6192 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4200,(R Z7605 u44 44),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1495 93),Z5236,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5684 u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3037,(R Z6512 u28 28),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4381,(R Z7800 u44 44),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5420,Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z5780,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3245 128),(R Z6639 u44 44),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z6993,(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),Z4543,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,(R Z5525 u106 106),Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6016,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,Z3767,Z7316,Z283⟩,⟨(R Z1381 u28 28),Z4682,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2146,(R Z5609 u103 103),Z2146,Z2146⟩,⟨(R u113 Z2933 113),Z6258,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4223 u103 103),(R (R Z7705 u28 28) u44 44),(R u12 Z520 12)⟩,⟨(R u93 Z1528 93),Z5255,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,(R Z5710 u106 106),Z2329,Z2329⟩,⟨(R (R Z3076 u28 28) u44 44),Z6547,(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R u84 Z925 84),Z4416,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1783,Z5438,Z1783,Z1783⟩,⟨(R u113 Z2514 113),Z5804,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 (R Z3315 u120 120) 128),Z6682,(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,Z7086,(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),Z4583,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1964,(R Z5543 u103 103),Z1964,Z1964⟩,⟨Z2754,Z6072,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z328 72),Z3848,Z7390,(R u72 Z328 72)⟩,⟨Z1411,Z4722,Z1411,Z1411⟩,⟨(R Z2214 u44 44),(R Z5631 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2976,Z6386,Z2976,Z2976⟩⟩,⟨⟨(R Z563 u76 76),Z4251,Z7736,(R Z563 u76 76)⟩,⟨(R u29 Z1569 29),Z5275,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),(R Z5730 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3094,(R Z6576 u44 44),Z3094,Z3094⟩⟩,⟨⟨(R u84 Z971 84),Z4452,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1822,Z5459,Z1822,Z1822⟩,⟨(R u49 Z2532 49),(R Z5830 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3341,Z6766,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3675,(R Z7153 u44 44),Z141⟩,⟨(R u93 Z1292 93),(R (R Z4624 u103 103) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1995,(R Z5566 u106 106),Z1995,Z1995⟩,⟨(R u56 Z2790 56),Z6130,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3880,Z7540,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1472 29),Z5217,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2273,Z5658,Z2273,Z2273⟩,⟨Z3008,Z6430,Z3008,Z3008⟩⟩,⟨⟨Z724,(R Z4338 u103 103),Z7770,Z724⟩,⟨(R u128 Z1645 128),(R Z5293 u106 106),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5752,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3181 u64 64),Z6608,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4495,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1852,Z5479,Z1852,Z1852⟩,⟨(R u49 Z2587 49),Z5868,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3434,Z6839,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3455,Z6844,(R u1 Z14 1)⟩,⟨Z1042,Z4508,Z1042,Z1042⟩,⟨Z1857,(R Z5485 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2602 113),Z5939,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3688,Z7207,(R u72 Z174 72)⟩,⟨Z1315,(R Z4631 u103 103),Z1315,Z1315⟩,⟨Z2002,Z5574,Z2002,Z2002⟩,⟨Z2803,(R Z6142 u44 44),Z2803,Z2803⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R Z7546 u44 44),(R u1 Z415 1)⟩,⟨(R u93 Z1484 93),Z5223,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5665 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3018,Z6442,Z3018,Z3018⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4349,(R Z7776 u44 44),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5300,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5762 u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3197 128),Z6618,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R Z6866 u44 44),Z35⟩,⟨(R u24 Z1111 24),(R Z4526 u106 106),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1880 45),Z5512,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u84 Z2663 84),Z5996,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,Z7269,(R u65 Z233 65)⟩,⟨Z1353,(R Z4662 u106 106),Z1353,Z1353⟩,⟨(R (R Z2077 u103 103) u120 120),Z5596,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6206 u44 44),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4207,(R Z7688 u28 28),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1501 29),Z5241,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R Z5691 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,(R Z6526 u28 28),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4388,Z7810,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,Z5425,Z1751,Z1751⟩,⟨(R u49 Z2502 49),(R (R Z5789 u103 103) u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u128 Z3294 128),Z6654,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R Z7009 u44 44),(R u65 Z67 65)⟩,⟨(R u24 Z1158 24),Z4550,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1945,Z5531,Z1945,Z1945⟩,⟨Z2731,Z6030,Z2731,Z2731⟩⟩,⟨⟨(R Z298 u78 78),Z3799,(R Z7348 u28 28),(R Z298 u78 78)⟩,⟨Z1395,Z4690,Z1395,Z1395⟩,⟨(R Z2159 u44 44),(R Z5618 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2947,Z6278,Z2947,Z2947⟩⟩,⟨⟨Z550,Z4231,(R (R Z7713 u28 28) u44 44),Z550⟩,⟨(R Z1552 u78 78),(R Z5260 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2334 45),(R Z5717 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3083 128),Z6558,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z936,Z4426,Z936,Z936⟩,⟨Z1791,(R Z5446 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2519 113),Z5810,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3320,Z6694,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R Z7100 u44 44),(R u1 Z104 1)⟩,⟨(R u24 Z1203 24),(R Z4594 u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1971,(R Z5552 u106 106),Z1971,Z1971⟩,⟨Z2778,Z6082,Z2778,Z2778⟩⟩,⟨⟨Z340,Z3861,(R Z7512 u28 28),Z340⟩,⟨(R u84 Z1444 84),Z4731,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2229,Z5641,Z2229,Z2229⟩,⟨(R Z2993 u106 106),Z6410,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4318,Z7743,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1590 93),Z5280,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),(R Z5736 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3102,Z6584,Z3102,Z3102⟩⟩,⟨⟨(R u84 Z1017 84),Z4466,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R Z5465 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2553 113),(R Z5842 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3357,Z6798,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z6850,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z4513,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1861,(R Z5489 u106 106),Z1861,Z1861⟩,⟨(R u113 Z2612 113),Z5962,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3707,(R (R Z7241 u28 28) u44 44),(R u84 Z183 84)⟩,⟨(R Z1329 u28 28),(R Z4642 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u56 Z2033 56),Z5579,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2831,Z6154,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),(R Z3946 u106 106),Z7589,(R u65 Z446 65)⟩,⟨(R u93 Z1488 93),(R Z5228 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),(R Z5673 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3029,(R Z6498 u28 28),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4364,Z7782,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5305,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2474 80),(R Z5767 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3211,(R Z6630 u44 44),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R Z6910 u44 44),(R u1 Z39 1)⟩,⟨Z1139,Z4531,Z1139,Z1139⟩,⟨(R u109 Z1906 109),Z5516,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2670 84),(R Z6003 u44 44),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u14 Z256 14),Z3759,(R Z7275 u44 44),(R u14 Z256 14)⟩,⟨Z1357,(R Z4668 u106 106),Z1357,Z1357⟩,⟨(R u45 Z2095 45),(R Z5601 u106 106),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2893,Z6218,Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4212,(R Z7693 u28 28),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1505 29),Z5246,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z5697,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3048,Z6536,Z3048,Z3048⟩⟩,⟨⟨(R Z907 u20 20),(R Z4396 u106 106),(R Z7825 u44 44),(R Z907 u20 20)⟩,⟨Z1761,Z5430,Z1761,Z1761⟩,⟨(R u113 Z2507 113),(R Z5794 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 Z3302 128),Z6662,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R Z7016 u44 44),(R u65 Z71 65)⟩,⟨Z1186,Z4556,Z1186,Z1186⟩,⟨Z1950,(R Z5535 u106 106),Z1950,Z1950⟩,⟨Z2742,Z6050,Z2742,Z2742⟩⟩,⟨⟨Z316,Z3826,(R Z7363 u44 44),Z316⟩,⟨Z1403,Z4699,Z1403,Z1403⟩,⟨Z2203,Z5623,Z2203,Z2203⟩,⟨Z2959,Z6362,Z2959,Z2959⟩⟩,⟨⟨Z556,Z4242,(R Z7719 u28 28),Z556⟩,⟨(R u29 Z1556 29),Z5265,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5722,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3087,Z6563,Z3087,Z3087⟩⟩,⟨⟨(R Z958 u20 20),(R Z4442 u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1813 u103 103),Z5452,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2525 49),(R (R Z5820 u103 103) u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3327,Z6739,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,Z7132,(R u65 Z125 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z4612,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z1975,Z5558,Z1975,Z1975⟩,⟨(R Z2782 u120 120),Z6094,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3873,(R Z7516 u28 28),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1452,Z5210,Z1452,Z1452⟩,⟨Z2235,Z5646,Z2235,Z2235⟩,⟨(R Z2997 u106 106),Z6418,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4326,(R Z7748 u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),(R (R Z5285 u103 103) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2398 45),Z5741,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6591,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z1024 84),Z4472,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1844 u44 44),Z5471,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2557 113),(R Z5852 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R Z6811 u44 44),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z6857,(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z4517,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1866,Z5498,Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z5974,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R Z7246 u28 28),(R u1 Z200 1)⟩,⟨Z1342,(R Z4648 u103 103),Z1342,Z1342⟩,⟨Z2041,Z5586,Z2041,Z2041⟩,⟨(R (R Z2837 u103 103) u120 120),Z6182,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4194,(R Z7598 u44 44),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1492 93),Z5233,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z5679,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3033,(R (R Z6506 u28 28) u44 44),Z3033,Z3033⟩⟩,⟨⟨Z830,Z4374,(R Z7797 u44 44),Z830⟩,⟨Z1723,Z5312,Z1723,Z1723⟩,⟨(R u80 Z2479 80),(R Z5772 u106 106),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3235 u64 64),(R Z6635 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z6951,(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),Z4535,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1930,Z5522,Z1930,Z1930⟩,⟨(R u49 Z2682 49),Z6010,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3763,Z7311,(R Z270 u8 8)⟩,⟨Z1374,(R Z4672 u106 106),Z1374,Z1374⟩,⟨(R u109 Z2128 109),Z5606,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z6244,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4218,(R Z7700 u28 28),(R u12 Z517 12)⟩,⟨(R u29 Z1509 29),(R Z5251 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z5707,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3054,(R Z6543 u44 44),Z3054,Z3054⟩⟩,⟨⟨(R u84 Z922 84),Z4410,Z7835,(R u84 Z922 84)⟩,⟨Z1770,(R Z5435 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R Z5799 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 (R Z3312 u120 120) 128),Z6676,(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R Z7061 u44 44),(R u1 Z90 1)⟩,⟨Z1192,Z4569,Z1192,Z1192⟩,⟨Z1960,Z5540,Z1960,Z1960⟩,⟨(R u56 Z2749 56),Z6066,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3842,(R Z7377 u44 44),(R Z321 u8 8)⟩,⟨Z1408,Z4704,Z1408,Z1408⟩,⟨(R Z2210 u44 44),(R Z5627 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2970,(R Z6374 u44 44),Z2970,Z2970⟩⟩,⟨⟨(R Z560 u76 76),Z4247,Z7733,(R Z560 u76 76)⟩,⟨(R u29 Z1566 29),(R Z5270 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),(R Z5726 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3091 128),Z6572,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u84 Z968 84),Z4449,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1818,(R Z5456 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2529 49),(R Z5826 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3335,Z6755,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R Z7145 u44 44),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z4620,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1987,(R Z5563 u103 103),Z1987,Z1987⟩,⟨(R Z2786 u120 120),Z6118,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3877,(R Z7532 u44 44),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1468 29),(R Z5214 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2239,(R Z5655 u103 103),Z2239,Z2239⟩,⟨Z3004,(R Z6424 u44 44),Z3004,Z3004⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4333,Z7761,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5290 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2421 109),Z5746,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6603 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4487 u106 106),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1848,Z5475,Z1848,Z1848⟩,⟨(R u49 Z2577 49),Z5862,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3385,(R Z6831 u28 28),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,Z6861,(R u65 Z30 65)⟩,⟨(R u24 Z1096 24),(R Z4522 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1870,Z5506,Z1870,Z1870⟩,⟨(R u56 Z2633 56),(R Z5988 u28 28),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3724,Z7251,(R u65 Z221 65)⟩,⟨Z1348,(R Z4652 u106 106),Z1348,Z1348⟩,⟨Z2067,(R Z5590 u103 103),Z2067,Z2067⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6194,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4202,Z7608,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1496 93),Z5237,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),(R Z5685 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,(R Z6514 u28 28),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4382,(R Z7801 u44 44),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5421,Z1735,Z1735⟩,⟨(R u49 Z2493 49),Z5781,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 Z3246 128),(R Z6640 u44 44),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R Z6994 u44 44),(R u65 Z63 65)⟩,⟨Z1148,Z4544,Z1148,Z1148⟩,⟨Z1937,Z5526,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6018,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3771,Z7318,(R u72 Z285 72)⟩,⟨(R Z1383 u28 28),Z4684,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2153,Z5612,Z2153,Z2153⟩,⟨(R u113 Z2934 113),Z6262,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4224 u103 103),(R Z7706 u28 28),(R u12 Z522 12)⟩,⟨(R u93 Z1530 93),Z5256,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),Z5712,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6548,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z926,Z4418,Z926,Z926⟩,⟨Z1784,Z5441,Z1784,Z1784⟩,⟨(R u113 Z2515 113),Z5805,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 (R Z3316 u120 120) 128),Z6683,(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z7087,(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),Z4584,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1966,Z5546,Z1966,Z1966⟩,⟨Z2768,(R Z6074 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z329 72),Z3852,(R Z7490 u28 28),(R u72 Z329 72)⟩,⟨Z1412,Z4723,Z1412,Z1412⟩,⟨Z2221,(R Z5633 u106 106),Z2221,Z2221⟩,⟨Z2979,Z6390,Z2979,Z2979⟩⟩,⟨⟨Z564,Z4252,Z7737,Z564⟩,⟨(R u93 Z1580 93),Z5276,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),(R Z5731 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3095 128),Z6578,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u84 Z972 84),Z4458,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1824,Z5461,Z1824,Z1824⟩,⟨(R u113 Z2549 113),(R Z5831 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,(R Z6768 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3677,(R Z7154 u44 44),(R u12 Z150 12)⟩,⟨(R u93 Z1293 93),(R Z4625 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1996,(R Z5567 u106 106),Z1996,Z1996⟩,⟨(R u56 Z2795 56),Z6132,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3881,Z7541,(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1473 29),Z5219,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2276,Z5660,Z2276,Z2276⟩,⟨Z3009,Z6432,Z3009,Z3009⟩⟩,⟨⟨Z741,(R Z4340 u103 103),Z7771,Z741⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5295 u106 106),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5753 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3182 u64 64),Z6610,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4496,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1853,Z5480,Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z5875,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3436,Z6840,Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39880 ok39880)
