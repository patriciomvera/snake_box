import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 100066161770526) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490495625) (lf 123158187999296) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 8781532974780047196196) (lf 1974385) (lf 1974385))) (node (node (lf 9740205138888510980100) (lf 11678277678) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 9297969753449839362088) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16577650899) (lf 1130480481410842632) (lf 16577650899) (lf 16577650899)) (lf 135805995245751)) (node (node (lf 44531361898509) (lf 1117010363385823267) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 9298023798844391161900) (lf 105015642742935) (lf 105015642742935)) (node (lf 17248821471) (lf 1130538759554515012) (lf 17248821471) (lf 17248821471)) (lf 3547567)) (node (node (lf 1269907) (lf 105562780467216) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 9297978767246163886132) (lf 4362592311) (lf 4362592311)) (node (lf 136905372803303) (lf 81373390077966) (lf 136905372803303) (lf 136905372803303)) (lf 3473723))) (node (node (node (lf 1204363) (lf 864780748316999696) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 8855337962174994251806) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712271) (lf 9150666030031676768320) (lf 1712271) (lf 1712271)) (node (lf 9445818464107210014928) (lf 1153035864956862502) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7379454313395251101828) (lf 864791194952532022) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403384938639) (lf 7896107275837910876200) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549291054145634376) (lf 1071941932861472780) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 141303956300009)) (node (node (lf 1204243) (lf 86871082516496) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 8265105209906579554348) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 7674593206973476683784) (lf 1925283) (lf 1925283)) (lf 3178773)) (node (node (lf 1302673) (lf 138548129792016) (lf 1302673) (lf 1302673)) (node (lf 864796144030826654) (lf 131953475846196) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9150666052579048063144) (lf 8560226076996030562318) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195211))) (node (node (node (lf 11074084997) (lf 10940039198) (lf 11074084997) (lf 11074084997)) (node (lf 127554691563656) (lf 9150548917749667250206) (lf 127554691563656) (lf 127554691563656)) (node (lf 16174948553) (lf 9298276015816687157320) (lf 16174948553) (lf 16174948553)) (node (lf 16980533461) (lf 17181573200) (lf 16980533461) (lf 16980533461))) (node (node (lf 95117487743115) (lf 954868685058244672) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308953267) (lf 9150548923247225389096) (lf 16308953267) (lf 16308953267)) (node (lf 1826971) (lf 1130494776941264932) (lf 1826971) (lf 1826971)) (lf 9445872513899808129212)) (node (node (lf 117110136283283) (lf 6715389541134645952528) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548443) (lf 105564793733166) (lf 1548443) (lf 1548443)) (node (lf 15906676933) (lf 1153029265873731592) (lf 15906676933) (lf 15906676933)) (lf 3408159)) (node (node (lf 1466531) (lf 7084306415907579953182) (lf 1466531) (lf 1466531)) (node (lf 11953940559313576148996) (lf 8855301946572114755638) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129722662957) (lf 8560226080294565445652) (lf 62129722662957) (lf 62129722662957)) (lf 3539291))) (node (node (node (lf 9666265043505212620807) (lf 11275624488) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 59926403964941) (lf 9297933724652820332584) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089988771796639890) (lf 8855401042256591503444) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1117025763797401780) (lf 140753058463800) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 9961448974183116652550) (lf 14362001475) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 846776247694688404) (lf 9150395803058917769260) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980353237) (lf 13959913552) (lf 16980353237) (lf 16980353237)) (lf 1157563659344150720)) (node (node (lf 12282224791) (lf 9297942718657935556624) (lf 12282224791) (lf 12282224791)) (node (lf 532541) (lf 136351119769646) (lf 532541) (lf 532541)) (node (lf 16577847527) (lf 1153012773467504652) (lf 16577847527) (lf 16577847527)) (lf 3375405)) (node (node (lf 125905692565637) (lf 95668115193886) (lf 125905692565637) (lf 125905692565637)) (node (lf 1761415) (lf 9298113876334496874550) (lf 1761415) (lf 1761415)) (node (lf 1135039063399366828) (lf 1153035863883120662) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211631)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 6715398561535624495238) (lf 9297978755151535980574) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035269) (lf 7896161332227578953792) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722695761) (lf 114360350015526) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9740205152083120300036) (lf 1080959579020197934) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1433647) (lf 7822239234749645635624) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 16845438984) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1117028513516011702)) (node (node (lf 1225023080250851340) (lf 1135024762163740739) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1107989974220161190) (lf 9150485875051465343020) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1153045214564942032) (lf 76974940848136) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211529)) (node (node (lf 156136825651220) (lf 9298023783451228373008) (lf 156136825651220) (lf 156136825651220)) (node (lf 4228309039) (lf 7896071253637961613364) (lf 4228309039) (lf 4228309039)) (node (lf 136904835915945) (lf 91268994875406) (lf 136904835915945) (lf 136904835915945)) (lf 3375425))) (node (node (node (lf 872488965) (lf 954842291477176336) (lf 872488965) (lf 872488965)) (node (lf 10920724715757726105608) (lf 117658348077086) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1958111) (lf 117661166649416) (lf 1958111) (lf 1958111)) (node (lf 1153054011731804368) (lf 15570108472) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11476770955) (lf 963870381587324982) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 116559507521576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549304248956256328) (lf 16845488142) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 2056435)) (node (node (lf 12013723795) (lf 9297870661063897497616) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750364200) (lf 9150593961442522431532) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437)) (lf 3211543)) (node (node (lf 1581201) (lf 9150539902853831098384) (lf 1581201) (lf 1581201)) (node (lf 1441187619047702584) (lf 9298113875234985246772) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9150666052578913616040) (lf 7231862348601457147924) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 963859941058854942) (lf 13221601413) (lf 13221601413)) (node (lf 7181017131) (lf 9298167906335885885470) (lf 7181017131) (lf 7181017131)) (node (lf 132506252353737) (lf 136353669906516) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980582613) (lf 17181769832) (lf 16980582613) (lf 16980582613))) (node (node (lf 774698310208405636) (lf 1080969474624847936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638579237) (lf 9298275998224501112872) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056395) (lf 140748495478820) (lf 2056395) (lf 2056395)) (lf 1720439936224313406)) (node (node (lf 954862087049461892) (lf 7822194185559232315408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564827) (lf 9150449847353957941294) (lf 1564827) (lf 1564827)) (node (lf 15369543845) (lf 1153035862943596552) (lf 15369543845) (lf 15369543845)) (lf 3522847)) (node (node (lf 55528894341157) (lf 8264898036627138740254) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 8855337975369133785142) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104396091627) (lf 738672806019235862) (lf 139104396091627) (lf 139104396091627)) (lf 3490145))) (node (node (node (lf 10134610055) (lf 783720904101576748) (lf 10134610055) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 95668786282536) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916741) (lf 9150593983432754987092) (lf 14295916741) (lf 14295916741)) (node (lf 8121147507) (lf 1153049061109858372) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956871) (lf 16107462768) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 100067101294636) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338079) (lf 15838961772) (lf 6510338079) (lf 6510338079)) (lf 3162371)) (node (node (lf 14429905047) (lf 98965710602256) (lf 14429905047) (lf 14429905047)) (node (lf 8389107765) (lf 9150539919346505515054) (lf 8389107765) (lf 8389107765)) (node (lf 16577781927) (lf 127552744914956) (lf 16577781927) (lf 16577781927)) (lf 3457327)) (node (node (lf 8412526037914533249156) (lf 8855220868584682405918) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 9298167919530025418806) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 1153012775078117412) (lf 7584210991) (lf 7584210991)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 7896071241543333707806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1486246156182241290) (lf 9298113881832055013440) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 132507192107217) (lf 936839987327336486) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731907717) (lf 12080021539) (lf 9731907717) (lf 9731907717)) (node (lf 11142112669538808283150) (lf 105564391079976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510272585) (lf 1130517864806744072) (lf 6510272585) (lf 6510272585)) (lf 2039929)) (node (node (lf 9731956877) (lf 1135043456478969976) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 123156845821996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 639585917635510280) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 1288063580368977934) (lf 8855337954478412857360) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 516143) (lf 9298023803242437673012) (lf 516143) (lf 516143)) (node (lf 132506789388457) (lf 114358739402766) (lf 132506789388457) (lf 132506789388457)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 1134996725959720976) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 138549069316126) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 138551887888456) (lf 1712209) (lf 1712209)) (node (lf 1990867) (lf 2097208) (lf 1990867) (lf 1990867))) (node (node (lf 7453250302387237781643) (lf 1116992774085738550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 136350717116456) (lf 3691421747) (lf 3691421747)) (node (lf 1827037) (lf 16845537300) (lf 1827037) (lf 1827037)) (lf 208915598639164)) (node (node (lf 3556941843) (lf 7084306408210998558736) (lf 3556941843) (lf 3556941843)) (node (lf 499755) (lf 8264952088618760306734) (lf 499755) (lf 499755)) (node (lf 7315693605) (lf 130851011411976) (lf 7315693605) (lf 7315693605)) (lf 3326231)) (node (node (lf 123158188507280) (lf 9298167898639304491024) (lf 123158188507280) (lf 123158188507280)) (node (lf 17248559295) (lf 9298167918430513791028) (lf 17248559295) (lf 17248559295)) (node (lf 16040960235) (lf 9932570644) (lf 16040960235) (lf 16040960235)) (lf 3178841))) (node (node (node (lf 7231862348606289805445) (lf 1116979577060089886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 6641602578033813061672) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 136353804124246) (lf 1728595) (lf 1728595)) (node (lf 16711852213) (lf 17181884534) (lf 16711852213) (lf 16711852213))) (node (node (lf 1171471) (lf 954873083104755784) (lf 1171471) (lf 1171471)) (node (lf 11363464596172608782356) (lf 8264925065921484406828) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6510321749) (lf 1130511269750145062) (lf 6510321749) (lf 6510321749)) (lf 141304224686305)) (node (node (lf 47830836371463) (lf 6641611572038928285712) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056371) (lf 7896107279136445759534) (lf 2056371) (lf 2056371)) (node (lf 7047274535) (lf 81373255860236) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 88255274414894044026257412) (lf 6420241643651337650206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276696404100) (lf 117659958689846) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 132507057823917) (lf 10066788374) (lf 132507057823917) (lf 132507057823917)) (lf 3342691))) (node (node (node (lf 1237127) (lf 900814488306286627) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 9297942731852075089960) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295802005) (lf 8855446079352376918102) (lf 14295802005) (lf 14295802005)) (node (lf 7986896983) (lf 1153056758496673872) (lf 7986896983) (lf 7986896983))) (node (node (lf 10671480971) (lf 963886874261880867) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258007) (lf 9297978762848117375020) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101321431) (lf 16510050422) (lf 15101321431) (lf 15101321431)) (lf 3260675)) (node (node (lf 118209782210711) (lf 9297969740255699828752) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 8855446057362144362542) (lf 12953559221) (lf 12953559221)) (node (lf 66528037642281) (lf 936825693676175372) (lf 66528037642281) (lf 66528037642281)) (lf 3408183)) (node (node (lf 25841275035655) (lf 7379508364282998194206) (lf 25841275035655) (lf 25841275035655)) (node (lf 4899512329) (lf 7822320312737077985344) (lf 4899512329) (lf 4899512329)) (node (lf 16175194347) (lf 127554355527716) (lf 16175194347) (lf 16175194347)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 774708755769425936) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 109961766567966) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712331) (lf 9298122889031309770816) (lf 1712331) (lf 1712331)) (node (lf 141303419347177) (lf 8560172046994641551398) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11342585993) (lf 963869282075697204) (lf 11342585993) (lf 11342585993)) (node (lf 96218744414351) (lf 9150449844055423057960) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120967253) (lf 1130484879725854732) (lf 8120967253) (lf 8120967253)) (lf 8121032761)) (node (node (lf 114908697043081) (lf 6641539514444890226704) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558569) (lf 7896161321232462676012) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 8707601867903835865096) (lf 1925351) (lf 1925351)) (lf 3326223)) (node (node (lf 10671546511) (lf 117657408552976) (lf 10671546511) (lf 10671546511)) (node (lf 12953575583) (lf 9298059832039456702516) (lf 12953575583) (lf 12953575583)) (node (lf 136905372803241) (lf 135249460641806) (lf 136905372803241) (lf 136905372803241)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 810737553727979550) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580068) (lf 9150539910550412492830) (lf 127554691580068) (lf 127554691580068)) (node (lf 62128917192721) (lf 8855401035659521736776) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 127557308317776) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957189) (lf 12885426211) (lf 1140957189) (lf 1140957189)) (node (lf 12282405043) (lf 8855392010868080934952) (lf 12282405043) (lf 12282405043)) (node (lf 1810587) (lf 10403102742) (lf 1810587) (lf 1810587)) (lf 17249050845)) (node (node (lf 5704687637) (lf 7895963147455695224848) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371881738282) (lf 8264961095818015064110) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1908965) (lf 1062924286098341896) (lf 1908965) (lf 1908965)) (lf 3473693)) (node (node (lf 417827) (lf 6346436652957855711262) (lf 417827) (lf 417827)) (node (lf 614467) (lf 105565330604086) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 129752305074196) (lf 15772246187) (lf 15772246187)) (lf 3342681))) (node (node (node (lf 2617319431) (lf 783718705078321192) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 94569274638376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 138553498501216) (lf 14295916691) (lf 14295916691)) (node (lf 15369674933) (lf 1044949469739221048) (lf 15369674933) (lf 15369674933))) (node (node (lf 25839664226311) (lf 14228414548) (lf 25839664226311) (lf 25839664226311)) (node (lf 12148170901) (lf 98967589650476) (lf 12148170901) (lf 12148170901)) (node (lf 761941) (lf 1269816) (lf 761941) (lf 761941)) (lf 141303956250817)) (node (node (lf 10671546515) (lf 95667175669776) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150015983770) (lf 116559910174766) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040927463) (lf 7231862344203410636812) (lf 16040927463) (lf 16040927463)) (lf 3408169)) (node (node (lf 99517145063557) (lf 7822194193255813709854) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646727) (lf 138550679928886) (lf 1646727) (lf 1646727)) (node (lf 9298240007368016167084) (lf 936831191234314262) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260777))) (node (node (node (lf 40133315338247) (lf 1135001672419213347) (lf 40133315338247) (lf 40133315338247)) (node (lf 130303739076749) (lf 98967321215016) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376054807) (lf 9150666047623862812768) (lf 6376054807) (lf 6376054807)) (lf 136905775538359)) (node (node (lf 11745353871) (lf 1117009263874179139) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 7896071249239915102252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826975) (lf 138001863180344) (lf 1826975) (lf 1826975)) (lf 3350935)) (node (node (lf 1237129) (lf 8264961079325340647440) (lf 1237129) (lf 1237129)) (node (lf 16980091061) (lf 7084369478396991160372) (lf 16980091061) (lf 16980091061)) (node (lf 108807456308923179341512744) (lf 1153029266142167052) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309881)) (node (node (lf 88859811120685952352403462) (lf 8855247890182446678046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 9150485886046581620800) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194287) (lf 17181212708) (lf 16175194287) (lf 16175194287)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 127005875314855) (lf 7822239229252087496734) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638077641) (lf 131954281152576) (lf 15638077641) (lf 15638077641)) (node (lf 62129856946281) (lf 1153049058962374692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79791760605864921497911300) (lf 963865983540641827) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877763674252) (lf 7084369471799921393704) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134423) (lf 1130484879457419272) (lf 14430134423) (lf 14430134423)) (lf 135805189939383)) (node (node (lf 44531361898505) (lf 1117010366271782998) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322663) (lf 109962706092076) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305041) (lf 140750642962500) (lf 15101305041) (lf 15101305041)) (lf 3383707)) (node (node (lf 1269899) (lf 7822284257551779889168) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 7379562419573154644020) (lf 4362592303) (lf 4362592303)) (node (lf 132506789404873) (lf 82472901722126) (lf 132506789404873) (lf 132506789404873)) (lf 3506491))) (node (node (node (lf 1335435) (lf 900799095143686160) (lf 1335435) (lf 1335435)) (node (lf 57728185999397) (lf 9150485867354883948574) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040730767) (lf 9298239982621621616704) (lf 16040730767) (lf 16040730767)) (node (lf 1153054011731837160) (lf 1153049059096592422) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1006739467) (lf 900819991971561526) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 8855337967672552390696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549304248956272724) (lf 140747891376140) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 17249018089)) (node (node (lf 1543675923) (lf 7822131135164449013776) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119913) (lf 9150548925446248644652) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990819) (lf 8707610875103090622472) (lf 1990819) (lf 1990819)) (lf 3195157)) (node (node (lf 1581215) (lf 7896161305839299887120) (lf 1581215) (lf 1581215)) (node (lf 1581121) (lf 136351522422836) (lf 1581121) (lf 1581121)) (node (lf 8855486620552901755048) (lf 7231799298206673846292) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 10603749406) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 9298122870339612098590) (lf 1400875) (lf 1400875)) (node (lf 14027399313) (lf 117661971955796) (lf 14027399313) (lf 14027399313)) (node (lf 16980533429) (lf 129757942218856) (lf 16980533429) (lf 16980533429))) (node (node (lf 95117487743109) (lf 963875879145439267) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308920467) (lf 8855446054063609479208) (lf 16308920467) (lf 16308920467)) (node (lf 1728715) (lf 11007123492) (lf 1728715) (lf 1728715)) (lf 210014640652350)) (node (node (lf 12147925125) (lf 7084324422609508073488) (lf 12147925125) (lf 12147925125)) (node (lf 2056381) (lf 7822284274044454305838) (lf 2056381) (lf 2056381)) (node (lf 15906676901) (lf 8560226073697495678984) (lf 15906676901) (lf 15906676901)) (lf 3440927)) (node (node (lf 1351717) (lf 7379454321087469649950) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9150449851752004452406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930605) (lf 1153035863748902932) (lf 68727060930605) (lf 68727060930605)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 1008898686447255592) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 6641611585233067819048) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 1135040162306883764) (lf 8560226106682844512324) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 96216999387275) (lf 15033172003) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 9297969755648862617644) (lf 1499191) (lf 1499191)) (node (lf 138553499295956) (lf 16846028880) (lf 138553499295956) (lf 138553499295956)) (lf 1157563658807279808)) (node (node (lf 14429708439) (lf 6715425569931664982032) (lf 14429708439) (lf 14429708439)) (node (lf 8389140541) (lf 138550143057966) (lf 8389140541) (lf 8389140541)) (node (lf 1958119) (lf 9395699724) (lf 1958119) (lf 1958119)) (lf 3391789)) (node (node (lf 6641602578041397330052) (lf 7822203200455068467230) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1892487) (lf 8855401025763917086774) (lf 1892487) (lf 1892487)) (node (lf 1957999) (lf 91270471270436) (lf 1957999) (lf 1957999)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 8486322024707362447522) (lf 7379562407478526738462) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912455598217) (lf 8265096213702441074752) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657386792662171728) (lf 127554489745446) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9731907719) (lf 1116988376039227438) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810471) (lf 8264961092519480180776) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510272597) (lf 137997836550152) (lf 6510272597) (lf 6510272597)) (lf 9150697582724241866934)) (node (node (lf 1225023080250851336) (lf 1117015863829921888) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107989974220161174) (lf 9298059827641410191404) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843877) (lf 630578718380752904) (lf 843877) (lf 843877)) (lf 3260681)) (node (node (lf 156136825651212) (lf 109960827043856) (lf 156136825651212) (lf 156136825651212)) (node (lf 4228309023) (lf 8265006135112823734324) (lf 4228309023) (lf 4228309023)) (node (lf 128108608430249) (lf 7674593210272011567118) (lf 128108608430249) (lf 128108608430249)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 1008895936393117712) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786378440740) (lf 123155906297886) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1826959) (lf 123158724870216) (lf 1826959) (lf 1826959)) (node (lf 1153054011597586640) (lf 15838576696) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 13624254603) (lf 1008906383028650038) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 117659019165736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778333) (lf 140747891392526) (lf 778333) (lf 778333)) (lf 2056427)) (node (node (lf 14161207443) (lf 6420223621556246741008) (lf 14161207443) (lf 14161207443)) (node (lf 11511308769138242404392) (lf 9298167914032467279916) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7047258181) (lf 114358336749576) (lf 7047258181) (lf 7047258181)) (lf 3227927)) (node (node (lf 1843345) (lf 9298113855443775946768) (lf 1843345) (lf 1843345)) (node (lf 175926223028284) (lf 8265105214304626065460) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449976939) (lf 91269397528596) (lf 7449976939) (lf 7449976939)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 1008893184392323102) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 9150666011339979096094) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178546321) (lf 138552693194836) (lf 132505178546321) (lf 132505178546321)) (node (lf 16980582581) (lf 130857722298476) (lf 16980582581) (lf 16980582581))) (node (node (lf 94567664820362) (lf 1116998271643877440) (lf 94567664820362) (lf 94567664820362)) (node (lf 31339638579221) (lf 6641611587432091074604) (lf 31339638579221) (lf 31339638579221)) (node (lf 1663131) (lf 11141341222) (lf 1663131) (lf 1663131)) (lf 141304224751857)) (node (node (lf 1237015) (lf 8855211853688846254096) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 9298023799943902789678) (lf 2056383) (lf 2056383)) (node (lf 1892455) (lf 1153049057083326472) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 88253503491431971867082756) (lf 8855193846986918133790) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125358554284229) (lf 9150485880549023481910) (lf 125358554284229) (lf 125358554284229)) (node (lf 132507057873069) (lf 7231862349700968775702) (lf 132507057873069) (lf 132507057873069)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 819749701120606252) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 7822203205952626606120) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 117112149942421) (lf 9298167936022699835476) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 1153056757691367492) (lf 8121147495) (lf 8121147495))) (node (node (lf 96217938927759) (lf 16644333688) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508519) (lf 7822239236948668891180) (lf 65424767508519) (lf 65424767508519)) (node (lf 778327) (lf 16846258284) (lf 778327) (lf 778327)) (lf 3195139)) (node (node (lf 100615985488019) (lf 7822230214356251344912) (lf 100615985488019) (lf 100615985488019)) (node (lf 499757) (lf 9298113871936450363438) (lf 499757) (lf 499757)) (node (lf 1892519) (lf 129751768203276) (lf 1892519) (lf 1892519)) (lf 3309875)) (node (node (lf 8412526040113556504708) (lf 9150368773764572102686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 9150666024534118629430) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960495) (lf 11006312484) (lf 7449960495) (lf 7449960495)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 8265006123018195828766) (lf 1384489) (lf 1384489)) (node (lf 1925323) (lf 8265105220901695832128) (lf 1925323) (lf 1925323)) (node (lf 141303419363561) (lf 1062940778772758566) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 92918464454789) (lf 12080930868) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142328850567594852390) (lf 7822284270745919422504) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120967255) (lf 1044920334828765192) (lf 8120967255) (lf 8120967255)) (lf 8121147497)) (node (node (lf 9731956873) (lf 1135043453861691459) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558581) (lf 131952938975276) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 7674485120582419595272) (lf 1925349) (lf 1925349)) (lf 3162383)) (node (node (lf 1288081172555022350) (lf 9150485859658302554128) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 516127) (lf 109963242962996) (lf 516127) (lf 516127)) (node (lf 136904835899561) (lf 127552879132686) (lf 136904835899561) (lf 136904835899561)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 1134986279256612880) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 7896161313535881281566) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192777) (lf 8265096218100487585864) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990835) (lf 114362363281476) (lf 1990835) (lf 1990835))) (node (node (lf 1155085) (lf 1135007172595253302) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 138549740404776) (lf 3557187603) (lf 3557187603)) (node (lf 1810643) (lf 1130511268542185492) (lf 1810643) (lf 1810643)) (lf 1711436585126035516)) (node (node (lf 5704425491) (lf 7379454313390888255504) (lf 5704425491) (lf 5704425491)) (node (lf 516147) (lf 7084369475098456277038) (lf 516147) (lf 516147)) (node (lf 6778560549) (lf 17180983304) (lf 6778560549) (lf 6778560549)) (lf 3375389)) (node (node (lf 303139) (lf 9150666003643397701648) (lf 303139) (lf 303139)) (node (lf 17248559293) (lf 9298239976024551850036) (lf 17248559293) (lf 17248559293)) (node (lf 15906726091) (lf 107762072190996) (lf 15906726091) (lf 15906726091)) (lf 3211609))) (node (node (node (lf 1105927) (lf 1134996726899245086) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 6715389554328785485864) (lf 11745452171) (lf 11745452171)) (node (lf 7718215763) (lf 138552827412566) (lf 7718215763) (lf 7718215763)) (node (lf 16980418773) (lf 936856480001851448) (lf 16980418773) (lf 16980418773))) (node (node (lf 17043571204107) (lf 1117002669690388552) (lf 17043571204107) (lf 17043571204107)) (node (lf 11363464594523139899412) (lf 9297942734051098345516) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8389402717) (lf 936839992360697894) (lf 8389402717) (lf 8389402717)) (lf 141304224686273)) (node (node (lf 47832447049751) (lf 6715398548333900709904) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 8265042160611307880494) (lf 1400987) (lf 1400987)) (node (lf 7986864231) (lf 1153002877862707212) (lf 7986864231) (lf 7986864231)) (lf 3211559)) (node (node (lf 99517413531813) (lf 7084324430306089467934) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554259588) (lf 123157516910646) (lf 125358554259588) (lf 125358554259588)) (node (lf 139104396091565) (lf 114359276273686) (lf 139104396091565) (lf 139104396091565)) (lf 3539301))) (node (node (node (lf 1368199) (lf 11543085091) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 6715425583125804515368) (lf 130303739125901) (lf 130303739125901)) (node (lf 990909030104334484) (lf 9150593984532266614870) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 1153056760107286632) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 963886879429279828) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 7379562415175108132908) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843423) (lf 16846340214) (lf 1843423) (lf 1843423)) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 7084369458605781860368) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559213) (lf 9150593962542034059310) (lf 12953559213) (lf 12953559213)) (node (lf 62129453998121) (lf 140746884055052) (lf 62129453998121) (lf 62129453998121)) (lf 3424567)) (node (node (lf 88858040197222780681601030) (lf 98966650126366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192090799) (lf 129753378816036) (lf 132507192090799) (lf 132507192090799)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 783715955024183312) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 7822320294045380313118) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040730827) (lf 8855446067257749012544) (lf 16040730827) (lf 16040730827)) (node (lf 132507057856721) (lf 1153029267886997542) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13490069641) (lf 1008905283517022260) (lf 13490069641) (lf 13490069641)) (node (lf 131403384971431) (lf 9298023796645367906344) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120868937) (lf 738675560435449868) (lf 8120868937) (lf 8120868937)) (lf 1693419988264484920)) (node (node (lf 14026940557) (lf 6715326490739862650896) (lf 14026940557) (lf 14026940557)) (node (lf 66524816023607) (lf 8265096202707324796972) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 1153011673687425032) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 14966579351) (lf 123154966773776) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 116560312827956) (lf 12819292335) (lf 12819292335)) (node (lf 132506789159081) (lf 17181032462) (lf 132506789159081) (lf 132506789159081)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 819744752982736926) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 9298113863140357341214) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1513271053890756680) (lf 9298122893429356281928) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16980582643) (lf 129756331606096) (lf 16980582643) (lf 16980582643))) (node (node (lf 3020038157) (lf 12886237248) (lf 3020038157) (lf 3020038157)) (node (lf 12148170899) (lf 9150539916047970631720) (lf 12148170899) (lf 12148170899)) (node (lf 1827027) (lf 16845553686) (lf 1827027) (lf 1827027)) (lf 17249050813)) (node (node (lf 10182981059645083369476) (lf 8855193839290336739344) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564861) (lf 9150404811357684154414) (lf 1564861) (lf 1564861)) (node (lf 15638241477) (lf 140746615619592) (lf 15638241477) (lf 15638241477)) (lf 3490077)) (node (node (lf 1351843) (lf 6420223629252828135454) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 7822284278442500816950) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 17181081620) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067))) (node (node (node (lf 1543626759) (lf 819747502097350696) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 7822194198753371848744) (lf 1417261) (lf 1417261)) (node (lf 16309215443) (lf 136355548954736) (lf 16309215443) (lf 16309215443)) (node (lf 1135043461781422292) (lf 1062963868517138488) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 25840603766799) (lf 14227767363) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996881045) (lf 7822230229749414133804) (lf 103915996881045) (lf 103915996881045)) (node (lf 1024093) (lf 2056248) (lf 1024093) (lf 1024093)) (lf 141303419248833)) (node (node (lf 12282159251) (lf 7822203192758487072784) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 117659421818926) (lf 1548349) (lf 1548349)) (node (lf 16577798375) (lf 1153011673955860492) (lf 16577798375) (lf 16577798375)) (lf 3457321)) (node (node (lf 125906229469349) (lf 8264916051025648255006) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503909065) (lf 8265096208204882935862) (lf 15503909065) (lf 15503909065)) (node (lf 1080994218402152620) (lf 7674728322658879438870) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309929))) (node (node (node (lf 40133315338245) (lf 1135001675037114412) (lf 40133315338245) (lf 40133315338245)) (node (lf 130304812884109) (lf 7822230227550390878248) (lf 130304812884109) (lf 130304812884109)) (node (lf 7986667543) (lf 9298240000213807661152) (lf 7986667543) (lf 7986667543)) (lf 136905775440087)) (node (node (lf 6420178585566483398790) (lf 1135023662652096547) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730988573316399126) (lf 8265006130714777223212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843297) (lf 138005219033144) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 1220745) (lf 9150404794865009737744) (lf 1220745) (lf 1220745)) (node (lf 16980091053) (lf 100067638165556) (lf 16980091053) (lf 16980091053)) (node (lf 108807751456828358694338600) (lf 8560226075896518934540) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326265)) (node (node (lf 100617059377319) (lf 9297969747952281223198) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047028745) (lf 9298059838636526469184) (lf 7047028745) (lf 7047028745)) (node (lf 16040943791) (lf 1062939679261130788) (lf 16040943791) (lf 16040943791)) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 8264961087021922041886) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399305) (lf 136352327729216) (lf 14027399305) (lf 14027399305)) (node (lf 62129856946257) (lf 11140530214) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9740205152082650513412) (lf 1008901980485435427) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709974640019669132) (lf 7379517376979811090472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16577716439) (lf 1130493675550572552) (lf 16577716439) (lf 16577716439)) (lf 1117028513516142806)) (node (node (lf 44531361882121) (lf 1117010363385823299) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 7822320301741961707564) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821469) (lf 1044949473161969744) (lf 17248821469) (lf 17248821469)) (lf 3490055)) (node (node (lf 156134677839884) (lf 8265006115321614434320) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592287) (lf 105565196386356) (lf 4362592287) (lf 4362592287)) (node (lf 132506789404841) (lf 90169483231246) (lf 132506789404841) (lf 132506789404841)) (lf 3522875))) (node (node (node (lf 729663413244969092) (lf 9663963152) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 57727112224777) (lf 9298059819944828796958) (lf 57727112224777) (lf 57727112224777)) (node (lf 1958091) (lf 9298276011418640646208) (lf 1958091) (lf 1958091)) (node (lf 1085498367919587536) (lf 13153894456) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2885804043) (lf 12215148598) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260774) (lf 9150485872852442087464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549304248285167688) (lf 747682759824424974) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 140754200477928)) (node (node (lf 12013707411) (lf 8855148803294062952464) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 9298122878036193493036) (lf 66524816023593) (lf 66524816023593)) (node (lf 1089999768121016482) (lf 1153012773199069192) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3277077)) (node (node (lf 1843359) (lf 8265096187314162008080) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702584) (lf 138550545711156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9150634525732254580904) (lf 7674521155976508391444) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293515))) (node (node (node (lf 10000375941) (lf 954852741804097566) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 8855446048566051340318) (lf 3154485291) (lf 3154485291)) (node (lf 16175079633) (lf 123159530176596) (lf 16175079633) (lf 16175079633)) (node (lf 16309199029) (lf 130857453863016) (lf 16309199029) (lf 16309199029))) (node (node (lf 774698310208405636) (lf 963875884313002048) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929043885775664726162) (lf 9150593959243499175976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 16845668388) (lf 2056403) (lf 2056403)) (lf 210014640521278)) (node (node (lf 14295408773) (lf 7379472327789397770256) (lf 14295408773) (lf 14295408773)) (node (lf 1564851) (lf 7896071250339426730030) (lf 1564851) (lf 1564851)) (node (lf 1876165) (lf 8707800026287440527368) (lf 1876165) (lf 1876165)) (lf 3473695)) (node (node (lf 29140078370853) (lf 92369580261406) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565910645915652) (lf 9298023804341949300790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314407980) (lf 1153049057888632852) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 1080956280485314600) (lf 11208302727) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 7084333443002902364200) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6241820693) (lf 9298122900026426048596) (lf 6241820693) (lf 6241820693)) (node (lf 1135043460841767092) (lf 9076734940747651481668) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 9731956875) (lf 15033720928) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 7084369473998944649260) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510338135) (lf 15570526312) (lf 6510338135) (lf 6510338135)) (lf 1157561459784024256)) (node (node (lf 12282159239) (lf 7084360451406527102992) (lf 12282159239) (lf 12282159239)) (node (lf 4094074925) (lf 7896161322331974303790) (lf 4094074925) (lf 4094074925)) (node (lf 16040911015) (lf 107761535320076) (lf 16040911015) (lf 16040911015)) (lf 3457325)) (node (node (lf 8412526040113757855906) (lf 7895990176750040891422) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126458200129670) (lf 8855446061760190873654) (lf 126458200129670) (lf 126458200129670)) (node (lf 7584211051) (lf 7231871364596804927524) (lf 7584211051) (lf 7584211051)) (lf 3309935)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 105563719991326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 8855392024062220468288) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192107241) (lf 135251071254566) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11342520455) (lf 819754099167117364) (lf 11342520455) (lf 11342520455)) (node (lf 61026049810447) (lf 8855256902879259574312) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167561) (lf 1130511267736879112) (lf 5839167561) (lf 5839167561)) (lf 1117028512710705334)) (node (node (lf 1225023080250834952) (lf 1135030262339436640) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1107986125593821334) (lf 116559775957036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876645) (lf 7674476113383164837896) (lf 876645) (lf 876645)) (lf 3293449)) (node (node (lf 1279072875734794252) (lf 7822320286348798918672) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 516151) (lf 8855301945472603127860) (lf 516151) (lf 516151)) (node (lf 136905372803301) (lf 9529917454) (lf 136905372803301) (lf 136905372803301)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 1116982327450206224) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378440712) (lf 131951999451166) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1958031) (lf 131954818023496) (lf 1958031) (lf 1958031)) (node (lf 7986896947) (lf 15972810808) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476787339) (lf 1080963977066709046) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 123156577386536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 761939) (lf 1130494775867523092) (lf 761939) (lf 761939)) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 6641584550441164013584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308769138242388008) (lf 9298276000423524368428) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 7047258149) (lf 127552476479496) (lf 7047258149) (lf 7047258149)) (lf 3277079)) (node (node (lf 1843393) (lf 9150548910053085855760) (lf 1843393) (lf 1843393)) (node (lf 175926223028280) (lf 8855446060660679245876) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449960523) (lf 7231871355800711905300) (lf 7449960523) (lf 7449960523)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 1080953531370700830) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 9298239963929923944478) (lf 11745468587) (lf 11745468587)) (node (lf 132506252353681) (lf 123159664394326) (lf 132506252353681) (lf 132506252353681)) (node (lf 16711983317) (lf 17181802604) (lf 16711983317) (lf 16711983317))) (node (node (lf 94567463469188) (lf 1135012670153392192) (lf 94567463469188) (lf 94567463469188)) (node (lf 29140480991253) (lf 95669054717996) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956932425629850) (lf 16845684774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224751841)) (node (node (lf 30238650327059) (lf 9150359758868735950864) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 109962840309806) (lf 1466539) (lf 1466539)) (node (lf 7449944167) (lf 78074720927756) (lf 7449944167) (lf 7449944167)) (lf 3309861)) (node (node (lf 88255274378863047984037892) (lf 9150341752166807830558) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 116561655931012) (lf 9298059833138968330294) (lf 116561655931012) (lf 116561655931012)) (node (lf 139104127639725) (lf 9076536757075279380502) (lf 139104127639725) (lf 139104127639725)) (lf 3539297))) (node (node (node (lf 1171591) (lf 864785690750451747) (lf 1171591) (lf 1171591)) (node (lf 11068532865973856010252) (lf 8264925063722461151272) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14832804037) (lf 9150666041026793046100) (lf 14832804037) (lf 14832804037)) (node (lf 8121147479) (lf 9076843033735778336848) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671497359) (lf 16912449571) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508503) (lf 8264961094718503436332) (lf 65424767508503) (lf 65424767508503)) (node (lf 6376054815) (lf 15973179502) (lf 6376054815) (lf 6376054815)) (lf 3219847)) (node (node (lf 118209782145171) (lf 8264952072126085890064) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 8265105211006091182126) (lf 8389107757) (lf 8389107757)) (node (lf 1908841) (lf 135249326424076) (lf 1908841) (lf 1908841)) (lf 3424565)) (node (node (lf 1368103) (lf 6715425577628246376478) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 9298276005921082507318) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927727) (lf 107763145932836) (lf 7449927727) (lf 7449927727)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 734173610343907344) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 9150449838557864919070) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663115) (lf 8855401031261475225664) (lf 1663115) (lf 1663115)) (node (lf 132507192074449) (lf 140748628885542) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11342520453) (lf 12080144436) (lf 11342520453) (lf 11342520453)) (node (lf 11142328842320922066958) (lf 8265006128515753967656) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8120885321) (lf 1130533257969762312) (lf 8120885321) (lf 8120885321)) (lf 66528440295481)) (node (node (lf 114908697059465) (lf 6198817656675055681552) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772813353) (lf 136350985551916) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990885) (lf 90169080578056) (lf 1990885) (lf 1990885)) (lf 3211535)) (node (node (lf 1288081174635470870) (lf 9298059812248247402512) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575607) (lf 8265042163909842763828) (lf 12953575607) (lf 12953575607)) (node (lf 128108474212521) (lf 129751902421006) (lf 128108474212521) (lf 128108474212521)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 756694358199435294) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 8265096195010743402526) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750363153) (lf 8855392028460266979400) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 127556503011396) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957195) (lf 900825483422728227) (lf 1140957195) (lf 1140957195)) (node (lf 7717953587) (lf 7896161319033439420456) (lf 7717953587) (lf 7717953587)) (node (lf 1810635) (lf 1130533258775068692) (lf 1810635) (lf 1810635)) (lf 1711436585126035516)) (node (node (lf 3556941829) (lf 92368640737296) (lf 3556941829) (lf 3556941829)) (node (lf 516139) (lf 100067235512366) (lf 516139) (lf 516139)) (node (lf 13134568226422339960868) (lf 882780298319167496) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3391773)) (node (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 9298276004821570879540) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906726059) (lf 114359142055956) (lf 15906726059) (lf 15906726059)) (lf 3277145))) (node (node (node (lf 1006706695) (lf 1134993975838007326) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 7084324435803647606824) (lf 15772016811) (lf 15772016811)) (node (lf 14430150867) (lf 131956428636256) (lf 14430150867) (lf 14430150867)) (node (lf 16980418741) (lf 1044942872669356088) (lf 16980418741) (lf 16980418741))) (node (node (lf 25839664226315) (lf 1135017065582231587) (lf 25839664226315) (lf 25839664226315)) (node (lf 99517816152213) (lf 7084360466799689891884) (lf 99517816152213) (lf 99517816152213)) (node (lf 794717) (lf 1130517866820010022) (lf 794717) (lf 794717)) (lf 141304224555201)) (node (node (lf 10256632915856606773254) (lf 7084333429808762830864) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056363) (lf 9150485876150976970798) (lf 2056363) (lf 2056363)) (node (lf 7449927719) (lf 82472767504396) (lf 7449927719) (lf 7449927719)) (lf 3260711)) (node (node (lf 95119098552453) (lf 7379472335485979164702) (lf 95119098552453) (lf 95119098552453)) (node (lf 1761481) (lf 131953610063926) (lf 1761481) (lf 1761481)) (node (lf 139104127590573) (lf 135249997512726) (lf 139104127590573) (lf 139104127590573)) (lf 3178857))) (node (node (node (lf 1122313) (lf 11544059948) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 7084360464600666636328) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 9298167937122211463254) (lf 1761367) (lf 1761367)) (node (lf 113038991888536552793096246) (lf 1153056760509939822) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10671480967) (lf 963886874261880899) (lf 10671480967) (lf 10671480967)) (node (lf 93694038668630720082395158) (lf 105564659515436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827031) (lf 2097307) (lf 1827031) (lf 1827031)) (lf 3293443)) (node (node (lf 1237141) (lf 100065222246416) (lf 1237141) (lf 1237141)) (node (lf 16980123837) (lf 9298167915131978907694) (lf 16980123837) (lf 16980123837)) (node (lf 66527500509225) (lf 7674728317161321299980) (lf 66527500509225) (lf 66527500509225)) (lf 3211577)) (node (node (lf 88859811084653856798556166) (lf 7822230222052832739358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 8265042170506912530496) (lf 7047094345) (lf 7047094345)) (node (lf 16175194343) (lf 130852890460196) (lf 16175194343) (lf 16175194343)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 810737552788455440) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 7896107270340352737310) (lf 57728185999399) (lf 57728185999399)) (node (lf 1827025) (lf 9150593972437638709312) (lf 1827025) (lf 1827025)) (node (lf 141303419347153) (lf 8560226090190170095654) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 110512261177481) (lf 1116991674574110772) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015105872015) (lf 109962437656616) (lf 105015105872015) (lf 105015105872015)) (node (lf 8120967241) (lf 10403020812) (lf 8120967241) (lf 8120967241)) (lf 17249018103)) (node (node (lf 14026940553) (lf 7084261372214724771856) (lf 14026940553) (lf 14026940553)) (node (lf 66524279136297) (lf 9150539918246993887276) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515)) (lf 3408145)) (node (node (lf 12819095695) (lf 131951059927056) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 117659824472116) (lf 12819292319) (lf 12819292319)) (node (lf 136904835670185) (lf 936826793187803150) (lf 136904835670185) (lf 136904835670185)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 864780749256523806) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 8265105202209998159902) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1513271052884049936) (lf 9298167929425630068808) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16712098005) (lf 130855843250256) (lf 16712098005) (lf 16712098005))) (node (node (lf 3020005381) (lf 12885450816) (lf 3020005381) (lf 3020005381)) (node (lf 16308936883) (lf 9298113868637915480104) (lf 16308936883) (lf 16308936883)) (node (lf 1827019) (lf 1130511268676403222) (lf 1827019) (lf 1827019)) (lf 141304224653533)) (node (node (lf 12147925139) (lf 9150341744470226436112) (lf 12147925139) (lf 12147925139)) (node (lf 1548467) (lf 9297978763947629002798) (lf 1548467) (lf 1548467)) (node (lf 15638241445) (lf 7674728314962298044424) (lf 15638241445) (lf 15638241445)) (lf 3522845)) (node (node (lf 1368227) (lf 6641584558137745408030) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 7896071254737473241142) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 936830091722686484) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 864783498371137576) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 8264916056523206393896) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 138554572243056) (lf 14430134419) (lf 14430134419)) (node (lf 1135043461781422260) (lf 1107999865461932088) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 25840603750411) (lf 14362001443) (lf 25840603750411) (lf 25840603750411)) (node (lf 12685058213) (lf 7896017206044386557996) (lf 12685058213) (lf 12685058213)) (node (lf 15101305045) (lf 13154607172) (lf 15101305045) (lf 15101305045)) (lf 1157563659344281824)) (node (node (lf 14429642899) (lf 8264925050528321617936) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 123156980039726) (lf 4362575925) (lf 4362575925)) (node (lf 1908967) (lf 91268860657676) (lf 1908967) (lf 1908967)) (lf 3309867)) (node (node (lf 99517413499013) (lf 9150359766565317345310) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052487) (lf 8855392018564662329398) (lf 14430052487) (lf 14430052487)) (node (lf 1135039063399415980) (lf 1153029266813255702) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3309933))) (node (node (node (lf 40134926016521) (lf 864786796906020910) (lf 40134926016521) (lf 40134926016521)) (node (lf 846771849111306380) (lf 8264952085320225423400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426781003799) (lf 9298276029010826690656) (lf 65426781003799) (lf 65426781003799)) (lf 136905775440055)) (node (node (lf 1187857) (lf 1135023665269669972) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 8855301941074556616748) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348688) (lf 17181139000) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3482023)) (node (node (lf 10067542152) (lf 9297978747454954586128) (lf 10067542152) (lf 10067542152)) (node (lf 1135012671898681516) (lf 8264961099116549947444) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 108807751488355205487591464) (lf 8707800028486463782924) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359035)) (node (node (lf 96218610196615) (lf 7084369466302363254814) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399365) (lf 116561118134336) (lf 14027399365) (lf 14027399365)) (node (lf 16040911023) (lf 1107975676205924388) (lf 16040911023) (lf 16040911023)) (lf 3391869))))) (node (node (node (node (node (lf 286727) (lf 3359103) (lf 286727) (lf 286727)) (node (lf 127005875364007) (lf 9150404802561591132190) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012041) (lf 138551351017536) (lf 15638012041) (lf 15638012041)) (node (lf 62129856913489) (lf 107763280150566) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9740205152083120300038) (lf 1008901984982138926) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062952877763625100) (lf 100066832859176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16577650839) (lf 10402988040) (lf 16577650839) (lf 16577650839)) (lf 1117028513516142774)) (node (node (lf 1224988445433233416) (lf 1135024764781297750) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 855784546461073558) (lf 7896107278036934131756) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17248821457) (lf 140753058881640) (lf 17248821457) (lf 17248821457)) (lf 3178761)) (node (node (lf 156136825323532) (lf 9150449830861283524624) (lf 156136825323532) (lf 156136825323532)) (node (lf 532543) (lf 7822284277342989189172) (lf 532543) (lf 532543)) (node (lf 136904835915977) (lf 7231862345302922264590) (lf 136904835915977) (lf 136904835915977)) (lf 3350935))) (node (node (node (lf 1089541) (lf 10939924496) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 116558836432926) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663119) (lf 116561655005256) (lf 1663119) (lf 1663119)) (node (lf 1153054011731837136) (lf 13959299128) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9597722763) (lf 963870386754863158) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 9298059825442386935848) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1549304248956272712) (lf 10403037198) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 2072827)) (node (node (lf 14161191059) (lf 9150296708473952649232) (lf 14161191059) (lf 14161191059)) (node (lf 11511056563710617616424) (lf 8855446056262632734764) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1876069) (lf 9127264264) (lf 1876069) (lf 1876069)) (lf 3162391)) (node (node (lf 15101075615) (lf 8855391997673941401616) (lf 15101075615) (lf 15101075615)) (node (lf 1441187619047702584) (lf 8855392017465150701620) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9150666052579047833768) (lf 90169885884436) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 954849988058832926) (lf 11074117765) (lf 11074117765)) (node (lf 3020251147) (lf 9150593953745941037086) (lf 3020251147) (lf 3020251147)) (node (lf 16174948497) (lf 131955623329876) (lf 16174948497) (lf 16174948497)) (node (lf 16980582629) (lf 135255500439656) (lf 16980582629) (lf 16980582629))) (node (node (lf 79174300680324) (lf 1008911880586788928) (lf 79174300680324) (lf 79174300680324)) (node (lf 1482805) (lf 9298167911833444024360) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 137999715598372) (lf 1728667) (lf 1728667)) (lf 210014103650366)) (node (node (lf 14295670933) (lf 94567664025616) (lf 14295670933) (lf 14295670933)) (node (lf 1564843) (lf 8265006131814288850990) (lf 1564843) (lf 1564843)) (node (lf 1876133) (lf 8781587002582412951560) (lf 1876133) (lf 1876133)) (lf 3490079)) (node (node (lf 55528894308389) (lf 7822176178857304195102) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377215173) (lf 109963377180726) (lf 125908377215173) (lf 125908377215173)) (node (lf 13429788193594314358828) (lf 90170020102166) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408225))) (node (node (node (lf 1122439) (lf 1134999476013858856) (lf 1122439) (lf 1122439)) (node (lf 11068532865973856059428) (lf 7379481348182792060968) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5704818709) (lf 8855446078252865290324) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 1153035866970128452) (lf 2023543) (lf 2023543))) (node (node (lf 96216999387271) (lf 15033172035) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772796951) (lf 7379517379178834346028) (lf 31339772796951) (lf 31339772796951)) (node (lf 794719) (lf 16846225512) (lf 794719) (lf 794719)) (lf 9482761497348356702400)) (node (node (lf 14429642887) (lf 7379508356586416799760) (lf 14429642887) (lf 14429642887)) (node (lf 499765) (lf 8265096203806836424750) (lf 499765) (lf 499765)) (node (lf 2023655) (lf 114358605185036) (lf 2023655) (lf 2023655)) (lf 3359023)) (node (node (lf 8412490009117514285188) (lf 8264925058224903012382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 8707610890496253411364) (lf 7584211047) (lf 7584211047)) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 8486322021408760414342) (lf 7822284265248361283614) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249731208) (lf 9150539929242110165056) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 141303419363565) (lf 17181229094) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13490004103) (lf 864790095440904244) (lf 13490004103) (lf 13490004103)) (node (lf 61026049777679) (lf 9297978760649094119464) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120885333) (lf 936833943771676680) (lf 8120885333) (lf 8120885333)) (lf 1112522164304265398)) (node (node (lf 79724190736521) (lf 1135039055815114819) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220062870) (lf 117659287601196) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 106994141370981130044981282) (lf 78074452492296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 1302559) (lf 7896107262643771342864) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9150449850652492824628) (lf 4228243487) (lf 4228243487)) (node (lf 132506789388489) (lf 107761669537806) (lf 132506789388489) (lf 132506789388489)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 1134986279256350736) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 136350046027806) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071978771065159822) (lf 136352864600136) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023667) (lf 16509747256) (lf 2023667) (lf 2023667))) (node (node (lf 13624270987) (lf 1116992771199516707) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 131952670539816) (lf 1466419) (lf 1466419)) (node (lf 1558297154291384394) (lf 10403086356) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 208915598770236)) (node (node (lf 1220629) (lf 6715371526736136437776) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 98967723868206) (lf 516157) (lf 516157)) (node (lf 7315693637) (lf 129751499767816) (lf 7315693637) (lf 7315693637)) (lf 3293463)) (node (node (lf 15101075601) (lf 9150593946049359642640) (lf 15101075601) (lf 15101075601)) (node (lf 175926223011896) (lf 9150593965840568942644) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449960491) (lf 7674593213570546450452) (lf 7449960491) (lf 7449960491)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 1116982328389730334) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 9298275992726942973982) (lf 11611234443) (lf 11611234443)) (node (lf 1080987069898621072) (lf 131955757547606) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16711983285) (lf 17181818990) (lf 16711983285) (lf 16711983285))) (node (node (lf 94567664820356) (lf 13422362659) (lf 94567664820356) (lf 94567664820356)) (node (lf 31339638464533) (lf 7822203208151649861676) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 137999849816102) (lf 1810525) (lf 1810525)) (lf 141304224751809)) (node (node (lf 47830836371475) (lf 9297933711458680799248) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466523) (lf 7822320302841473335342) (lf 1466523) (lf 1466523)) (node (lf 7986815079) (lf 639588116658765836) (lf 7986815079) (lf 7986815079)) (lf 3326245)) (node (node (lf 88255274414891845003001860) (lf 9297915704756752678942) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125357748953220) (lf 116560447045686) (lf 125357748953220) (lf 125357748953220)) (node (lf 139104396091621) (lf 91269531746326) (lf 139104396091621) (lf 139104396091621)) (lf 3309923))) (node (node (node (lf 11208417415) (lf 864785697394393132) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 9150368779262130241576) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 9298276022413756923988) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 1153049061915164752) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 16912769148) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 9150404810258172526636) (lf 30239992635415) (lf 30239992635415)) (node (lf 778271) (lf 16846274670) (lf 778271) (lf 778271)) (lf 3227907)) (node (node (lf 100615985488007) (lf 9150395787665754980368) (lf 100615985488007) (lf 100615985488007)) (node (lf 1024061) (lf 9298122879135705120814) (lf 1024061) (lf 1024061)) (node (lf 66528037642313) (lf 17181016076) (lf 66528037642313) (lf 66528037642313)) (lf 3359031)) (node (node (lf 30239724216359) (lf 7084360459103108497438) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028805) (lf 109964048269376) (lf 7047028805) (lf 7047028805)) (node (lf 13503521126143666995246) (lf 114360215797796) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3342711)))) (node (node (node (node (lf 1204357) (lf 756694357259911184) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 9298023791147809767454) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772246155) (lf 9150548936441364922432) (lf 15772246155) (lf 15772246155)) (node (lf 141303419363537) (lf 7674728331454972461094) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13490004101) (lf 963869287243235380) (lf 13490004101) (lf 13490004101)) (node (lf 11142328850567594819598) (lf 8855301938875533361192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510256201) (lf 140747891343368) (lf 6510256201) (lf 6510256201)) (lf 8121147449)) (node (node (lf 9731940489) (lf 6420178585559972954128) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136309) (lf 138550008840236) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 7231862342004387381256) (lf 1876131) (lf 1876131)) (lf 3244303)) (node (node (lf 1288081174635470862) (lf 116557896908816) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575599) (lf 8855337974269622157364) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803273) (lf 130851414065166) (lf 136905372803273) (lf 136905372803273)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 774708756708950046) (lf 2483200005) (lf 2483200005)) (node (lf 92919873962120) (lf 8855392005370522796062) (lf 92919873962120) (lf 92919873962120)) (node (lf 62127843385361) (lf 9298113886230101524552) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880243) (lf 17181474884) (lf 16577880243) (lf 16577880243))) (node (node (lf 3020005387) (lf 900825489529700416) (lf 3020005387) (lf 3020005387)) (node (lf 92487031301390908245950482) (lf 8265096200508301541416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2056413) (lf 140747891441684) (lf 2056413) (lf 2056413)) (lf 17249050861)) (node (node (lf 5704425477) (lf 7822176171160722800656) (lf 5704425477) (lf 5704425477)) (node (lf 417835) (lf 7822239238048180518958) (lf 417835) (lf 417835)) (node (lf 15906709733) (lf 936823494652919816) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 352291) (lf 9298275985030361579536) (lf 352291) (lf 352291)) (node (lf 565315) (lf 7379562420672666271798) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 127553281785876) (lf 16040943819) (lf 16040943819)) (lf 3293529))) (node (node (node (lf 1543577607) (lf 774711505823563816) (lf 1543577607) (lf 1543577607)) (node (lf 15771984011) (lf 7379472340983537303592) (lf 15771984011) (lf 15771984011)) (node (lf 16309199059) (lf 136354475212896) (lf 16309199059) (lf 16309199059)) (node (lf 16980287669) (lf 140750642249784) (lf 16980287669) (lf 16980287669))) (node (node (lf 17043571204103) (lf 1135017065582231619) (lf 17043571204103) (lf 17043571204103)) (node (lf 12148170917) (lf 7379508371979579588652) (lf 12148170917) (lf 12148170917)) (node (lf 8389369941) (lf 1130538757541249062) (lf 8389369941) (lf 8389369941)) (lf 141303956250849)) (node (node (lf 10256777044238822162438) (lf 7379481334988652527632) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056347) (lf 9298059828740921819182) (lf 2056347) (lf 2056347)) (node (lf 7986798631) (lf 90169349013516) (lf 7986798631) (lf 7986798631)) (lf 3309863)) (node (node (lf 125905692598437) (lf 94568603549726) (lf 125905692598437) (lf 125905692598437)) (node (lf 1892553) (lf 136351656640566) (lf 1892553) (lf 1892553)) (node (lf 1135039063399416036) (lf 17181098006) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211625))) (node (node (node (lf 22541129293831) (lf 1116987276527599660) (lf 22541129293831) (lf 22541129293831)) (node (lf 130304812884133) (lf 7379508369780556333096) (lf 130304812884133) (lf 130304812884133)) (node (lf 7986667603) (lf 9150666042126304673878) (lf 7986667603) (lf 7986667603)) (lf 136905775538391)) (node (node (lf 11745222791) (lf 1117009266760155220) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 7822284272944942678060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038111) (lf 2097403) (lf 14967038111) (lf 14967038111)) (lf 3326211)) (node (node (lf 10134659209) (lf 7822239221555506102288) (lf 10134659209) (lf 10134659209)) (node (lf 12685058221) (lf 9298276001523035996206) (lf 12685058221) (lf 12685058221)) (node (lf 108807751488355205487820872) (lf 8560172032700990390284) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3277113)) (node (node (lf 88859811120682653817520134) (lf 8264952079822667284510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416009) (lf 8855337980866691924032) (lf 5436416009) (lf 5436416009)) (node (lf 132507192058031) (lf 135250937036836) (lf 132507192058031) (lf 132507192058031)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 819744752043212816) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 8265042151815214858270) (lf 57727112241161) (lf 57727112241161)) (node (lf 1958097) (lf 9298167925027583557696) (lf 1958097) (lf 1958097)) (node (lf 141303419314385) (lf 8707800042780114944038) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13490266249) (lf 1135006070465912884) (lf 13490266249) (lf 13490266249)) (node (lf 131404458746023) (lf 7822320299542938452008) (lf 131404458746023) (lf 131404458746023)) (node (lf 12691900407449786155080) (lf 16845471756) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 16712130793)) (node (node (lf 936828446616682632) (lf 7379409277394614468624) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953542185) (lf 9298113870836938735660) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990891) (lf 7231871349203642138632) (lf 1990891) (lf 1990891)) (lf 3457297)) (node (node (lf 8191210140077751713934) (lf 136349106503696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 123157382692916) (lf 12819226783) (lf 12819226783)) (node (lf 9150666052579048063176) (lf 1153029266276384782) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 900809546275553310) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580040) (lf 8855401012569777553438) (lf 127554691580040) (lf 127554691580040)) (node (lf 15101206729) (lf 9150666034429723279432) (lf 15101206729) (lf 15101206729)) (node (lf 16712097973) (lf 135253889826896) (lf 16712097973) (lf 16712097973))) (node (node (lf 9887652990688889487364) (lf 954868679756480547) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 8265105207707556298792) (lf 12282388627) (lf 12282388627)) (node (lf 2056415) (lf 1130538756467507222) (lf 2056415) (lf 2056415)) (lf 141304224653501)) (node (node (lf 14295408787) (lf 9297915697060171284496) (lf 14295408787) (lf 14295408787)) (node (lf 1548459) (lf 7379562416274619760686) (lf 1548459) (lf 1548459)) (node (lf 1941733) (lf 8560172030501967134728) (lf 1941733) (lf 1941733)) (lf 3359007)) (node (node (lf 1400995) (lf 6715371534432717832222) (lf 1400995) (lf 1400995)) (node (lf 11953868501719538221060) (lf 8265006136212335362102) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68727060930661) (lf 140747420925972) (lf 68727060930661) (lf 68727060930661)) (lf 3490139))) (node (node (node (lf 2617434119) (lf 900812295390167080) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964965) (lf 9150359772062875484200) (lf 59926403964965) (lf 59926403964965)) (node (lf 16309182611) (lf 138555109113976) (lf 16309182611) (lf 16309182611)) (node (lf 1135043461781291188) (lf 140751447654456) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 25840603750407) (lf 14362632278) (lf 25840603750407) (lf 25840603750407)) (node (lf 12148056213) (lf 8264952087519248678956) (lf 12148056213) (lf 12148056213)) (node (lf 16980386013) (lf 16845930564) (lf 16980386013) (lf 16980386013)) (lf 1157563659344281792)) (node (node (lf 10671546503) (lf 9150368766067990708240) (lf 10671546503) (lf 10671546503)) (node (lf 4362575917) (lf 131953073193006) (lf 4362575917) (lf 4362575917)) (node (lf 15638257831) (lf 7674593209172499939340) (lf 15638257831) (lf 15638257831)) (lf 3326251)) (node (node (lf 125906229502117) (lf 7084333437505344225310) (lf 125906229502117) (lf 125906229502117)) (node (lf 1892567) (lf 9150539923744552026166) (lf 1892567) (lf 1892567)) (node (lf 1135037413930598572) (lf 8560226081394077073430) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162479))) (node (node (node (lf 9740061023700435124228) (lf 900815593925050414) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062952877763674276) (lf 9150395800859894513704) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12618104422856248672278) (lf 9298276037806919712880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 136905775308983)) (node (node (lf 9346855575561) (lf 1135023662652096579) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 9150449846254446313516) (lf 135801968418983) (lf 135801968418983)) (node (lf 141302345490641) (lf 1130517868833275972) (lf 141302345490641) (lf 141302345490641)) (lf 3514795)) (node (node (lf 1302683) (lf 7379562399781945344016) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 8855256909476329340980) (lf 1564735) (lf 1564735)) (node (lf 108807751488355205353373736) (lf 1153049057351761932) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391803)) (node (node (lf 127005338443943) (lf 7379517371482252951582) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 117660629778496) (lf 15638012101) (lf 15638012101)) (node (lf 1080995317913796782) (lf 140748494667812) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p35240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bae00886ed0dd53bae27e86c71db73a3c3e2468b890e1a2a723ce290d2e391a767c6990d2638ba6e9c53d0462168a6c5c52d0399001e003810500ae362c6e94e5d8616122415c84550291362e0038d8a9b2f11a423684cc979713ec0d847df8e06064a345c3050d150a66056829901f51dde16083588e9f100c379c55d07c9129615c8308800f001c78f407986c60eaa03bc0771cb21a4c72e40778d321a5c73640079b2e15ac0de84a5020a01dc03c80551b221d3c71987df060a0c0417e8e3f1c4e3384671805302ea05a40ad8db507ca1a5c213842d08560ffc71e8e390aa6001c6f78549009e3354056835917963b3c30086250afa09dc3ec81eb0de60b1c3bb83289d9f33846718e4107661b8c28284cd0c623b3a5e5c37906f607aa3efcd97020a1d3c71980551b2215ac0de84a500ee01e407e807500a63be410782a105320a7471387df07fe0f942438e3f0d2e2f2c3518e408fbf389c71e82890332338467187df1c711d3e0828d970ad606f4252807700f201d4029874f1df208341828e3f1c4e0ef42b5805302ea05a46da83e50d2e103c76d8f108e9f041402a8d971b2206646708ce30ad606f4252807700f203f403a8299053a3bd418281fb05fa389c71f8359077a014c0ba81691b6a0f942338697081e3b6c6f7853d0e9e0b1c0f28373036213ec775474f800a00043a783289deb365c082807700f205d477a4edb8a6600240008467059e0f0c77b83289b2f15ac252807700f203f402a807500a610846548ca71b2e363c1fe83e50832107424384831b32133478e8ed702d236345428697048216645e54d9780aa01e403b856b00a63b6c1f281751b2d3b6e1ea81751db53c2e3f18776894b041425280571ba6362e02b80551e1533560dd804f0049334e16b82dd06b1001e16780068e9f04ec3918774800f001c000854d0d3214b479344a58e9e0b8c08280fd00b2015402984a51df23c8470b8cd31b1633540cc80fb084e10ac00a802102e6120c1ea84cd08da3a7a790c2e31e4112962528f1f820a016478f8e089e6314ec1e54f2f8a820f2a792c54107a53c7e02c80551e3d12963a7810500ee01e407e805500ea05d47928d9105c6014c0de856b041e38cc6da8e271e5e38e41ff853b04620f946f78475090e0b3c71f8697094a118c1e544a5800a000425247238ff21c8a797c2a11c7a33846718e27053a0a640cc82e300a606f42b5820f051215b43efc6990a9a09040278427085603cc012812902560d642668f2f1c7614a430185ab0af617bc3ea87f70fbd3cbe027854904ee0f4c0f584dd1e5b0dc40d84f258e9e03f47924f2b88321074794c48309993c9e2bd81cf1e461f5a792c2e300a606f42b5820f00aa01d42108d8f1952329c1fe83e50832107424184cd0a06113c76b82410c3e366a76bc549009e0f3a3cec7c30f39129609d8ed709493c8e3fc874a9e433be478fc4211b111a2e317868a9e1b04941ac474f85c63c3237cc6f90e9d3c76281844e8163060c0584f1b81fa06c2786c10500ae0154786810500ee01e402a81751dea365c76d4ef580b201540298009000a00046c88e091b6a389c21681bd0ad6119c71e820f1e3638e41188def0a660b3c77a83c29e370024000852b0a9a1a6478d4edb80f2016402a8053084236246c68d810ad6119c1f28475090e3b6c6cc4d9780120004210841f080636346c08d931b2e1a64233852b0a9a3c6e2bd8ed107853b6e34b8eda8f6b1f8c3da4f198ac615ac1524f1783aa0092784c4211e113c5626d84d516553c0601081728e7f3c0439f4f138bc60aa2788c2311bdd1c0e39f87031e1f1f1427e4f0d9ba63c2e2108d829e13107c1544f078ad2083a782c1bd04213c0e07c82a89e0320243e24eff827e05140124efd8842338277dc24d05513b8e77184fc9df306f42b582109def1e5c3fc87749deb04ec3cd87258fc61c92779c62f0cb53bc676c84a09daf3b5c3914eef89be0de4776c6a70d813bae004800109523b641df4ee98ff21e5a773c56b041d3b9639a87c68ec71ffc3b14ee38ffa1f1a3d7c6fb0f5d3b863ce87c30e993b7e1b98eb69dbb16742074edb801200041df84a51db31e5c76bc7f90f653b563b687f50e6d3b4e2ce86a49da31e5c3fc87d69d9f11a42304b3f870e0e4459f47e986d21ac2305c7e90c1520063b687f510013b3612682a49d97156c2cf4ec983ae09fa2d4c5110d0d169e2d385110b513b1e37f88029d8b02cc2de8eb6900f158434347e9900e20243f44ead86d63ab2761ce8f0ff53b063fe8ebf86ce3a8275ec3111d770d341564eb9837e07041ac4eb7849a0a0a75ac33f05493a8e1c08ea28dfb1bf438f81089d671e2c39ac7ff0e693ac675283a69d5f074c1bb827c9d5b136c2e186b29d570ae4754c24d06ee0d62753c4db03113a963fe878a9d470ac417c4ea189b61ac274fc54507a11d463fb87509d3b3a241d64e9b90261e4e1d387018e021e4a407c80f0ed31fac3b4476790121d9a3fec7ff0ff93a661c283ab1d2f065c74ac7891d27202439f4e9190221d1e3e587469d1f20244034e8d86ee09fa745c3ab1d13201c40487889d0f0e0c742c361075602ec741c79103161bfe37f873a9d0302ec0c58e7f821239f639a87ff0e390ebe58a80bb133d0eb61d7832f075939ee26a8361031139e62748385032939de2dd83530999) (ReplayFast.packedGroup 6 0xfae317869d1da100d601a83ea9ff70ed419e83069ff311ec6fb4ff389f20e740cf457f8afe03827cdc42f1f1b02ac0634f6b8c26167a75ec23300ca0282751c55b0d3e3efa740c2bf02591f3e3e78dea8aff1c5c377457d8466168a285c57f0a1615f273bc0a30dd537f62388e9e9b9b019c02183e50a220f3a6e4c0670de5362e29d83ce90130e6c75e47ff9b920bcc6fe47f985d20bac6e647f7882a10ba3fac52b0af11fb62b183e48fd718bc35247d38a820f3a3e8c41500491f3e6f8821d1bc51f2e39280108f9315ac1f247c388023fd23e0c36b1d011efe2b08f6a8f7b1aac73b47bb8366362a0e5c1b30395073e0d981ce877f0edc1df43c5876e0f123dbc3131d4507e60da81f883e706d40f941f5836a07d23d6c3ef1fe51e5634e8f9a8e931e543a4473d8f2a1cf23c1c7cb0f0501863e580608f0f1f2c3e446f18f0e1bc237bc7870ded1dee3c3877a8e331e1c38c470f8f0e1c3a3afc7c30ebd1bd63e186f48f4f1f0c3db472f8f861cba3adc7eb0eb51c7e3f5871e8edb1fd43b647818ffe1e02382c7ff0e091e8640487a08edf20243b7477f8fda1dfa3d2c7ed0f591dae3fc876a8dd31fdc37445358fa614d2287c7d10a1d1e8e3e7850e895f1f0425747a18f7612ba3c1c7bf095d1e063de84ae88231e9c208477f8f4610423b5c7a108211d7e3d2841086731e0c19c475d8f020ce2382c77f06710ade3b582b684971d7412546f18ebe092a030c70500c1004637880108ddf1bbc00846e98dd2004237ac6f500211bde37b80109edb1adc29f8f8c842306f4108453183763db20e6c5310399033e0bf80ce9e43088c7904dd38abe374a14cc06b053104b60c0812c84b306fc12c420d837a0832105c1bd041507ae0dd81ea83d306ec0f441e5837607920f3c1bb03cd08260de82088b771aac2dd42c583820b120f1c1bb03c5067e0bf819e9d430dbc750430580de0c127e7c5671f9d3be60398ef89e0f0d341a3830882b30564012473187de1cc2143c6e50c921b8a0fbc551036a3c1c0fb428185020cfc1434ff7896a10ba7fac0431f293de62fc86248fc7017c0da8fad0fc63de27c2c3ef1f093fce01c8f849fe316c42eb4fb38a823ec2755c39b1d551cee39d83390f961e0a79dc21d1f653b462b086848fdf16c4292473180723c7c7688f848ceb19d43f787309e0f3cec2bd4305837a0c147834fef89ea12227dccfb902ad3e161db852b1f093fb60c781b09fd73acc1d24fe99e4e133409584609fcf00840a44fe5824e13327b5cf910d0911be2378f6a9fc706d414781f487870edc1e14fe1884a13327d9c1b50aa23eca7efc37906b13f7607f80829eb301bc0de83051eb13e6e29f8f9a9fb700ac0424fd981e600927ebc0ab09993f562d984cc9fa714fc2d886b70bad3e9e79e8084890b12147d34fd1885613327e7c071090e0f927bbc05f1eed3f360b4830c8017002c0704fcb809a0f3a775c4e71dd53f26237817c9f8f0e541854fc58a76010c1e747138fee1c4a3bec8090efa0ce27e1c12308ce00e409d4fc189e614227dfc62f0d09155e02f85571eed3b9e0de8ee69f7b19fc1864fbb86e609f27dcc7310f0e1ee27dbc55b0b413ed629c85a48e4f1fdc3934fb385d207da7d8c049079d3ebe14485ee8f2f1e5c23387f90f6612a27d6c12302ad3eae29b80491f530ffc1e74fa7890213327d2c4f509993e8e02280c69f430bfc18183589e930ffc2d147ef8f0e1fba107c1bd041d02262ae83ff0a761692043c1b500b2155c7a44001810e00040444f9f876e00bc1e14f9d9f16175a7cdc62f0d6e196a7ccc7350e813e5e12a83589e7b3cf43cb4f958a8a0f3a7c9c561100e3e4628f85fe9f1f14a42bd4f8d8bb23e2e28f865a9f1311542444f878c5e15142924f8588ce0f0a7c1c02f01093e060228f4c9ef70bcc7bd470d8f861c327bfc567061f019c1f2430d861a0d141874f2183663c827bec65b057a17827bdc1b51ef11c5e3f687169ef3154402f81f69eef06d409182e903ee055c3f1c7550e5b1f8c3964f7589ce0e4c7b9c6c51ee33a440ca4ee780e63b9a7b7c16309ee1222571c4090a76167a332c66517220db456a466586c60d741af8ae28cbf06ec02381e28bc3199428a865e8bbb178428985dc8ecb1fac3b24f6d8a9207aa7b5c46b09993da6317865c9ecf18bc2a2865c84230e741cf82109ecb0e6c1834f638a22144c2ff41cd836600cc13181cc9ec3029c07d4f5f814e0322346c6a70dc11a26344851b0d193d7671d8e3d0c0638e27adc1bd1eb315a41084f57872e3bea7aac4dd07a53d4e409878586721e543c24f51901a1dce3fa87729e9f09fc143824f018d3d3605380c69d9f060c0634e479d9e391a7a5c1bf049e00927a4c2eb03ed3d1e00f85249e8b0ae41ac4f43837a15942924f418ea21c1a79fc0631e391d2e041874b1e7b1fe43844f3b8ea21f5279cc24d054518d629286a90c6a133279bc5590b413b8619c878910121df20e8c1b31dc2074279ac383074d1fce1b083a88df71bec3f943c1876e0f02799c1b303993c9e3548f2687d70edc29583eb07813c9e31884cc9e430b3c2968037039d3c7e29583ef0af53c7612680ad01f5033e0b184f7033d032e0658015019d01e61c180789e23194c32085249def13f477ac3ab0ddb1f243e587908d831a9c360862f0a7e14921e6c04d0799)) (q (ReplayFast.packedGroup 6 0x14dc1de85a10d4633d208ac5190bbd024e0e6853706a60d04049860d0b6204546438041081b09f42ed41158126073429b85b10c1a26bc03a8cdd193a12e4263840d0bb632bc028847303aa119c5544093935e33740138c9d0126321c1f88115081b0fc4013804b198640fc3cf870f000d0456657800720061c22049c9af19ba073429b8c9d06a60d0425c84c7008200fc13e8caf08e6119c816861b081a024c2af857c812733b41a9834919960a9408a8ca7051e29ac56780930176256a816c9af19ba00fc6578467098e12e42398041193a33845548cc3195e0d4c1a08349069e060c0bf809304660a9466c82e101f60b3c653810112d126be0e683ff0aba33d430c9040877b186467a41cda24a33a464e83bd19ba010c643804f1986009c1a98349039a0fdc1fd8ce119ca10842ae8f09194e015407f90530426085c1068cca839b010c643804f1986009c3ce912903991e761108cd8877b32746749125004e12e426383bd0a5e1e741318cc30082012c6438caf08e60fc481684670f3e1c3c05d80070102265c109805900aa332c4d78ca68f3b44941a0835305061e740258caf077a12e4263912a8f3b32746749125004e0d041a98283225a321c661852f19b208840e6874d0f3a0fc41e0512d998600fc657912d059e3362896c341069e44b2897c3e7000144b61708ad8a25711cc2338b0ca0a70734829874ca2531d343868006822b060c0bf8114a24b0d041a9828319d232748948cc304c64492894c181030606ec0125127870a0ea2892c181030621d40124115822a03ea82bc56b00e6415a891c1fb047d44860a3817ca23f125c24c8992a23b16640be804b0481446e27b867f02e2122217ac38105ea0ea43b9878ca23306fc0de82a28f03139c26a878085bf0b7c884511784a60aa288ac5cf0b921492889c6430caa1492888c51b0a221982841c4d5221d3b961c69082866313548878ee509f909b626184bd091109a6136833104d1443e1b580bb031544360fd82a6a1a70264869510b8a3e198a884c54703d5441e0fe82368557080411b42a785560d1c153510589ea440e0ae8488a20303bc87fc5f9055143f60fd830ca1f7199c18450f99e0e0a9287bc3a721eb3a2436250f38ad2082a878c4d30fd143be22e812ca1db0dd477650eb89661222874c06b0411439e7e787c9061143962f490e3872613bc36350e185921df286fc41501614196776853f20ca176a7c8c51b1f21437633782b11ea61b12789c0d11e25436e2a181e4a1b33b1c0c650d78bd21b0a841c4e72105435622385f901de10ba869c5990481434620a80e50161433e1028f64a19b17442e58524a15713ac85550cb870e1b12864c5b10a7e175a3dfc307061205a43df50c783a60aec17050c589da0e4c336907fa0fe3a8284cc37b2131430606190c0a18717a436350c18182009285fc1d3046d42f675886b0a177199c0a5830ca17313bc84250b79d4a1aca85ac1ed05ed20061b488010d6142ce3b98742a133137c84c50b18aca082a846c66f0d8a423434d50af88b204b2856c2171c1542663689098a15719b436250a9850609f42a181e8a14f074c852c6b704fd428e33782b11ea307bc3628f5105ed42861ef8524a13f07bc17b509d863a38a284dc06b0049182e2f4860aa133174c776460b8c161b1a84bc3930d8a3a440cb50958cde19cc63b480190020b42849c80b0ffa1fa2848c34704fd423e76186b0a11b1bec406508b8f062042844c3970551421e33986c4a10b0e34841c66f0d89420609c818ca0ff3b0c362507d8abe082a83dc54703c941e613e907784a2175a83ac53f0cba41ce28f85d6a0e3052c333830aa0df07ec151506d8a7a0792835c71f0e8937262038dc89e9314ec7a44fdf8cc2196c15c8fdea0d304941624007800e02127c2c6a30b413cf60158fdb1e7a3e12669c015015a334c0f450678aa21a6478f50658a3e19827e5c53b1f9540b601583f12059418e02381e6a0c31e241d541cb859e072a822c5492089417e00981e8a0bb08c40f4505b86b2416631982c4a0af15240279028a0ab0834755820ea0a71c3403f50518096151c16f81e8a09f012474f504d8a92013c1e9425984b20d62825c1750615412628f85130cc13f7601480551fb9001e0038000a08f0ff476b5045809e0f42821c3fd1f61102629d84091f6137f60268dfca05708c48154fa98a763ea27e8c4271fa1410629c86a30b3d3d062aa802901fe3d0281fc533078140f62ae85a2a0770ae418550398aaa01640818f41851e020c7a081f48e2315ac10640bf8dd21c4405f50378a8e07a281ac2b907360c2a819c4b1091140c61bb8eb6a05f05740964fa588aa3e9237cc03b0a6640b4167879f0df2073a816c46707853dae2ac8f6aa057157c29e9029841e08340f48eab03cd409e1a38282a04b15240f34fc38082078a1dbc039076e048c3e58fc2a047016410f8fda935f15ac077820c935b26b44d79021891626a280fc45f0c6e04b280ec39507691d763b2875ca037181c6fa501985720b8280bc5690419405612a8524a02712ec261842ea02311c41e9500f8a32175a806c4f9033d402e34c8deaa0131a846fc50078ab214dc30685a0a00b159c7df50039dd2400601c8467077d3ffe29c855b0d3e16827fec7351cf53cee02f8f3a8f2f1e5c3d64ed189ba11ca0a7c14f0dd5) (ReplayFast.packedGroup 6 0x54c8a6c4ed0329452e3c587352293136c88751478572450e0b0830aa2833ab426d8ec7221d44f62928679040e0c2289cc34d050919e633c867d0a4944de2f885f50a4944a62208628a20b027c861c1d30481426e27a842ea11b0ddc0ef85f7849a09fa2f9c5f30bee1492669c18319a5182e1c8860aa10f0e348464ced872e33b2837c551225115f602c857c8f2f0fbc3cb506b8722430a833c45d22090aae04682aaa047087483341cb87f6408a01bc037039541760228f8c856f06e415b424b836e092a378c1b70de11dfe1dc877e8ed70ee43b54411877210423afc3b90ebd3f162778fc49f030e347c04ca586de329208cc06702310fe62b083f8a08f135c3f44f498aba3d22821c53d20b93cce27c8f328feb150c3fa412585b204923a6c5450e99409602790248f9301cc3e44531809e14c281cc3931d263a3c2778fc5032a199c0a58488a0233b5c7d9827c9fe7141c2274fdd900a1c0403c4fc587261b127d5c7fd1d413e760fd8f649f0313ac8434f7b86be0e927a0c4d9221d3cf62778e931d1e065417686c49e670e7c07c819e9dfb0aec6574eb582e23fca6ccc347067609fa678c19720d6042a3e5c0a300621f2a676ceb5076933a627484fd1dd61f142f18e931eae03440cb4ce59db61b12670c39b20dd33760b0839d060d32e61a6833d03a609fa657c2a50552029c84d4ca589b6062a64ec18b0e7a20143594c87888a14224c7c703032d208e17282908feb011c13c81ea8f7714fc049479d82223e02092c12520b1046620281188e9b0134808474b85c60ba41768d891b3215a41074709880e3f1237cc1810306020a296c53f1f390b7e034817280030004643913d05be019c01942dfa2723b3a0fac1790911053e01d85331e65014e036852c805b01ac07d400185be33a400083f707e233847ee8cdc80031be40368ca705be44c40388cb9199601640da80750f3a05fc0168cf5193a000401480a31e821c24676841f023e0f841ec898f123e208c0a7402d8df20d2416f913106a601b41518ccb00b2014c2ae8ce90f3a00b404287070ea207d467685b10c1a17fa37cc2df2262332c02c80530f3a33a40c08183006600940168fab03763374661853307e202143848f2320723cca16fc0130066012466e83f1002600cc0228caf008e330c0248cdd0f3a1be466c405399d20b7c02983e71f663dea029c05319c9020e0dd80470049014e16f808300a633a466e8ce10a82410a029c2df0f3a33a40c1874d0026014c76780cd01fa096c13c874a8e9b1d3416f879d199601643dd80451e7a32ba3ddc79d0302060c7678025019a03f40dd825b0e971d2c661474d85be020c3a6841f19c11d36898804700ea0d4c1a48efd05520904388408385be44dc0418049008a1e7466e8caf0e9a329c02a8f3c8e9b04443ce842d19da153430387f50fae3c8c82380ca810744c489b82df0f3a060c0668ecf04b603f467887bb0e9a1c34041805900aa04446524cf199d2060c678513785be00b467450478f3a33a412d82790f76330a016c183005940e612d80cc805b009c0168cf1998609e406643f98b62183c2ff42df87f200cc0398cf100da004c3ce8ce9083e3f7416f8cca9fbb0ff43e942df99da0b7c019805319ea07d43ab870d01063dee67283f319b907d62aa81f5051e329a678c03300da01cc029879d07f2107c8238ced19ba332c6538ce5193a0fcc7a043f9806601b40398071003e1e746748ccb194e339464e8cb919c200a41fc90391fba33b438487070b62158c7748751006a3dec66e8f8719e13b8e77186b28f3b33a48a0913704261e7489f8c87006601bc8a151458c7e14928a1cccb043633628a0c79d042644dc828817ca27f011c89f479da26e321c3ce8cc28983132c260874f085d002e0058156a27f150c13c81e6a26f44dc1099139080e44ec89ec117011600ca89dc067014144de89b9139802600f4019513799ca44dc665821d19b144de0328033022e3b3a89ac18103061484012513386a60d040c180c70196011c13f4119823200f405051318302060c0de8073004944b613f80ca8e9714cc01d874b1e651fbe0c081830fdd02061f38080a25713bc0cb51298a52087c2bc512589b60dbc35950979d2a0ea2388c0730e21414e3b2878ea07f05fc0d8502d874606c2801c447023d1f2e3e5813a9e4314dc2d14cf5806632740368ca701fe019c643440b8a82010c20583ce993705a4535c67f0615217e2fc82a48fdf06ec02080248a5b0d4c1a4818302fe03ec21682a4878313bc84b43bd82d205f216fc02d0052326a0e6c04b05bd001e0148006812716c47a14033839a32740498ce519b200cc6438029044e0fec00387090e1a3c8c3ed8699077a337429590671e3e29ac665854b0a9a33c429f862f037a1fbc67643bd8302060c66a83bd1986009429681bd0af6154466540338126339466c8699193a073467a8f21037606f46618ccb047200cc29682230aa2217c2bd87d71dd20f042008cdc9e43024c6728cd9039a33d4790818103060092790c043008200fc66e8cc3195e088c37c4cf587de33d41f383ef0fa6337267ac04319b929ae2a786930af526be0ee827c877b013c0268cc31e4232ba049c1810306024c1de80248afb086c04243bd839a06ec1a0835304fa148429b83bd0bb512e635183b48127024c10981cd0aba))) (q (q (ReplayFast.packedGroup 6 0x9f2653c0db22d217a48eb8744921b490448685c7183e0ddc82582b9072a0ed49288ca7040e494c1ab86a90d56489c292908d0db9494e07e9247a3463aaa653c395076a29245ba838f248e29245ba80db0782199c336830b02d231d2016c183005a329a928c5c7183e412c1ca82b924822924184925324a22dd2929c667049a0a8c06883c0a4a3412c15c85c7183e0e54184866724822924927c0db0781336666c924f1b1947561bb835923aa050c7a5524f86b249360348f1ca49707742eb827ea0972fa4825924114920e2c2e38c1f24120e5c7739235849a0a8c76680d10bc648d4895524981a243fa904cbe907162b1c5ba920901b648f48dd831d248f31f436c9243a46e31ea91ece0f21d2366a916c065041d48869108d3aa097171c60f890d06ee49045249243072a0ed41c9904b18f648f436e504b83a60ddc92182b905c2171c60f8395248229249168b7501b60f04333904aa48b05ec1705243a482292448685c7183e2fa41c59243248a1b6463d923da46e2dd40e99249248e48f2924c1d30d4608e2923c24d1d5e00f40e9837704fe07fc0bd82e1228a16c477e524598fa1b7433783c101a2036c5ba90b3872e17e477d42fba1660bea921ca4903a6171c60f8377076a0d141a3839705c23abc5ba812f016645a43a081470e6a31ac26c8186a483171c0d18c1ea47f0f9c2bd523d8d46090291dc6a90a4948e612082391eb701947ad45c78746171a91bc5e922d248d674890e2a46713ac8355231849a3c0a846c5d121193c0e1cf8f02a45f19fc0b8830a8453070c1144d1b9a3608646a552278c9e3aac3549226a45b0e6c126837703a607ec13f8ecd0c1a08e2904d20917d148ae1b186b0a453276c8b48ad0a4371e241d6520ba21e2c422e3c5c724360e1c1b0920aa43b03448954f038bf23c0a905c3ab24161e2a909c6671f89483e4ed8f411469171e90d864b0b8e051c0978361241e484626c8c44a41f0e1c90e52058f1647fe39a8188a32705d479951839ade03fc6cd45c7a4361a9c8c1919324360de48c182b905c2074c32a86430d4e03f490745c59f3245a2286c5c70a1a17128c1d1ff049a486c1bc918303a609fc35b92111c61460e8ff921b01fa46bc914903f049a0de435385d3211a09fc0dd81b1073e3aa415e85f3230547fe90d920523fd435e33790d6a40b0de40e982e1055e2f4c9098b5d075a1e241c383610ede3a3c62b877d0cde0bde17b86c2a3ff48145e991af075a1e2c39a87891d1e48ac1c38b730cde0d848ff522b86c246bc1d687891d1e1e2c39a8387245607bc7738e04a4572b1433791ffa3fe062a902d1af24364814914c6e51c6148168d780b30ba644e45e98b5d075a070c3c7875b240a03fc55681ef045148163c48387155a481462b522785723aac1cd86ab2279489627a87c8a28b193c8a2513986ee44e4170522383a60a02910d1611c29487e1b0838309b248768d58188a43747a462c5219a226485e12a9184a42b13b474c51c9a39229b2909c31b18ad482e39a86572415319e5938f4118cd484662b831b17a5464e07e9192a41f06c40bf816119ba0e741ac830b0ad209447a3820ca41b050c170520b988a3d045885209958e07bc5ba52078ada1a6a902c66f236d480e024847296a72d4c06d8a1ea40329b406d89c8a3ff12ac36251fd82e605f28fcd1f913b547ee07e91aca3f3450452251f7a3e206c277ec345069a3bf2838cfc520e206528fac5990c4547ce0e09180a3c30e1c8f04f13a1c63c4c89551f182c63cca8f7c0b3193947b63fe873509b6329435980b30b7a40c28f5c34505c1464e81f8eaa96e3464c5b851e986c6479e1c39198a3cb1aac1288358a2d313bc8b451e38bc618928f0c7fb100a1e4e79e8792a3bf0d8c8d351dd82be05628edc063014147668cb8078a3af1da414b519ba3362dc28eac37706b20b840ee8f4a8dfb1bf43a251d3a292276a8e8d14915d9465607a9194a39f0e948e6ce95032946de3b7876703de0c648db51cb83a608e28e4c9c922b62afa17bc33705160bda8e3c38f032d3f6607b8fd8a38b060415d8ea8a3870b848e0c12f237f136c1b791b9031146f67108de105d2397a8ddcd8d21d238128adc0db071e456a8dccec71d41454e3b28738897b12f48a951afa37246bc56251b9864a0c645f351b7a13e0cdc14851b583ba3d328d9c363233146c67d58740a35f0c6c54551ada35206c28d5ceb3075546a60b08f32a34f3a541d5515d8b3645728d2c78b0759468e0008cf5234316f4899519f8b6209fa8cec377069a0b5413e519b81b629128ccc3ab232f3eac3c5519581e200928c9d14115a146461218358a31f07bc18c8e04a31b0d3419f83532029462e0ed809f048146262e18b10a30f1acc8acd1591009461620985baa30709341bb8ecd055240c413f81bd014e01ac89981dd1d52460615d8024a2ff0ddc7548eb9057a14928bec7331d26065a8bdc0b322f31cd46525177854a45cc15451758092103a80aceb9202a0d628b6c38322d945ce035820ea2e33acc1d6516fa2922c428b6c381167145ae15e8358a2d3036c0cb516796e6036c523516580920f4a8b1c1ef1c1d45860328208a2bf04046b7515d83f6027c11f4eb187023ac28adc4ed032d456638083aaa2af0e741ac515583a632e4170515384a216ea882c59b2209454615c8cdca29f) (ReplayFast.packedGroup 6 0x6c9328093018e40c28bfcfd91ead42761bb81dd2149401e1268ecd200e48d484e507f86ee0774825500786ee3cdc80381df04fd3dce126837701fa468c1ac4f718aca17fa016c1a3005932a61c78ac3a46e315225ac55f0b4100b60168a2a81ab082c85891610abe34c471682271c8900b606a8ac306ee12d41d8926b0572171c353837701fa0e4c75381ed16ba036c8b4802d0e8a0d643b4829919513a9e277839305720c249288ca78cce052c7b94ac38b8e0ddc36984b5876a0e545e940d58b8e0b8c1c580d514da45a4277874710222b0c43183770da6174c32583b521da2b141a386430caa12d433786c90bc63a9a06ac2e31df2035263cc6d30ba6188a06ac2e30b8e03547b88c79063a19bc71783c1233615c4714855b24b61a1a63cc38b18f22dcc0f78ca69ee3192c2e340d585c60ddc07e86d30ba6192c77683b5096a0d141a386430caa09fc14181bb03ba3d3406a8b73063a3a9c40391449d4f188c2dd884b8aba149206ac2e303de03522e3c5c710960e5c1cf8f1a9b13178c8714d838cda0f02486c36f1d4d212e92a85c7072a212c1a3834506ee03f448681d31d5e0b845a9cfa300363c140bd855f048124362e38395109607b410590e922c2157c1ca839916ba4a149378aac9097171c1a283771ee2171c1ca890d17a50ede86680d9a30a149206acd891b06381406d80d501b2212c1db91c900fa089c83f8b52876f193c1bb82c702f205ec6e782e11b56077432883b707a6381a83fc5971c1524362e3839906fe24348bf85c70762383c2e3839906fe24340f789e709de41fc7d582f3250545fe536927b13913dc60e99245046d2afe35186dc8e970e4c2778f7121c5171e2e38c01121a47bc92c874b22fe081c0de8abf211a494c35486ab0a492afe55f837723db1b741da509d948a28145238571213945fe92c874b157e068c1bb83b5049a243436e85f91eae45dc068856922fe0e4c89591ed0e8145fe4e48a05148e0c748a2c66f1c5d2afe3a59259037a2afc10391450d56494a55fc74b24b2093455f82a90aca083c07e824d24ca004c2fd8f470d5245fc7678cf4957f49643a58377076a1b640d1824d22e6492c8b9855f0ad203440de8fd9057604f48e29067098a04b40bc928113922a2c55f86730781492e28c851106ee492a92cd2590e954996009801b06ee077c8c85235872648d292ccecd049a10b415151ed86de47b2928c2b9060d475678e8358993b0dbc26d8c9ca39307bc68e5183a30634ca8c8c0c704f9450e3fd8e8f1f011d2e2e380fd0e9649dc8a19191040606c41bb82b902fe47940e985c7118e47540b0824124ca0c2a8c8c74b01fa06c42e3874b24ee450c0e991d52321450e07e9259239206c492882b9041a15a48a151c9968e2a54105820921d2157c03791c901b6403450952778b8e1d2c93b9289177d4a2e0bc8236a51303f48a881b0a4ef49dc0e9823723ab074c486837702f6475417052778e9603f40d885c70e962a545a381ef24ee383a943d195201949de48685c7152a07bc702831d183a49d4747927702c63e04609474b921a47bc3a551918482157c9288f048e971c443a54d0f9a1e35340828d90995332a48c88290a50b036c51551c99a1e47246c652838e820652940cc8919b6089c6735259a2c2019415c9258a4a301ac928527f9a1e34240808d2aa4df343c8dd91c9844e364a3a5c377076a1d2c0e98237239208e2932c62f0a7214928f7c1d306ee0dbc8ea82e1025e49ba8eac4db06de0d3465c8eaf0b7a47ba8e4c1d306ee027c0bd82e119721a8c29c8619201e167a665c5850a491d2e486874b05720c243338ccb034649cc4f34ccb8e96332c4864cd99a3a362407f8d5c9997068c07e82b9060e05e41848377076a05940ba816902b60b841f591c91996336c7028e2d051e3362665c1df01fa499493f928119964752940c21b1a1e0a3c698527f99a603ea932cccd043632228e4d1b123911d2e486874b24ca2d7293ac7fb1d4149960d18377076a49d49328a8b140a036c93f8069238205f293dd1b122d149969328d83155a07bc7028d89063a01a45238dcf05da0f0293ac1a306ee03f493a8a8b140a036c93d927d24ff3624687821b1b1949f678e8f61050549ee26d836f071e036c2de86b30ff6200c74986ff03223a9c93cc14b24ad498636c9260a4eb068c1bb83b524ca2ab40f78e05063a315a932c6d91586499468e8e05044e1a8c705474b80ce2d740bc81a306ee0ed493a874aa40319bc1e0474ba4f21d2c6c1d20101b6459c50281ef063a38123a5cd8d1b0649ec3a5869717cd49ee6c68d830e960f0450252798db22b0c93092651c0a49de6e782ed0d3a383293ac0fd034603ec00a80a106ee3cfc7b0827d03be0a0c1da927524ee186436e527787aa1a247238c56a4eb1b645619265199a334a68dc34d04f932ae68d8d24994732ac64b80ff194549ce1c984ef20fd49c609782e0a4df46e4753526d80c6028400a80faa4d7498459c526988c21332933cca51cfa041a932c1ef24c1498e27683931f02054c7b8526197ca281492fc38f246d2b0e5368ac3151627241c49236a4bb0e44855525b8a2a168216ac2d506b14966106856902f20c2a92bc12f02f91f4627c9195033e10bc0af87d0a4ab171c600525180de4032920cfab1015475e2ce823ca27302cc89c504b807a)) (q (ReplayFast.packedGroup 6 0x3448b085c71949035606a92090346292206acbd303460a4c8e8802d21e62d740f791bb1c0a466c2f480d4a1e71b64910928303de46ec702916721e64512941c9e716e6498626d90932171488659889f7175e036c94151d1805a068c8e88b7d167249841918be6a3a300b418a831d166227dc5d786d925cd0a4e556802d23a24ba491080fd052548868e880fd0362494c91052f5a3e23e045d55253849a48f61cf806ea3a34b649104be5a47a00b45be8be515da47442e181c524a548f6016831515be45045d6522197a62d740f7923d005a4ba470a92e9041608242af8511002607a46ff9221044a398291ecbd31c6200b418a81a3166227dc0f7802d1662036c91e52f3848a0db48a483890e7517160168bb1166227dc56f83910b89208e0d1802d2496208c18a838916614bc66f5865f1ac5492e9258b38904700b418a8b3113ee2b7c1b580db048a208a977c5390cb94bb61b192eba32e0e92974d2e916fa0c7c5df52e9862a0c645c54ed583de0c541588d8d1c0a0354146877c85a33b5416852e7805a497c5d652e58c9a1492971c3151c294b86141827f206f011c81b52df8046006406352dd808e01141704c738cde19cc63952dba48e1e226cecd711a6e03fc6ce426786be099a969cd630b8f171c6c6525587aa113a016c02d24a949fe05d8d6e9e2b01341704d6d9aba0ba46aa4293819649fc6b9402d85260e5c6b6802d05723e740fd817902d20c247519122805b068c016927f1e2948360ec920c9e2b00b458880fd005a032c78a865725b6358a95dcd890e653a9e2778393032935b6016927f005a03f40658d6301fa00b40658f1506f24b4c15c92d50cae068c14983970d4e33d4684835904863a9c1b58d6d0e661ce495d876504420992753c2931e2a0de415c8cf51f2e1a9c75c802d13b63a9c1039112a5b30e5c1da52d3a5a6068c78a8657005a03f4065927f1ac64b6496dcd6d0e6628ac96b8bd2a5b32bb452e831d16514b5e1c98f3ca5ab05ec968512b872644aa969c64b1e294b460f3804105c14b3e7598f7aa59b3b9c1564d25843a3492965c38107494b263999148a58f178c06882a6a58b3b9c15352c38a7e1762960ce9b0d8d4afe12990dea57b06fc0de82a4a57741c44e452b19fb24ac295cc4131f4938ae7158deb04c6358a0f3c2e1252e079a95bc6730d9144f615c864f0c7e44f27cbc6ab1f2d4ace2fd85fd0a4936267478d8907163a4c747912b05e20344959877ca56b3cf439952b384860aa20b5c16f02d60092037c0f91e664ab403782a2a5630a9c88b820500490bc61c684ef1f8a0bc40ca516b8d5245aa956d2ad05514abe7af80c50036094c88b92ad85461594107527f81762c42687d27f1a1e03fc0818d66a557032c6b751298b3644a2954c735221d4a9e31785a90cb54a9622e84cca5473a24950c35f07550646749876703220a440a5929f83da0c1a94ed29725373c9c32d50a1885e104c850522f873a48ba94cce891f01418e94b906305c1490e1c89242a0e313bc1c98e931d1e41c294bc54705c1066e0cd8fe8a52b437c01251578572455a949d16925231d1c19c528f847209040328f04a48f3a3c7e25153819635aa135d15304d5483e0f68308a393027c2cd823e8edf0e1c1d542f787123a3c3b782f70ef943ee05d824504c92dc65b88b74a1af4a44914429385264952633c4ab0d8d2916327863f226d0b9e8e48264833f13dc0b8819e85cb159c343429383463c549479293048a195c3258371005a0e441728c6705720e54173920f148a1ccc2f48e8f0ece0a4c36181ed21f5319e1c882e7148e483c5228a050e663a3c86b42e7a48e1ccc92f8c6685cb1b4c1da839501fa032c1c8824506d602ec6b182e71ada1ccc3b38291248e2814172877c9adb3d0462242e78722036c8b38a05241e19bc399877d05ca0b9c6ae8d6d1eb23552949d28f0cae192c5b38f410e663a3c7498b7313ce13bc1c9819502963f14333866f16723f1e15c8fc6a5231d0439a920aa51f00b4588528d8dfe2042593cb27072217148fc4f159e2a4a2462c4f15805a2cac78a8ea110061bfc9055243a4862922593c9db24be2c9a944d1b922914a162cc862a904745a43a087450e0a1da4411528383de0c748dd527782ea0b82938c2231c1547e68fc8a48a4df02ec93345c58b8a452212cc4c9015e104c12c526b8a7e14e4310526581762caa92dc0bb13b5496626284b708e5494e05d87390eca09a2688c1051a21492e5f491d1140a1ccc1c892479d2645a2922c0db1492474c4ed836f0e7202ec122876504c939f673e810ca15b3d840098f4ca00f401c6f890ad1a59401e803821f044a378a8f7c3df076d47260e19270a19f018c03282a2a14f05948674b53869a0b5c13f45c781fe349a016d2550b8e0ddc0168b53072e093485383b496a70ddc2e3802d03a603f45a983b523920ae417090a70c8619540df825102ea49441018524a393171c01680fd06ee2d4c1da86b703a60ddc65c827f05c20944321865502f608dc120855f1e8e3c125a9c1d306ee0d141a3839505c23abc5a9917f82f608da848d0910769435e1c490d6a13b34cc70782171bf1401e68a82191a393dce1e9904d009209f2016caad0b8e00b435380fd248e171c016824d06ee0e5c1da909d03461b4c36786a7238a03f47b9900703820af48bf8565041e) (q (ReplayFast.packedGroup 6 0x2ec13251738ee21dcc760880d048642d436450f98b3618aa870c23922e608fa3a9c06f01fa1d4c0d850b58bc60ab23a9d1a9052507ce1c68317056213bc7e283c121ba203406882430ee642d4151406f955a03f4037829321f2032c0d180bb0d9e00b46b181f3173e315c18b8bd283e7358c0f98b1b13ed07ce0fd8d5d05c60a248708139026a0b3c6ab86b70a6244246b58d65012a14bc684805903e61d4c77483c4a1c307ec1b581851aa21ce439b817b0eca1db411b90e103860b4a8e9c62f0d0d43e6149806f06ea4b62149c2931621099687c82648527474c5ae802d173e09141c88ec10e820a4a8e9cb1116ba45141c890ff048a46ee760878b254143fe0d18c009d8302ec760475d807a01140be426581760dac0c282cf05961d7413250fb81fa4aaa87cc36523a5435e31791110d0d40b627086609e7b0e441c68b389d830dac39a87630e0a06145b8c2cd04c92c9e0fd880880df01bc62c4b218b3a08fa58dc39b03f62c6c3a388111f8a438c33385e321f12c6e1c984ef22560654068814b06b72c9c670406f9d8201bc4ed8b7115da00b456f82b1071613bc9318b2109ea0d6c7498e8f1e7a06547e287f30296199c7c48b1a96e33b0407e902d1d8201bc4ed802d15be2bec1ca8b7121fe46ea5b8cec100de276c568838f09b6435a037cec100de171607e902c80df3b0403780fd0362452439e8805005a171490483970e660dbc6c48bd28b8b171492582b125e62d72593c34d1f3901be8a487331d263b040378b2716e2284c89580d101b62d1c2fc910c96e33b048a487330e7a2014016839516e23afc87f89f696e3452426d90fb0b892c9e59391f916e248761cd90fe9d8331640d18ec0a297199c7b74ec1805a0dbc914836f22963b0490e522997162b7c8a492218e6a48763c5876ea4170afc7ce51d38e661ce43be876521c146e60688ce0a2e7010488450e1866e0b2413246af826204d437b40d58f0a2014357406f81fa01bc06a81b080df01bc56384db14ba443c39a878b0e721d9439980bb005a29f41b381a3152a46a45368383048a0e94870826481ab2ab40d180d4a2df08141514759857e0d6206ac0d518b108a613f8109808e14f40f440d5821203540378395045247e487f835b8e6645ba114c0d504520ecc0378a2b072a287a14bc17b025908a662c810900de0e541da833d06e601bc8fc907124e9042662c806f01aa042401684db23a608a41ad829724161ccc39e8e93100a487214bc07501a2040c9698e270cbe187c14b435b80de035408491d304520e543ac834d06b51d6601691b9229245cc56f4229876600b4762874104521d6490e88030dfe329405981051d6e1874713475981a2040c7ab86171c4d08a61d98ec50eb209341ca802d1a4e08a4068926701663adc13e85d1244108a61268f570546183c0f6822904fd488602081e8a43b44ac904cebf13ed474e03780d5021238c28b9d1d320e246ea14bce29044a37aa084c395005a042436c829724ea43fe7498e8f20e20d347894a1f849a3b1440587411e250a5e4fb8323148d04261ca83b5067e0dcc14b832318ae136c1ad8221241601f439987391d261c7c3b290ff01a244ac92d89db143e04241348597086216f4315435b89b6482c3998e93249244ac92d9266852f00b456f89f722920e4c3998e9306b50a5614b8335052943ee39e88050fd131d60b487111f7903560d180d518ea490c5ba4c7596ba208e1c891b105251d8630286b28323199c35240d580de0e5401680d518ea2ec45ba8b2b24120d9c0e2824510460c8c3b08c7d0db2068c1da8a49248a0cf41c7819098eb068c06a85c516ba0e441b784db24161ccc39c8e930eca48a4411c1c521f50356037839506e60ed436c80d5104631f40d18b750722292406d916907821d04333866d0e6a31d4400816909ea3e24635516782d23b5627a8f88904703540d18b5d07223afc3fd8e93052745a451540d5805a2ec40d1802d16620e4493d89f680df2ab406a882301fa06c4149833f067601ba5f2c5390cc5208e06a802d06e648845e980d506760cfc14983730766459c01680fd15be02ec8a487331d26208c6b1865f255e37ac009803d255a349c11282171c5238142af9172904700b45be8be5034627dc1c5835b8bf24874154429398b20354411835b17a600b4974829316ba07bc76a9274852700b41498b7ca4432ec45f483152411459e18a8e30904703541b983b3104638c206acaad01aa3162400c36709b204e40c440d581aa2f4a3f9c4db0272200206ad16701fa06c406a92530fe5452e9448afa8fe700b4974914b05620dbc1c6922104861c143be878b0fe5488607e923d03611fce96487f315f5452e1b7802d17162b7c8a592caa3a311548e84ec586de136c39a87fd1d89459e06a802d072e459c5d88be9062a48240d18a491dce48d2904cbb1165649940e292f0a2cf459c5e94f1387263c4a8b3c0d5228a068c8b351d18cce12228a7c38b229d459e1cb916723771fec75f519b8a2219728b3c3691b1228aa879c7fb0fd13b166528ec50d65035606a8c589dab0e248dd80d11da9035606a90f2a28b00b45cf50f3805a4ba48798b7d177e0da48b692eaa1e700b497480fd16ba07bc8dd8e0501a2458410492d30b8f006c00980c6852700b49748b8b166245b41b183a903de1e2c8dd8e050e6a) (ReplayFast.packedGroup 6 0x136484052af8a7e198a905c2cf1bf145160ad920a80df451471892af00de0c7c60052afa55e0dcc96c81a318aa4bc451541f386ce07ca978d25f16b9208e1c68822a5cf0e442778cf181b633c27f3cfe71f454b261c89168a55f4abc8a240d586ca097416480d4a55f2c44957806f038a00b483d80fd0176032c6ad52c186ea0e5485a52b785624822957c21300dd4aae1478e0e825304a482c529f8f124a82025c04b04f94a6627a9038a5070d741d5527b86c61aca933c45b0999499633b867b2199496e22e812d06a2133231ac5670c694956262812ca4a709141b28704a4970da435a520f8a22150c9474ca7a4aa426a3b4c39b03f60e4c2778f9d194e0c223a2c7410e8a1c143b482af241e0a428c4cc592312315274ace95259549261bd8358825704ac266524383ae08e2665c591199548ee2cc823ea453150c2eb520986ce0b4440051198046007c07d4337866e0abc94f8290852b0a541864ff786e60ed2781c6330cb918e631c845d058901be0378aac9757174c9704a1f872e0dcc50f42f58cde4b6a037cbab00de3c6a149c29317160bd45be42939e060bd41494f03983a0c5c5df4c7b85820c22639c1fb073648d2211c4b11fed06460fd839b1d9904961c392c080df0644037824d1e0604920acd2410d8d04960ac819100de2eac092837b01f2093467086e3073e033c211868918e505660c8806f223204941268c7b2412075492490df02b148260378191024a31ec1bd839f0502492477d85b11e6605e49144c7b84ea31ea88cc39f01f2446263dc0f9049a0e7c1518f3302f2033c120859d0f91108e0168b7d177e31ec5f44125832201bc918817f03220e7c037824d24121a9c1ac8125175600b437284230baa03e477d82a30c66024a904c19100de09347818191073e01bc90485f701f23bec2d88f3302f2090429b85d6a41301bc0c88bab024a1b840bf839f248646a412681d724923bec15181ff046248241cf92b30c6e033c91d8c7398e6394291dce4717cd48261cf817f1f2e48ec1ac4125832201bc904802d02fe0e7c12686a723523ae407c82a303fe04942e685d50c761492092c24d073e0a8c0bf86a706b217dc1179059024a04a40be524981f20642904c06f03222eac9188191073e05fc37192432411469618991a4a48733dc75c52098dc606441cf806f049a03e477d82a31e6617ec0bc92090bee48a612085930bad48260eb82310fd64aca816c6a905860d620acc39f1e6603e415181fd02b132a60108017018d2eae0c8806f034632a41cb802d17562e7c1b38a2b18ae07cc5e94f3d9d263a3c7894ca9872e0dcc85a8c59143e28aa5d5cb1b1455108e2fb8eed03ae18cc816419183222ab20cfc35d0d9106465ae8191084601bc0168391033e45a4749878919522eac8b48e930f120d9c62b86c9180132a61c891690e821cd40168ca90ba61b4c87684e124122e7a0cfc19f14552eae5c58ac386c20eaa411c4eb256d108e0cf8191005a108c5988b7316ea279c75f923d072613bc3fd8b671d263a3c0ca90ab1f8a052c5b686671da9108e4118c588323067c5ae80fd0362108c2cc86d91456036c0c883c088470e445618a2a833f2ab40d18423033e00b46008b9f1e7a2eac5ae475385621d4a5d5c35d07561e245e98c5705620c4c3a9419f96ba068c5d58423005a2e7c1c8839d02fe0d9c60083ab0f121e2c74787351002315c622925d189a067c87fc6a709c211547e84bab8846068c0168bab16622dcc5a38b751d4b0d8475f8ea50d912eae0168b9f18020d841c883ab0f161ff475f8c5888472d742118f3d21fe48a492186cb175613dc0168163173e0d841d5878b0e6a1e244008bd3188a0ac41898f890cce0bda921c36107561e2c3fe8ea118b148a687f84231e7a490c324802d2451491639a8800a48743fc211802d248647645d852439c6231ec1898be8a47b20047639046975b3acc400442388462d725d5c391005a48f45d68bab06c23a2c919523d87220d741d587891d1e31549198c4c8847068c1c88423005a19246009229973e0d741d5878b0e6a48264008c44983705848064423873a068c03784230dc616648fc8c1b16ea2d1c1c38161237649049149209061548a6333867f0d8a13ac5b65209857e4a1a8ddc1d5012a090214ac0d10529306e62c91d91801108e0378c1b0b3205848fc839d2376108a8fcc1bb037a08e2211c62b0846188a8f3c1d70cc546ee2e585d10cf21a92211c423201945ce33f86a498370e740d1802d02c2306c5ba8b31168e31ee1b391e69837068c60d85e91c9e10b48064c1b98f6476460d50f9888243e285ac6cf07690b4609c82d09d831b641da4c67807a031a3dbc5110bfd1ebe15f830a852b07b414a47538cde0bda037c06f16211b261c384ad86420ea2132c6730f6d07ce33781f280df01bc07e826503610bd6189831b175d0a4e1908be684cb1b241b58753070e0eac3c48e8f052600b413292f516f909963a986c905260e1c1cf8f3301f247c40a5836b07561e2c39a8ec1221e0cdc256826505ea0c4c5e942f586d607b417a8bd28d9301bc600447f9d263a3c89590e301a242d217cd299075509961b5806f052609941c391bb04860ab42f183ab070e1e243c58e8f0e6a319c8874265977e304c158838d0ce613ac8b982f904ca090c15685e30d9220343d7847e84cb))))) (q (q (q (ReplayFast.packedGroup 6 0x5c15d814103cd234e4698006a63f06ec0df827ca4ab195c8f7c1a30dc1460603683d71e3a45ac9ab5157881e4dec1e486ab0b6a4d2a029c17f22ad001e02986d909f606c40038377230218748f782811e9e1e749dc51ef83764e828c0c199033a014c00383770d4618948c093a1037e4b7c13e518181ea03c40bf81bb03ba46048ca935b23e64952029c421273e001c1bb86d326760ec402980f701e6093499f827d006607748b5935523e64c7a029d39f277a001c369933b07624cac02980d1278218942de85d100024efc03691eea77f28cc99389a324d24efa9e0c3770c3201b493e53bf8e0644aa8f7c3771e3a45ac8f753bd83464e7a99fd33f018d4eee1bb80f3049a40c413f8047018d4e7e27d939f03614ee61bb81dd11ee0b829cfc4fb0d1a001c1bb939ea76306fc13f40078842001a9d2c3630edd001e00393a50d964ec436c8bcaa7634e2c9d053a5800e4e8e3518624a54f08fc31281151e0948362de80009efb0764906936d0a8a3df2817c45d205d4a761c192a0800f4ec400341db86be1dba003d29d000e187c27d86e1047e01ac12081d91ebe00cc0ed837103460a641d893a29c7f0ebc8418327893a2c0a003d29d09f61b841b893a50746084c0299341275a0b1c9348d2b1c4e359c71983f1000e1c2c785832d064e1a5c17192a71c7d4ece99593b2a53b108494e53b7a1d2405c81d53b589a2265a9d9c7350f8e4d0a94ed29d27631b4c1bc86a709f606c49cfc17f273d4ebe0b49250a53b4a747c5cf8b0c494a7602992a2a4d310d46138499185d3ca694e926906a23ca29aed35d15394eb62a283caa7573cbc31253a99c4e34ac10d8e08a74f16147824f8b8a7e3e2c2ef53a5a67e3d7a951c5390b4a146c32d4c178a760f425a9c66f0ce6305a501c3872546280c0cb8e930e8e1e2440892a116a62baa501ca030cde28e2951c3c121964a8c4ec53a1a6b64d7a631c38722b12d4e7728f8118c529061ca83971df128ce5208493093228ca520ca390916290247bc37716a523ce47b8493093223ca47bc8f70916240a94dc019222549a6934929c80a710ac213844109f6014c2cb840f0c4a15042de800126620f4a029c44109f64a6c9d080530c324cda029c0530da60f54036842b084e1104312858f2749014e8988052a74b0dc41d884e3267649a494e813d004a02b49d1d16b0cb54e8694d84fb0dc20de4346806d1e9a00cc9cfc1b1033a4d7c75c935aa5370f54036842b084e110427d814327420dc4369933f00664a6c9cf82e1009e103a94dc58f25354e860a184fb26be06c2934c2bb24d14cc61ea844126614e7e00b84e324d14cc600b85970d96103c2a084e3273e0d0c1bb933109994e7e3658017009a013c271926905c14a6e271929aa4d30d4415e9268a73b0d84893539b837606f411e5399817621d29cbc6190b0a164490b9356a66706ec99947df89d21f7a9cac1d900a14e4e30c8591230a4d5a9c8c3cf003214929c7d2dd01994e368a788c4a717145c29085dea05f0aec81741158a2204529c4c4691fa14e1e602849317fd4e161b09383870a0eaa9c0c28104fe3d3c1a692dca6ff4b74063537d89a626829bdc40f078e177a9bcc015002603ea9bbc931127e01e449553758d662aca9b9c14708e5234e0a3935e91a3234c24e849911a1234e469849711ed4dc61b08e839d060eaa9b7d2f3217e0332999c1bd046d46061bb827103ba46028b2c54122c94cc62ef851f08c126fe9989333139a0c6c4df536d828601429b5d13300654da663393679f4605f29b2c0670082028239fc73f03294d8e68789a2a6c302ec490535f833205f29adc14326b54d7621a8934a6b704f48ca485d90ae205c42c8e8710b94d661b0818a9c174d647028e0b044e34729acd3591a5a08746935359843e086c7145323a646305c24c8c08a6af149495e9306a6ab04f40a18fd89adb35b46b1406980d201ac92853398b364ce4120535389a628c29a8c4d324554d3e2698c06a69b10d4618534b9d7246068c08358a6931e1c27e534787aa4d1688f89a9093a26324d1c4fb135a124c24c89a2a6874c8427484fca683267c24c8996a67f4b747be853f0a72189299ec51b0a22196a98dc06900c605f28acc36322b248aa564d31b15914cee29185170cb54ce6826840ea66f3c94207533589d23a6284fd09f181e125c5fc5333864a0c645035097a12e065a998c9c1142a0c744fe532f94ae0c641928aeea65b10d45a6509f893a12645f84a5b8712427a52bca5714b6126c52f532b89a613446255329949e1274512532789d2139450e8a330936290249cc939092624f2992c385032e486e749921aa647124c2458c0ea643289c24c8a2ea63f4a5c32d494f86be0d8c4a7531d886a30ba98dc493093a2a82789ce8f1d2609341cd8f12a63320047cc914ea5cb18f49725317885e133422b92b29d370e1c74d90aaa1470c548515315838a37e2989c45520714c460fd80ef05454c3e76186b2a61b14fc88585d6a6170ac492953098a8e1972983d1190a494c162a181eaa607399c1f88d48a6030d7474c42df803a0b7a974d2e9151629f41898a94a5ff1824720401d8042007407d52fd863e0c8c60e52fb858a0d6297cc1c51bd54bde11c8237013e167a97acd5d1a12087c6b452f383b2025411b46378c6e0b12840c36721014bc60e28a94a103) (ReplayFast.packedGroup 6 0x6c436c89b90a7216940e99380937313ec0b789a3000e184c211855d03620ec436c86d306ee186416f901307aa0f642c783ff0982334c8b59373049e0ddc99f9362934705bc00384fb134638f421884410c3e195c9ab814702fa13ec3708371076213540658f8b08aa40bc0b3816909ea26e49cd8241047e076477c92bf004926e67738e0b09ce13f43e287c720721cd448a9329229226e271ec16f09f64d5c4d184fb000e05bc71f86570bea17e4309814702fa1b841b88e3d14ae059c0b48f051c1608fc26a85e31f9e4d7403bc0771dd627341c78a6e9c7b051c0be840f07aa0f641e383c91efa4e6c71e4f7da73e079c15c81729c7f051c0be8423202601c423986510cae196432286e106e20ec471f8f7d1f16426c1ef841327213e2e7e780710f9208fc25292a69efb1bcc04484f52666428271fc3ff0792032c3129295006600848ab49a382de13ec9ab89a294af01c41f249a39346185c00380cb1a1e4d024d1c16f09f64d5c7c593c508624dec0b7800709f606c426a83710da6268c52b812f1c7e4d0252bd33b019613540be902f02ce05a49a093b3267a295c7be823f004a4afc7824a5794ae083c7054a57a21e295a4d1c4d5264e052c0be812f134638fe9d98e3f030d4c9e26a8a33264e0e4c39fc73f09f94f167c5937b02de001c27d93c503621b4c9e4909b082614fc2ef53c98f92382c11f93c0a78f15ac29253c5a6f618927c5d37b02de13ec22081b10da61b647c54b6f96d6122c5b753c39822122c60c53b1870a4a829bdc16f09f6187c9bd81b10da61b6426a93ad01964d0493493b31c7e329488781871aea119c58f537b800e187c2cb83d501964d8a06cc1c101b14a569bd938b0b6a4a52997d09b07c903661a682bd01b1234e0b78bca89f3095c2dd416f89f205bc46983770c1e495616f8a449c7b191489b48d389f213ec0b7860f0bea17c40d188d289f34954328816f24aa001c35184f9218638f430e864f06ee0b7c918932f1c164ec49e0d3c1153e122c55053c1892e124455a53b18c7e0f7c6694e3da4624cbc705935d1b2238e46958e091c7a0fec1478a6699a7149412883b689f313e422083d70b2e10bc20784130ca2334a92ac4fb24aa4ec29c0c37727014ec60d193b0a77f01dc55853b1800e13e40b784fb0dc24eec9d885d30c4a10c426a909f277b139c60d53bb8ba60ddc30f855d085e0b7c2099112a76f3b945e753b1800e13e40b784fb08820f5c2178413082a068c1bb86e122264a6c063931ea6ef14441f2416f82de13ec3289254a657195c370416f800e05bc30784f90c3a10bc209932b0d96193c2ef532b834613ec0b790b18d6e1b82669c63f0c9e149400c83d291e70d8477b416f91e605bc2cc824103b208fc999800719a642c430b93b7265d4b4e9a48810a3df139c8a8cce509f942c6479816f0b324ccc11f8cd3000e3de49974ffd86c233661d58ffd0f15334e2208a450c4907de27390ca82df23cc365816f0c3e185c21886d9000e07dc38891a91dcd306e1b08cd294cb0e7460d41f781964cac1538e0b09ce13f43e287cd1d1e1c049bb915103ee299496982eb19b129965dc885d98c62a3a0fbd0cb0d8a2a0c1c48a6482df23cc365800710ba1a8c3128f790bc617d40b78e0b0d224cac9ae8d911c7238ec6958e091dd60fec2948055071a07da42ec8f30db2001c2cb86251ef217d40b78e0b09aa2174522416fa16208341ce816f201923ce8f788f30c3e09040ec93330c2e110400393b1276f3ccc1cf911723b94ec611f932f9df23ad43e451ef834623cc30f84410862001c26a80cb23de46a41cf80cf213e268c273838709fa1f3438092d325424cba8f7c4d5213e47bc9cbc7111c1547be8da8a5691e713ec4799333272e17d42f891eea72f23cc99984f9000e13ec2178625082615748f7d11323dd23ce0d188f30be217d427d86e12226234447985f90c26001c38883d51c16032c687893891e713e4003842f0c4a104c0d1855d09f61b8432a91130b4a0f5447951b586d646062738cd3870e3bda469c37705be444c37042df83764ec2056c37704fe46d41414007885a0b7c00388d309f602b432b86e119a60e5c0a3824d054a42341bb93bb0c32172c861918105c20ae477351818b7a00040a381dd06ee46041e7925905ae3aa2669c0ad09f6001c32b86e1272e18642de80010ba2172c46983b1215a334a98dc06b276d334e0a390c326f20ddc0be931b2302493407d83cf04fa49646695397815a001c469837724fa051c98d40ad884202b29abc6d903614c1e2698ab2815b02b416fc6d911a62f2a056c8d3000e13ec98380ad03620dc436983b1028e03cc07b82df0c494a9e9cf817285bf16f4000811505be4e4c12081d923e50b7e7cb92970bbd02b627d8007260e234c0d883710da60ec40a3931b01f602b40be814b0c4a16f400082df26f2034408a84d50fa649647e783e506b205a416b92a721d2401c9ae80770fbe273216fc14702fa4dec1ea86ab0b6a3d1416f530789f6001c30c86570dc20ec44699307242e4d5c9dc8645272d4ee629c855d0b494d5e2c1858f0c8a4d5a9c9c34d057245da983c4fb000e195c37083b111a64c1c2c281472636191407d80ad27254c1e00388d309f6051c29c86190cae4de4370837103ce0d3415e91850aba4c1a580c36f16014e8677c823ea73f)) (q (ReplayFast.packedGroup 6 0xb9635482e499230fd4648440b881608fc658c1bb0a7a212e35586a910951a567d38f9e8af7157411f43f387e63e0a264c67319f6335c1748cbe8817102c2bd84c90ace447431ac3ef19bd132611781790af6102c0208213037613241fa8ce28a970fbc1fa8cfe89930f9c03384bf098a12241f285110a960d542648351084205ec096802501623ec41f78d01197a334467c8cb308f63dda2bdc23519cd102e11a8ce7081608bc1098751199a336c2a88f3b197615ec66d8cf30d2a010431a8cdf0a921cc620083ce8c6b1cc40bb8cb08af71aac2648357097e12dc0dd85470c69102e1178235042606ec3ea8ce7199a336c2bd8cf30aa21aac811869919be142c7c78f8719d615842058cef0c0e338a2bdc5510d2a142c2bd8f8f0a5633ac66f911d0816338c30391578ac633ba88ec6ab0d5206ec2a48524a22f0194020822f014143d636c92d8a1d326742e189a0a1cf156430985a2a1bb1a7c7b450b78bd23baa817c43901b640ba848c38509d23bda82fc36d0b862342817c4e909a6263a816c31b2595074629981d09fd301347eac04302f93b6e39981889c3708547074e13870e13ac87a93a49bbb37741748e1a9bf7139c96990ca975b2eb41d24de789d213f476d8fc49a73139c27e4d23a0721cca25dc4bb0a1134664ce8435185908861108d191a72085469142219bf6088410d8de69bf737ec10b8e1283a307441e24f8b887210cc4c54f7d8f923d4e33f8ee69e8f0dcc8484f29868e0ed277ec53f0bae1aac7ea4ee389ce0d8c27e87c71c7f1ff435842bd857a4acc77e4e3d86c6170c85b92a09c1316143124ce986ba0c8474d4caf872642aa256c35d09592cce1228f5320d52c1e1b381888417082c104851120bd07960f181e50026144410740d986c20362580c0f3257d2b262fd9216948b0d4c00085bd06820a0a501c39319d1268e95e8cae91a70e3486e48d189a63b8a2c7c0952239130603890e688570e3459940a986c202a2213c18120590aee6fe82e082df0db4358412786d6062a03bc077085a01dc307812702de0ddc92a416f824e001c03b8447023e05bc0668023148905be00c8a44824f001c03b81a90be217d430784fb0dc2049c1bc82df2225049e003844700ee047c2fa85f109f606a437081270046444a093d29b019903b619d830a81b30dac580407780ee049c06c85992185036603b86a3000e111c03b86d9024e18942e585d102de039407480ef01da0ddc088931f01b20ae415d802506ee050c1f1c1dd05c10aee09e815b02f903668748e0b01b2130432883d3081e4f0206cc1dd01b24db432883d51e5d05be2de800106ee05bc08f81a1227e030c060827305761c441f1834507420b8434e817506190f8e9a5916b07c63d1a15dc16f05764b12093c1270b7a000403b86cb2716045430c8007088e13ec2c780e901ca044421382d907aa00940a1817d0ca2138c797936d0a86177c35584831fa1109e03b86cb000e111c0938619022a4e2c2c780e90b7a000427d86510856109c1f29331266d163e08f865122ca163c20783e50037006c00980cc8b1f13d431f864f2141049e03b8007088e4e8a06cc017028647f2054cfeb031501de27d89a30dc2001c56480d9057201dc07480e5015205a416c83d502fa050c46880248153001c27d89a30dc22b2406c82b900ee03a4088803309f61b8434686430d72109c0934077888e047c05480770ba61892054c37925ba033401180a91c7a18642ae918522250aee15c82a7073644c475491170199096690d912a81b3001c27d89a30dc22b2470481a1088e38fc30c80d90b0a4ccc99c825901a203a407281111e0a488c97982bb0983009416cc13d205d0aee84f8a3322563a4c3c4839309ce280c950848b092e2c1a12cc11f1df2444c469936e81b338fc30c800709f6268c370837901b201dc16f8111050609449dc85832225036671f80d907aa4ee206cce3f0c322b2400389a3034213ec3708e0907420de434684472772160c2c780d901d2044401983790c861ae412c82bb05b247f212cc259024f10ac7e88fe908c2049c0be40d9823e0f6406c84c1271e02a41ac4e3f9346001c27d86e1088e38f635b86249c1303bc15381bd0ad61adc90c4ac989f6268c99549b99a56085c70449a38352001a469c413015216ea30bc54507a512f606d91c6883b4ccc2d2407786ee186416f86a300ee1b820b7c4bf099210ba03bc6130aba18649dd84bd2225001e03b8441134618749c081df11a61b4c26a8617000e3d5c36c861f21860ddc16f84310e22382c0b7864519a60f7c56484e7076f3eac3e384fc82df01dc30f8617000e268c4698f5721861c447058419083a18749c081dd03be1b4c27d83b10db20ddc16f844109c605bc09e93c107c20f7c0128f4b1efa0eda0b7c17d00e24dac79440779372234c36c8e3d1c7e268c30785f10bea17e42f190c302de1c4470584d500ed3df60c1916a80ef0ddc16f938126ba077c03b862f0a4938fe4d18e3d0c1e26e4207837705be17c42fa938103be413432285249c7b26e44d188d321860ec436c86d302de001c3128f570e2216f47058001260e38f471f935d09ce13f43e287c71d261ff49ba832f06de24fc994916914e138fe1bb83d7081e433415e916b04e21d341704e3d86ee008c0dd81c1263e3e8c17049b9934605bc27d86190aba) (q (ReplayFast.packedGroup 6 0xd4401a82e1072e0d5455f827d25ba3e7c29f812f076a1aac35486a70ca205044d18ccd1e861b740d387cb237e48d44294abf835a06a4065835106e200d417086ab0d4e0e5c1da8cdb0dba2afc961864f193e335c01a86ab0d5208e48fc81ff0a49335e09786a719ae05ec9404cdb872e0dc41da86d906e20d4401a82e1025e06bc35486a702f6051c32d85390a7e462c9408c9f19af46fc5304ccf84721f3c42b4ccd806a0d547cf827d0c1e268a663c22f245933161c291a7097933061c283611d1532fe2f1874a997b14e47794c959d3a42aa648c4e9097909ae05d826b210532361b191869917093477d82a31d6e486413e47198e3217ba642c361240a0eb2641ce931cf1320626f8aa7887e3f02138c27104ee0d62552c2ed05d23832175cdd505d6373a54fc097011e009253bd171221d29461bd863b0c8e3bb42e685248d83158477685b10d811f2e2d885630a4901fe02a802900fd1e6e1b193828e6324343e58ca48c6b0d443538343006a0b84331454b808e09d416e91088a4f0dc47bb44bf8dba01ba24fc0430e6110760208cbe85cb010c74f4287a02e0c2c10441af835e0a1c0de9258839f00d466241af806a331466d82870f9215ac17281bd083a15b401a86ab097e0d2c35384c50d32088c0d782411dce1c445538aa52236270c81c913d25ca1fec53b9047153d06be20e82230d320a1c0de8cbd0a4e1f241728cf7006a0d541a186a719be00ec2a581cf1e461f5c28586010a7e127c13f864f16121b7c36e8c9f035e032a2a5c41d05ca0a1c0de8cbd19be1f2467b82c7093f00ec111869908ea149c353854b0bc2118c1e1879b1dd21ed43eb849f0a1613ec30086dc8a971a7426284bf03e90b9667b841d050e0fec17281bd197a18d42a2854a8c6b00d41aa87c90ad615b41a58cd71e124a3c0bd863506961a9c1a8850719361b7231ac03506a20d0c170834b0c6a3b04953463586960d4464d927085cb06f41f7925919190a1e20e856d19ee00d41aa835706860d4466682e5047a18d46488c8b07f632141f78c8d0a8a37f41438fb105c2320c64a8c81050a0b3c1318a5099170fec6454aa18b8633aa542cec31f8918d620e856d006a0b9411e8ccd153913262648ccf198d132601a8223043a3302172cff506960d4467b841d02f20c1c01a856d04723334172863509910b9634e82e489930d2c1a88307150a12fc262848909922a82953c6a9096e1a9c262865d0bc215142394f678d3a17847b38472999f088c10c8cce883b339c953841c99974ccc665441d99ee14e4351884b0a3a1072953cce719ee00d435483430d4e0d440bd82e1252b1a8c977528b8a6e4a2a64fc035198a327c1318cea943728944f8923d14354a4e2af823324594a2e30c85d8a4e3141c3464ee19dc20e9a648c3fb192149662a28cbc8237046c0654a7f94e629d418d8a7ea4ab14443425229870a0d8426a8e82a2df10e477b4f17850609fc0538f1680d30e6c12682b91d5647140c18a4525ba0094034916ea4370d3419f82e0a433150c04952178df200ca8fecc01173e47ae6268ce918ad471e3178c7aa2eb110c2074ac3870e2b0a8b4c43909aa42da8abc4e720d5451e21c90b7872242da727cd9b2556393a813d0270769415e2259056a27f0dcc96c502f9956085c1128e228f9f1f3c817821524e1447636c85970d492cce1c88b32a17b0e4c9494f0f9e7a3c3a837c0ef054d415e2cb86289c77098c71d50518da64b627cfc3551f3d26e64dc8deea05f381410c8e28a05307146ab5023a61e438a808c0b3023d3ebe1b08fa787060eaa7cfc03504fd1bf637e81969d2b0c4c1ae8e95229d3e2e26a8361212134667c58d189f1f0dec7764f8786360eb27c1d28b060d33c61c78cf09eef47ac1da4f39806a40a2771c39d228d34e62708d018da6174c8764cff8ba617da67dc6e500dd33e61b190bc99e713842394cef8b2e18aa671c31f075933460a58e78997f08d40f447f385621fca65ac3971e711f9e1cb8ecc8e331f9c38c80e09963137c656c4f10a11074601d81d08e7f13a41c5873e99331f1c69c4c89836e06e438247e1871e40ba3dbc37121e91ace7d587c68b6b00f48ba45ab8b6216d4154407f81fe01fa2bec36d0b86134c35944ff9f2a11ca236ce390446389a143c53f079611b4234861d0d6e3bf42eb85dd09fe16d41438373202115de2d887b70bad102e02780352262415a202c463209900d601a911d07ae3b5c01accb10afa339c01a8ceb0d561aa40dd854322ae149201accdf0a9a10143038cbf081614ac2d585770fae3ba401a87ad20a232622d5c69119a115f62be8547080a18142f185bd086232fc35586a90376149431283d7185910166588ce7080a15f635586a9037633bc2b185470a4910166718cb50a5215b465f86030a9a101466f8c8919b64a0401785ab0af23ba43ed870d0f5a15f420581bb0a8e414465645ab8a9a180c2d58529197e102c3eb87e10af241bc1138ccf1f5e1c42202c40b080932b665e8cac880b101408e9364996b33ac65a861d19ed335e1aa834b1e121c42666ccd7199932d635586a72451326665a913f193133462a38cd099af087466d40878436021a668c40b0d521a9c82892590cb532fe1f38cbf1dae337a65fc3ef1962339a205c40b0376151c65ec6ab0d524f1a65dc4d31dc532ce35485690d09) (ReplayFast.packedGroup 6 0x19b4709483792063e0445848358f123a4c74786ba904f0d8c75886b0902b216443546c999ba207a2abc3610aad1aee89592c721c5155e27484d5075202a43c4879101663a4c3c3819709fa0344218811e87330e141c0883a81d706f40df839f01d50d4627386c685df134c8ac425d8f161cd4841401f837a007c0e081bb00464ccc1cc817b19be05e42ab825d19ba3e0c1868f9d10ee0cec33380fb05c20bbc41b835f06a2213c445889d048a42f406d8d85059236321a8c37f25421e247478fc510721b1419084ab14ed0bbe4168819102a20741af8fc51d121b2212ec82710ea05e412e88b1037a20d41a88d6c84bb0d7c0bc817b037a06ec41a86bb07020c6c6e88f7b1bd638146b182ef0f1209743be46bb838206ec05d8d63064222349448d6f05c21aec4594557a66605e41cc82170aae228428e81bd0a461a1c175455799be20849998179037a070466e830d1f3a20f4333924f10f9132696d83ac873347e435191f92666084c0bd817905e706f434f8e311bae383c7288dbb08f6155a10bc21707320bcc19d81c103760b840ba864b099206f4175869f23f21f3c8e0886685e713241cc8217072a0cec28e8523038206ec3439277037a0bae42d82f305d63742179c2f3154a381242dce2f154a3752264c399042e0e5419d81c10376132442d82e102f64cca264c1bd0376132442fc7cf0d46206e0de81bb1bf2386c71844c989920e5445885230a3a1a1c0dd85d99bee1a5c6f544c9872a22c42648215076238c2264c523072a147434381bd1c1a1a5c70243b386da170c21988d08733132410b83970032008c1cc88690352206c062927e873317642648217072e0e640de83b321c619740d491188cbb178c72743b38bb220443a392c9211a20443a392c9042e0e541d981a9103d0ece40887472592202c10b837f0562494c1d945d9842e0e6442044c98762085a25cc73310010ece0d48818842f12e428b8523042e1a9c32e84b9042e0d0c35385210a2e0ed436c85d9199e13248fc83b310be219a667c6a710cb148c94a44b9842e0d0c43284b9042e0d0c3538aa1838206ec17088ad828e4cea432c21706861a9c26491f910ce218e0e081bb2385217e5508864899306f40dd84c919cd085e0df81c1042e0dd47bb4217842e21d242bc6c70c0a13f21d9c1bd0376333a10bc217076606fc00f81c106b220d401943b38766085c7e0883510ad216645985c31159215e6b781bb04c637e241ac0190046045c06242179f82461c8c58371042e205e28b85230cb9085e99981bd0376085c84e8856842f0dc420693330032008c40b8835042e06a40624835837a06ec131913c842f06f40dd8d5d1a12085c6ab4817837a06fc43388630352136c2e18817221e21943998e93034620d427484bd10be21628c5c1bf03823dda8c3c1bf03820ecc7bbc35903523dda075c0eb054545c63508308a2d70c546ff513d9a2a37ac10d8de2a1d337ac69382171c0942360d4881c9f83000475c938b076639327bbc019003e008c06280329e8706fc0e0837305be48341ac4ec3879e11ca760c3731d5300640df81bb004646426e7c4f1262533ae28e8517037a06ec3e78deb1c0a168c10b809b1a4d337e04c933291b313cc46c489386260eb2206c1ad081a23bc4498c871176336e1c28cb986d24662643c1a510812eb62798c8691b31b5c643484589ba1422206c1a5081a210241fc59923f1103644981a5081a20fc1c2864906ba2eb446c483f835a22ea206c893037a06ec2068649108a06b441e8313063e20ec41a8abf1092123441f809f23ad10360d6840d1126192445d8313070a32e40de81c1114a0c1c0a58ea699af0c5418f88a0881b1b3426f8fc103561b3419d84df1dda148428b8019037e06ec01180c7088a1032666d38d114132e63a08e930e6a1e24941880111812afe0b48fbc90ef14740de85230d0a0c3241bc667037a070466e883702d23d9492788688f3b0cec18346f98176215a1a8c0bb10ed0af618992b6834f02540ea8236815b43a44a34007800e29141cb824d06e20d3c1a882e10f3a1be2003c1a7072e09341b88eb91d522afc15e80ad157e0e5c0d3824d06e245ac8e283b50a7e1b6c0888cb9134641fc003839706e20ed455f86b7049a069c75480ad09f632e48e289a320fe1b7429f839706e20ed435b90f50d46175c8618519272532e629f86b70b62183c2eb46db8552024c15140ad872e0dc41da80ad0d6e0e5c55f81a71d563aa41268e8d1972011c0d486da815b2afc1cb81a71d520dc475c824d015a0af674681df008e0af236dcf4d0b8e4ab2056cabf0a7e16f405680b3072e175c2d581110db606b401646db835a32744d840ad957e02cc1cb824d06e245ac0d38eb9076a1b4c36d908d0be600b47ab8111015a26c42de8c9c957f069c75583971d5209341b88eaf04fa077455f91f301e64ab264fcee70fcd2afe1b8824d04fa0e5c0d390310a8645ac75c92b31eae01ac3f34351849a069c1b8839706a2467452283588f3b01b403982a286a30e5c12683511d1a0dc40d381d305be01a43ce8ee705450d460d385bd00023aac1cb824d06a214443ce82a3157e083c0d485c6957f0d4429b817b21851f2e68a82271bd50d461cb81a70b7a000475483711d72011415e41a786e21a9c35486ab157e3e7c29f81a70cb643d42eb41a786e2)))) (q (q (ReplayFast.packedGroup 6 0xa0466f92de903f47e4430468d915a218400f82df06f6103441e42df915a1034430801f037e070416f85bd0002207c75c88870d1a20f641f86e2903f218400f82df06fe16f4456840d10c2147428b81bd037608e411b8cdf0c3205e497b86a1061a0bac455881f062220f2456c861003e06a476048a1837638c49058dba90fb0d748c0483d914233b4459440d837606fc430801f081a0dec13e81ab25bd10362068861003e20fc41e88ad10ed20f6430840d107e205a206c8610a3a145c0de81bb25ee218400f81bd037610348bf887681d70e1c4108393072220f4075887c9c7702cc7414e2f837e06ec7dd82169c37136c6464e0d863e0c9444e4dff824600c42bf4dd5842a388a6e8ce611c2a08646ff4caba05e32ac6f4821f1c0535b6274833099ff10e482f4cfda11e32ba676c4d31919339e7728e891f0d335e7498e8f1d4e42ec7e24cd389e24742667c1bd037643a21bec1d70bed09567a98f88825304a42fc83df06fa09540778cce84ab0a9c773839b04aa0aa2667c6db025247c42fc8ccf0cfe3b9c0d886d919d9333e1be86db025247c42fc9167199e45dc12ac25525c91b6e26e88d886fb47c42fc81bd257a0a9c1cb80ef0ca210340d841298bf216648f881291ef2188c222844726ad04a62cc81290bf219dc8fc837d19a6111433d91f10db5334e29f88c08db717e434e853f0c520d5436d8447199f0e5c0d8437d8b3217e41be8ccd884218a22e5d28914490df636b86d901de47da094c5990bf213d47c48649199a1aac56485cb082609542de80010d4a194436c861d21c20df421781fb053a04a41ac4ccd907e0f7c9724cc98c5216c43154cb7847e010411c406580ca01042a38f3885fb0c0417e83588aff016c051857e995b0b1c3fa4c958d6e14b2645c2bf21dd234603988d0990f0b041854695805e1a52552c12305da055a551c181218229120acc38709ce0562236c46d1bdd0cde1cd86a91df6093415187bb066d1d661cd824d05460814353837b154643040c0875895470dec353839b049a29143bb8c8a95431e249d248fd82723212475c8eb150e23f47498e8f1cf207dc333916708f62aaa47ec38511fa2acc32b8a7914ef0d7483048fd870a0d8c47e8aab20c23a4c74789079cf2240e23d81f691fb23ac54388ef8cfe459a475c64915660d848cb91270626194453c48e98dda4a82472ce3b1acd23161cd88c487130e248db46358d5218d2138c03504e1237e1cd931091a300d481548cb89ba32b2464c4dd154d12961ca84a4918f14e486e4355868e0d5220ec53d08390cde1a18f9e81ab098c06a433386660cda462d2bd2561230627a90a0916f0e2485148a7a26e334a452c3452725226e29b920e86ab0d548c64897886a10e4551488fa43a1e22443c6a724910446088827c906b20d4893488186c20e142748f8b0756040474b484189aa4ef237cc36102723362305c37b19fd0c4618880fd0d4e1be41bd860b1d723d0c81f460b81fa182c96f88d08c170dfc37c837b037e06ec420839f073a221c447889711360a142de88e91102139c305488f8df20dec07e81bf0376223a44dc0fd25bd221e37c837b01fa06fc0dd8887111f174c96f8284910f0c44455802d11360ac4463835d110e0c4c1d2878905ee19bc48588c900dd1be607e80190046031437c488d80ee00b2444c4e70661213626c813906423212424ccb719920b3c67e484186223c6a41dccd7111e0c6444646f9803e21849cc8687837a06ec6ab8d5d042a358a23fc4df17590c4623f909901fa0c4496f801f10361be46b7447f81fa11fc1bd8ea888ff03f418892df11be147428b81bd0376007c6b785a10f9e1be2188c1a50a021b5436888df01fa1474291847f119620f41c988a706223f1440887471d4e052c41d8687199a3e2446083d5093622da41dc1bd03823d92188c1bd0382199c337866d11420c44462447f8da206941c3883b109a0d842778cc508fe222241dc83b190e497c440483b834a0e1c23fc8df06c20eac3c48e8f1082199c4758e8f037a06fc85588e5107611fc1cd88a4907706f40e0884910760c460b4839b0621239633788419f8a210246fc64b081923460df81bb06ea09f410b48c98d9a2392453c87d1042232491b883c912f10e4474488b86c2495c66c4877838206ec43ac37705c121a61b08867870a4662431c36107024baa429d0eb0a111a164298817073323bc0de868510a62a8419d93af034a0e648d94853834a06f4342840d157e19441cc81ab10a60ddc8f488fd10f620c426c8e8490a70e641b081c103760b84431812f10a623f445984d9190a4ad40c4485b86ee218a41cc4ed239a4e12342c68523d210343288361037a070448388fd09d60e1c26c81a510a620e442d886706760ddc183887b029606543a08735221e06ac4184867881a0d840e081bb05c204bc0c492470e65216e4839263116520e627581bd038206ec333867311660c34184814b067606541708741025e47fa41bc381259e4522342c51d0a461a1441b83871072240c2758911037a0704186830902960e7442791b1032920e61c385230a3a1a140de81c110b60c84186830902960cec1ce8aa11072225c8558e911d4d216e1c38859192a241a42cc38725d920de1c38859075a1e2474788372156237a42cc8591222240c45886731c25216618d88b3114e) (ReplayFast.packedGroup 6 0x46fc4018123026a1bfc0ab8ca51cee1ca2146c74110163f14753866702963f1a007c6d92039003605980a88013227426a800f001a00241dd83b909ce1e04257880b0e821f1c27e88bd065e211c3c1884321c61d241c9912b1d4e3f140a5866710aa241477288a902ae0e5432b830b0e562264157871706ce1e1443b828d01c121561dd83b9113a1e0440588431f8a199c3a08ea70296438c27384d50f8e13f489580d10bc623e2421c84311791e0e45e8843065e227427384d507760ee43c087c709fa10c43c188030e82202c871912b1d4e3f142f180d10296199c4288ea111e9211e19788bd113a139c26a83bb07721e043e384fd08621d0440588e10346211c419d0e322563a9c7e285e315450cbe44a83b90776227426a84e70f06200c197912510aa23fc245849712120f5446b432f90aa22f444e84e709aa0eec1dc87810f8e13f43c1880310163a8444a883311fe0cbc24b86c50d8e235c3338605223a227a44ac855095e1cf432588951002236a44fc3b90776227426a84e70f06200c750890e90ab2274273889f0c9222ec419cccf10aa0e4c4194ccf834622f2419c89d09aa22f427383bb07721e043e384fd10ee20ca44fc64906ce0dbc328889e954703440a5866710a122f645e889d07760ee43c08aa18f162b0a257c89d09aa0eec1dc84e7095d20ce0d48832953f19ec33b802294a3115494c49139d3a432a12ac1691f7a489412a48e785620c5c904489d913a239a488c095228a023400f490b911e4a8247cc43110a309b484d484790a2211a47ac9090926244a428c49910a123864708905093223d2470c493091623e23a4c3bb0772422c1c98748919b199c8b348c18dc601ba45dc3bb0772136c3c188b390063a8244ec1ad113a22f2421c1a3108522c62788f88915b137c36885088e93228c3a448ab89be236244ec1a5113a210a453ce9f0796004c9bb489d913a0d84277838507760ee41d587a10f1122761b083850956136446d83ab0f123a4c747819502962274451c47b1f89228615c922e8e930eec1dc84af0e92065244ec8e119a6432a43fce1308f63a9c7498aa090f73a4c3a387891022449c34b90ca90ef0eec1dc84af0e921cf40cb8101031521be097886b813605f2432c3711e891a5629983f10d29218e0eb85910481218615c9297038240ea42fc387048a0d7c770485b9cc2352c10d8e228107093419e82bf04fe020c75b4857873607ec152834d0ed1213e9a68c589097093410b91f525c120fe0e99238907b01b4379483b961a2b6491e8b16906316240e98e8d0a72094431f8022905b134c8498ee4866b0e1c1b184d307521a5c84781f684c30cd41308e829057174c31348219a66086c707481f868a3aea40ec7910f0e1e24747838709ce134c42b8cec903710c48c0481988720cc240bc55b0d42167a3acc53f0b66008a00cc0190eb1205600c8aa28fa3006454f46c180321b02373c01914a101a600c80688d93006478b46bf8032212a346c019114d1a1e00c935a8d0b00649aa467980324c5a2f9c01925c905ae00c816a8a4b00648ee452380324992290c0192565147600c87d08a2f0064460440d803244da1ccc019250d0c4600c8fd885e700648ca42df8032489a110c0192199085e00c85f28383006433c41bf80323bfa0dec019222906ee00c911281d70064860402580323c42011c0190a49007e012801985be007c0de81c103761f3c10b80eb067606fc192802306f2006466e83090d422444434884e803306ec00f81bd0f9e148407581bf00460de416f837725160064179809b0442085c18c83251162165c40a42f385be06f400f81bb0f9e084c28e85170d4616920dfc01901d60cec16f81bd003e06ec3e782130a3a145c0df81c1199e33ac702809b0c3e184c2d28e27054a1a8418482f307d2127c71242f3803e21fc0f788a280330b7c0de801f03761f3c29182f30622006494a402381d60cec10b83a3037a007c0dd87cf05be0704192831f107645c444e401985e60c4407582170746007c0de80190382008c1bb8399018a1a1c0d880bb19ba21ec435831910c50bce10b83a3037a0704206883105e60e648d981b107021b22179c2f3081b03ac16f8217003e00640dd80230d7e0de41bd881d018a206418f8e2a81d70b7c0de801f03761f3c351821701d60c4434280eb06220b7c10b83a30dc103ae0dd81bf037a007c3e782df0a3a084c28b85a10c3209fc075840d042e20b440e8819064a4be2075c40d05be085c1d181bd003e06ec3e782130a3a145c29181c105c204bc0a386a30cb616841b083110da203ac66c882a881b0b7c10b83a3037a007c0dd87cf0426147428b8523038203f420680eb06c21a34170812f028e1a8c32d85a50da2026c667832519b2242a346c217037a007c0dd87cf0426147428b868d0b4a026c7068cce8d1b06ec0de885f003d103616f81bd003e06ec3e782130a3a145c7c24217842e06a445d42178032008c10b8821018e38ba10bc2171d82085c18888cd10b60c44179c2df037a007c0dd88650f9d085e00f80190046085c43780c5104202ec34342df9036007e16f8861003e06f40dd823719be05ec43b82f30622228440e42f3837a06ec430823702f605e416f881f05e6218400f81bd037608dc0bd8877102d0b7e40f88ad081a218400f81bb05be0dec34686e70c32)) (q (ReplayFast.packedGroup 6 0x1e1c3808cbb09f92ea627d8ba90361339627e842b19c93a2e74590ca975328e41ea81af0d9613ec2718f17175218741ef817f09ea106421084cd019e116c19d83470d1a151c13f4ba994721b2c84683d507be48c426a84e717523a745a084fd07221f147758e8f0bc61b143338f6f08b608843124ba9a11648c465d8ba8a11b0f7c350858d1ede116c3464cbb89f6213c03c932c9753135465d887d1751422e27384d509f61e443c384fd232e213a83bc4e110361332823c0430fa540fe34f8e6f07de0fec7338d490c9a127a81dc98d12ce48f44ca50339a322644817c4972057269c85b895a9323255c85b89909f3f06049524a3987aa13ec68c844f1c823e7c27d86e48e7f127424b8bdf0e7e28e27cfcf9f09f63f662278fc19a3239027ddc4e709fa1f1481c8a188fe70c4c3f94f9f89f6113c0d891f102c61b8c1bd8f9f1d6a19fc88d839d193631d421680f120ce116c1ef851d069a37fc0ea809526ce0a127cfc4fb036240fc37191f11a3213547dd86671f3d3eee1bd81631a3213541368f6f20ce0f7c22d82c51bfe191c01182510b7647942f1837f1dd52cfe2738b3f22a13e7e27384fd0f8a3a3c36290cb08553e1648c8923247a24a240ec35d10393e0e12882829a8f0e1425648f59a8e23d44964d47863e0c644b14d458c3e382a4c7c4e9131d180e6a18d470c0635127bbc43918b53a360e98e8c9ebf10e46014f5392f63d0e24c89768f270e1c3e287930f993c5e4cb849713153c4648f849712453bfe25990329dc326ac24c89b69d83248c24c892691ff23fc42d4ebba2be390216ac03505a93ae6058826d082e2a7a75bc38708570e442154eb18ba2148c244845b0cc53aa622d84889d3b10d45f74e978cfe18da748c16920693a0e0e9808d220d34060b38d009cff10e45d045d58baa198273bc5d31d6d393e327868c97532ea424b83d5173138be6038bfd208e2e12715c24d04f9383650784991429296e18e8a5a9237246448d882d124d34060ae801e97a309f4140853720ed23d6189892e9013126460846898b8223840e38375203a4b6440488f511c2071c68084e11c1a170447086d51c56202447a8689038e174c1ba88f7076a0d1c14185c726fe0824010817305d62f42715c8f511c2071c4048d0109c217042e98375203a3fdc1a3827f03a638365e88b9d18a2239c62148f58b82238440481c70ba60dd432586470c760ed41a392e10b32103463c48098b82071c4cc86d5227e13ec40446d58346071a2e0c8e1038e1b544cc8e0d0346313436786d30daa23d426a84e70b8213f43e2921d145123d626a84e70b8213f43e28e8f145223d47e24e0d838e238436986d51332068c4044c398246055c09a872c901320242e084d5187131c690d90a49873313c85b8b5a96db074c46bc6b70501226621c8435187120266388b6d24be28f22e0c8d7113231c20e3c8e10b82071c23fc6d108fd08b61039014838f313c2e08e0d17fe26647158c5106c20e1c1d5878f0eb61e2c39a87891d1e3a4c46e81a5145244ac7538fc521c6034406b80d30296199c47a86690cd6178c2f29035164e20245ce8aab03da0c842b8822d045603fc0e381850d5e143a715c8e117fe192c1b08b9d070e0eac3c58735100219246214e0d989e26642e081a51c1917062e08c4c90971b2c1bd85d30c8e18ec425481b882600922e0cbff13320e1c2e084d51d0a2c3a2e0c5c117fe23844cc84d5103631442e9838709ce4ef4218843518520d841d5878909323a3c62186c70bc61904329868d0b06189240dc5d30d96191c1b0863b081a1a342c0881b0c41388e31d840c9c272c0400f45c18b8231325b8c76306ba0e0c1228b7124a517064cc85c1182a226442045c193322ffc134c439108107262e081c904d13836514925f16b538160ab872d8e5a00426ffc5d50b9a008a692c4e7108533b621c84d50e0533ae96d8f8699bf48743994cd9a12a2f8a669ccc11f89333e2cc91ba907f1664352883f0fd6479c91c425d870e09749504aa386ce062a470cc5311c206b48f48bfe921f1d3420745b58b6a3d32470cc4d113a23845ff890f13324a24587490f8346287c51447a38ebe1e8a45ec283117a4b22484c435066121861bb817f057205841ce8a6523ca1a1c43049059f32420a47fc2271a4923864708bfe91eb31443378bd091c3068c4cc8c4d16b628a446dd1b119211c0e27487031921235e21c8c4c8eef1b5c942457f83a6149a230c6a90eed0f4623083d0801300242bf473180121cc2357c0090d5d1bbe00486ee8023002400846f780121bda374c0090dd11e8e00487a28a1f002428746f580121bd2375c0090dd522f68bd8740917718a42c0917691530dcc00744d789ae492a44fce7f19491fde8098459062103262da80c91ebe1fda44ec4d318c5226621c8c4e9103220491448958872280a3a2c3932592036c12283c10cce1d1243bcdf91f8634ca42ac1c522d5020e1108082907f166441f86a488c3005c230484786ee074c15c91c290870e1c745906a903b0e0c77b47858f161e6a05fc0dd0e6a02fa3c1c7fb26a102fe004836f09b624340c58123006202fa3b4c77d055e41c2178c3931d263a3c178877c8e933eac146472b85721da238bc363210a3a2481643b9a2560ee49ac44af86ea41421ddc81d27490ee60048dff1cf50cbe004805b1d7e) (q (ReplayFast.packedGroup 6 0x1efe215804b06e639741408283222e0d343df4f0d87620dcc7c98e5d147200f48998179018e3d3c244824f03a618e251cccf5147139762d885fe94730a0414181d303aa075c7a5913d220509ce1ea8d0f09ea012c139842f07be41741fc83bd1df10fe611f8a39046d09ce27a804b085638740d78d0f07620dcc77c81691f4605f413983f9008a3c3472e4fa386e605a40be80451f463d3c01081d30291387611f82370a7a3daa70acf4b0d91380e20a8c669bd3131c22e8f4b0c71042627180c71d9e3f5a025c42b06e6012c96c810899773b7c65d827e8cf7027c59045479bfe4b82291c4fb07aa3f62084c04b08560dcc80e8de90a46166477c85810b1a165c1da8347034613d4866868d0cee116c24492e102f2186c6e88d0f1c8204249ae4523809610ac6f486a50fd6148c33d8f470a8e1a32114c229050537a61ea84fb089e012c7e04dd59c660fc46954dd1a15a4de48544d3ba2e21a9247fc4c72279216e6e88dd5043a088c6f4421f90b623fc69d821f1c2908666f782190446085470e42199cb208647084dd59baa380a807c06b00c608fa64fc1d5047111b60d1842a80970f5402542e18a22403a025c42b0db20dcc27d82e108da0e5c834903d0096327a867c4c70c71012e126867f02d2419c0be8311008a012a64fc42d193d41a612690cf01420104825503d889e32d41cb8d0f207a19fc0b49067244a05f40228e5ca07b3b9c65a446d85c210ac36c84fb08da03440d1926d20d234642278c751df240f2834c89709aa45ac1c9898ea07b382c4dc853d207911b621586d909f6113c21586d905c2068c2368e2b0d4234648348c751df2439e428855d02f2168c29e89b888db34648348c751df2382c9b2846ca0d313548b5870314d138ae7b190e685c306bc21582e10b560e5c003824d0d9e1b641b98e2b0b8e3d3400b91bb034e1b242c981fb0b7a175c000851f058a3e5a715c397049a0dcc76f8cf51c5642742eb83590a3e16c40c887e7058a41a48bfc22f02ba05f22d5c24d19c232d41cb8007035e1b3c36c837322f645fc2c98dd30b5617da8bfd1bb1d9e031c1ac802120b145ee1cb824d06e63b7c84e85ab8b56175a83cc1a326f200741b990c3048208fc0a4806b053205f490b83b122f60d62786c1811e193b2683c828085c31a8c1704e978c721332170c42b0db21b3c0d7837303460b84856801d19ea3a5c79f8eaf04fa0a0c84e822f0bae2afc761c51f058a0ec48f24e9799ea068c00e91bb06e6430c11f8299076245fc1ac42e1885613ec8dd86d9089e461c1708a6b82f605e434e84551dfe193476142e188560ec427d842b0db2113c8c3837302f629ac0e991cb05c20ae477c4a6b885613ec36c844f230e0dcc0bc91bb011a06bc3678a6b1d9e319c010824f06b23a5c8c5853f1d9129ae8c6851103ae4274947834d14d546368c58a9f04a215da8c5c26d0cc6146c7c8932ea30f46ec0d783732186090411f8d0f04f244cc13780c707620d64010917fa2f605f40a488ef1df145ee0b490588cbb0e4432e8eea9da73b4c2ce923922e3151c54f4577a13a0a0c2bb85d70a3e145a8aac6a50a7245528b5c9bb216e272a8afc3e11ec1455635283d507be168a84ec2830a8609f2084d09d0212382a5f2cf2717c918e6262863906b145461ea81aea297134c5b1513d88b618e48f28022a26f10e45af511b82da3d2c17e5119a6f2343a850c591248534f62cc86230a461a92420c3fb07de34f2215c4fb036210ac42090a10856194442049659842126460648419082259288ac7d126bd444e24b8bfca20f0f5484f50eb8c52189c2c08220a19b193c31f90cd21bb19ec34650cd8d4a193c2c0868ca17b25d40f7935c908313ec0d888410856194485050bb86ee4552420c3d5217621049a250bb885642f485d50c18b8e0a0a85ec63f07be393a85dc4fb036247c442084d507aa40ca852c0711f11210627d88410361422e1ef86450d1921062158841211642868509092a147159c8e9484189f606c44208ac2a1433ad434390a09083422c3c4878b1d1e1cd473d8841085604bc85090a3086a12641ea8c2ea1474edc62450a186ee0ae41ce817121de0f8c1cc508b870e0d841d5842b0c960f54845508f88aa446a7b7d04505012ea663a859922e52cfe5f88801170517561bd84b308b617547764a398a7a167a215c3d509f606c47b78ba9147248c422a842b1e2e452c26a8e9d167e1274602507782fe43fa7b7cf6f086210ac26a887d19c93dbe0bf81af1752115427a83df20ee2ea421583df08aa3dbc51c84fb0dc2423c2158ba921270f7c22a91d31edd423e75a8681085a49ac346508d846a3d467208d9b020634ca78bc987093a25fa672cba3093a2e4a65dc0471e992ea6215934707aa10ac84f842b09aa49a49de442b88560f7c51c845517963dbc33b864d0d1910ae27d842b036123d6323863b07be1a32215c42b147223d44b9c5d30c8e18ec346840d0b02188a47ac91311ea25965fe83d5092e2fba489c3d51e2d23d651c842b07aa0f7c27384d52462422c65d84fd0f8a3a3c0fb86671ede1a9422d858d0d1910ae5e58a3917520f5422a911b07be04a4365908d1ede199c33b8ef90d1a490c67288f512ca25544b9893109ce10ac15883151ea123d647a84e71225339626a908f1d3a139c672508f89aa139c86588111026) (ReplayFast.packedGroup 6 0x33d61ea80a0900f042420f8f508c2304242158373076a46ec1a28347100e17d4947861102f605e404690ef003e107c21280b104f218aa308c5f5047e3c142e38cf50c22343a403c42b021213d40258f631f22201c6a291cb047e05e47c484890baa196a6a2c56501263c142e38cf49a0309448cf4cf586e6409a679c39508c1331e75d8d9a9977035c06986f4996b121c0be441b89f6113c68c841a96db3bb427091108837169c10c4083840a020c90b8358821310ac0848397049a012c1b984fb2346106c0b4846114e22db45338dff04421b725b6c1090856106c1268ce11eae05a453891a306e60e5c2308007009613ec2fc85470db9106e21581092346012c20d8a6716da1b4c64fc5d1000e0e5c126837322a23c0c1ac4b6d8856042420d8a672346012c27d86dd0d4e1af431cc373000e09341cb86391fa1106e21581091eae17e42158109072e09348d184fb00961b747ab8373000e18e420d84f50d4e1af47f0441b821210ac1cb824d23460dcc003863909f6012c36e84f50836171c9568f570bf6221c65a856506fa18cc011441b8d4e3d5c65a8565049a0dcc76f827d0d7a331c266841b1a1d2cee83982c494e3081c5b64a67849a0dcc65d40838582081c0414a638d4e13847d24a078e0628ba4dec38b131d225e59d8703140d22366ff82828f7f1154679410987aa04222d4c5150b510426084888d02f610ac0d1804b06e61c440339365014200f4140827d24361efc36986190f9e4d744de47bf8b4e1f3c44b84d50f7e127453349bd89ce13544de488d821210ac27d8cf50da6223464f843114c61c446a24a6389aa068c27389bd89fa1f1c3fe89bd21e229c438189ce937b298c38189bc993f04240258c9f26ba4ee49cb4c9f8212327c38893a8993f042402593b902121354713804b193e38e267acff31a32042402585a71c72389c67a82271a5533d671381090096169c71c84d5193f11b434c87be94df068c9364a6794ce1c0c4e147bf94de1c0c4e6429783aa412a139c273086a2f1c6178b93105a30c2139c4d51f76127427384fd0f8a1f1c81c8735194a293a084c42b00960dcc27d83b102120a5c03181a3013e05e400e8f3f24fa3d840d78cf51d5e09f4117827308c20c3434187bf1bfe1b72139c63904e52db6341830c852f042421583b100960dcc27d829708aa068c5b68863111a0f5464f81690c39327e00e8455035e42b467a8a3984e605d49268a3896db068c1b9863722ce0f8436e86810d0637fc93e463787aa132a14bc3d5021210ac1d8804b06e613ec0d190ad19ea2db4431829702d218dc807823f1e3a49f41018c9e852f10ac27d837300960ec408481a3215a33d45b686d3111a138c27a9379035e0a5c680924d015e3a5a5b6d0ad003a4de4265816902fa05245b686dc993f118411046378c3216146458282852f218c00e888d04e644f431c8585201e3c72139c4f509120f8431b91d4821309cc084842b052e327c04f837302f211541d8809502f6380c25884fe9c0702547c486810d0608843df822f1e9d327e139809f04e6042402584fb10cb115404a817b0dba1384432429784e60424025829718e3115404f809502f205ec77c90a1079e11cc8518efe94734a9c82d486588e6194c1e74297885613ec0258109052e09ca3f7c043007e11ca14bc4f5013e05e47c4844f1f260a5c7018ca6852f0ec41b9806707be0f54786829687f305f41f081be84e7042402584fb04e60fe4431816908aa187627a848907be1a0434643f987aa113c68786dd09c20fe476784e1035e3e347d243f988aa0124022847284e70f541fc886507f210ac30e81af1a1e09cc2e380c70c261614055932e8c3b004c0ea8241274e08da1fcc04b09f6113c1fc8d0e8213042421583b100960dcc27d87ef02d231c404f80951fe618747a7822f147131c61ea8c7099170d34128830b0d02008a638cff30da622342f047ef821210ac1d8837309f631c404f808d1fe606bc77c86d30c3e42848e5823909c61fbc27a83df083244f42664c7187aa04247f988658c3e4e82307c1d318e1132e77c84ca8af745e461842738b8e08fc139851b1e090fe62e383df07f109ce1d88373237609048618ecf018e09bc01092fa821310ac13986d30762012c2bd81090c1e00f404f8c671d9e06bc12788650bc1183e7d1861904f20902084c57b085609cc36984fb0c1e00f404f8c67035e3be405590a109ea426c084845b0819183e215857b04e60ec464f860f1915327e77c817d034e42fc7f34c8b835e10ac369837309f605742e384f5111a322c7678f4b0c720422645cef9034d28e618686830f7d183e2cd93a08af710ac13983b106e6343c0bc817b0af60f7c3df822f0502183c110868110a11efe850830705821a322bdcd0f012a023467a8ef921420f7c2bd868d0c1e186442891cb0472407c31b827082db05b4645457b85020a0c0e981d7069a3d2c89e812c87f33c141fc44cb8af60fe2139c3d504e613d421583b100960dcc27d87bf085e105463382970dba2db464a828103ae445c8e38660852f404c1f083df1df20a5c27a842f082a132c44d859f0a2e08e464f82710586007a14bc3e107be13d451c82810506121c0ea834d052e3d2a3dfc3e107be06bc13984f508560ec402583731e1a1efc01e8ecf018e093c2308fc1192a09fa7e0c1d71fbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x466025842b0346018c05784d508aa0dcc1ea8119072a05a48b383e10c3a25a480b85d1060e0d34114828304fe02cc9b28aa31c161ccc52889148233012c21581a300c6139c14b80af1a7213544b4811914a2246c49441198f8a1fec27e811912ea4d7445b899e803b10ac03180af05323be400e91cb028e186485d429988aa05a430e85d103ae148c431401d80c63be48e4842b034602bc14b81af053200748568a450762068c22a837314710a6603190a1015e0a5c0d383cf18e213d422a823f1c3a187c217842307c210540df8472852f10ac1b981a300c61b6405783b5068e194445483df052e374411283d5009613544b489590cba25d49ae90bd25c50a5e2cc8d3d251e17c469d411992c243c44a840af80964d1c08c80af219a018a08cc04b08560dcc0578063023223d41da83471756174c87c93448233012c9a3842b00c602bc1b9901d107e3be42158373076a0d1c02584f507aa40ec24b92e1126e3ac40bc8296815f10ac02580630db24d1a01fc041007e486c83f406380c61c4414c8063023202bc1ea846c82330a64025811909aa018c8aa83d509f63464227903f13210a66031871107aa0a6405780630b4e106c9b28e0a85330f5408c83df085602bc27d81a309ea018c1b982991a32113c3508e2b1e42429493e90e6815f012c26a806307aa02ba236c4fb0b4e34642278e6f1c42087472f4299809624d43e78e0b0082019c67a4297904238c2112cc751df104661ea804b09aa40ca084c2251bf102be499893b1256024e21990b680db012c9a340638856018c0d18ff706fe012c26a809301a201b41ea8d1880db263c0364093812602bc215837300c6407404f8636812702bc215837300c6407427d859d1da61fac28982510826329c049867a81f71aac95c40af88560dcc031901d042611d427d80af01f602540468ef902f205ec1da8345068e43bc00f90df01560f7c6538f630b3e1f8a07dc0af08560dcc031901d099502be27d842b06e6018c80e821308ea0ed41a28347015e0a5c0468ef902f205ec1ef90ef003e437c0558ca70bfe34040e9841d0fc502be0258d190856018c1b983b5015e26441a384fb089e407407d83df0c9215dc2e38f05046e3b5c98140fb809640bc057d3b50c924df2036c925216e245a035c9b521ca24a2031c3d508da0424215837300da06bc031806b0532184490b8fa1045e08c48b3907880c70424215837300da0e5423684fb015e018c79f81791f9a3d8484e8fbd0d0603ec36e40af80da08dc11f81d7015d0426084809f0231148e1b9827f0502093c6334119821210ac1b9806d09f60464101822f0a461564653841518ce235c76445599a023dc2291c5151ec6329c20a8c670eb20a02139c68118f5046603684fb0212012c0b48fbd10ca4d12084c3d500da04241019041035e346427d844f00da0424100820308560dcc1ca846d0096090486181d703aa485c88d8c8b19e63e8428b85e309ce135427e91670f8a1f1c8158e8f0e6a438c4008918821301b411b823f03ae0f5405740fb81f61a040118dff1f0503ee63d8f07111902be40b8fcc80db11b4215837302320074036806b053249f47b086111e0a485c757851b058a0ec4138406d80da10ac08c846d1e7e018c7b08eaf06e649f444d80fb015e10ac1b98611242e49f400e83df02123b0c2eb406d846e0f540364109806a13d493e92171bfe1af4933406d83a6075c23681190856132c367915f148a00741b9806d24fa0ec408441199df2046404f842b076213d468c84fb089e0464236804b06e60f841ef817902f6025426a84e709fa1f1413986dd0c1e474c6f4848884e70ec40bc809509ea0dcc3678273046a1a7c7a78e5d10a109ce04a823914d6472c0eb8f8511fe40e208cc3d51df208fc35184ca82132cec138404b8212012c89f842a809710ac0d1852307aa042427d8119215a09cc39f804a84e70dcc2e990268097046421581a3021209cc29183d514de42b472080d106e6407477c804b09aa15642bd83b5043e0d1c30d82828af7127454e4559912e281c1c6898f13d504662ac842b0a460f541b98109203a09cc77c804b198e10c4403857b076a4d9408c834704f9201e63c8539100d15ee8c180b311b6135424e857b1931236e26a865d16c109ce21581a302123fdc1a382130ab20dcc23a8273215a09f475788db02f205ec04f841d045e33343f1c4fb089e34647108de11cde46f43f18dc291b710ac0848ff711b6290411f48db8856068c27d81091fee0d1c1b98273215a0a0c29183d50ba6186c720873f886a4cb442788db1431148e084852284e710ac27d81091fee0d1427a8373203a1564025827302f205ec046809521de3be400f83df082a329c850868d08b6474c2444273885604247fb8a41217e10ac27d855902123d448c18e0310c613d40d183d51fee0d2c1b9901d2346012c11f81a70b0a031c346841508b6133426782731a7235142448f510862052c39f8fba84e702cc21581a302120dcc80e804b04e5380e20c8ca69a8b298c86b4cc78c52189c29b83d5100f0f7c2d246158b22008a2acc42d0ab1184678e8f6104f9156630885590212012c21588070c2a18347a3853d07aa42342d248078c2215640258f6307aa167a308c42b06e6042480e86108127159404990c11e0918463088807083e0424663803d0b8e) (ReplayFast.packedGroup 6 0xea40548c85099210ac3c480bd016e199c0a58e931d1e23fc81a8b5c85eb17e483740f7973e03dc32481a918020e1c17a8c448eb724ac55642f58ed603dc365892b10662ab207bcb11173e06a40d08c0101ee2f4c62b82f5145503de0d08c5701ee3002115c01b019a06fc90140f7864203dc5ae8a2b033e33ac26488350f1e2ab40f6875b038a1a4c11540f798ae03dc1908c0081ef215c07b8c008f3b0cf43ce4cf5857e04fc8574c138cce19b48b38c1294b732bc7e288cd182503de07b878923d6294451548578352215a3b8c7050ee2296a168c2b105a1215e67a8b9e84e70e6c04c81fb2246215c1398591042d2fd624d8bf491fb136447e4cf59802315c4268c4499d707ec41ac361106a28aa469c8d3173d12d629c85a1096a156c25248d394562f4c62b84ef11a533362c1880a85f7054c17d914e8ed706a43b54ccb838a2722663c1331c0931e6808818a94df0e8c63c8a6f175d099e122929d20a6099a51ece8d03a642ec155824f18e1094686182510c86332a2fec6cb0c8e18ec2fe43a7948e27241d38a3c997b291c6748a3c911f02642cc91228ec7223c1d4418d8f121e2c3be87350ec60abc0c64ca7838a2a2a626c09924751dae344871518b221a460046898d121c560d08a2a8d13300462a84ef06c2210c5ae87151622183c5e99263189a1a241898319173e31ec556468997a6498c62684ef10861a245ae471589de0d84421838527621e247498e8f032a065c871814b00b617947478fc50cce2d7427780fd243a2f4c7c082f1189a091c27a80e11f1240e438a8c4508a21dac26c87a0993f03cc09e822e92570d844954c7b85b203ca344c4f506f60e1c41a83a90f1240e422d86888b27164c0eb824085a30d9c168908098f34bf41908ac481e709340794c71827a050c00f40f39d0603ca59dc321212d2c8626d8e3c953b093c86847bd8046104c3de4a6f864a29f2008c011027506e60db81b90ef929ae1b48cfc874f0c9474d42e7864a0e9a114c581044208a20c6c2e70319299e41e842e94733e6425e4a078736440235ec4ef0d7a40e2411c823229d0a767478e931e7a487435d829d258926461b78e3e92a3037447f493b9d263a3c47fd25d11fd24de0e28d5a92673cbc798862a9257200418f8fea92370dcc828485f86260ac442f42f585ea067a14aceb502e20a5247fcea722563f1409180df0cde381247bc5071cb123d63378cea91bf1a9c40d8d9691b70dec32b92e091af23dc9704679884a19e2468ce6307e2350a45bc421054d0396072801e8e63048c398489786424bb2446c14b116121de89b895890cb267c6248f4116291d8627387330e6a1cf474787c7100a438c3b084fc90a302ec574484b962e443c4d0483f84a6007a419c4470f771664314862b0c761eec870457789c243b42e785c90c8215dc01248238e8e2044411465d84a61972416c6a700d120ae12688de90431bac38a481796a619b45e143578c5218942e986e084c30e1c94f836323c20bc4130912485bf0b7c1ab8068866b0d8c19a8e3f0f150a6614c902c900f04bc76d47ff88662fba3fcc0ef0bf23de423982a68e7f1cfc19847e7886209f23f1c99d221e2c4a3acc0bd00110cbe75f87fb1d263a9c197912a8e7f10c439dc73504f91c960e288768d7b11443d046a187be17ca344c24d1d1e438c2f183df1dce37fc8c2837d004519ee7478e931dce1aea32ec39b1e8918e607180e7003d02760fd809d164101b601a806c8c6f0cec762461b81de17e496246118bf2111c663460f81de00622ffcf3d21e517f6223840d0c4d175639d910e8233191c71181188b5718fc87585f51c9d160e1c8930a8aef10342bb457f8cfe44722bdc7f50c4907860758dff05060a041288f4b03c2008a2bbc5830c51156651684331431151e22a85d48a4f060492d45239eee267a16dc7f90ffd0b5616d82d4845f0ddc8634065845e019228fc37b1ced145e325884a8a27007434444f9849a3382265c69f197911ce89888d088db03f48d1442b870a473a135c36b04d501a61bb806888370d8442143b181a2404c81c41df8c82194c0ef42c5985e10cc62d42999d123b9214bc01d128d09f640587411065077e206851682331b2c41540118e4a004207bc35f1e6903ce0758eae815f26742f489588107105c27c404ba30a008a00ec42b06e600741cb804b076901b6126808280c7088453390b2809710ac025801d00c61b4c36c85f91eae327c533404b80da10ac00e839706e60934031846102d229c427d84f500961b746ff8a67003a0934670842b02d229c4003839706e611842a3404b885600740368169000e068c02586cf0cfe3e24057406d8856007427d80f30dba03dc7ab85fd0bf6009403640f78d4e299c2de86bd000218e2079c4f50856007400381a3072e093402583730d9e02bc22a83df0232299c2de80f300020d6425b8efc81e703dc07981bf14ce001c0ef8ca920b1077e0038397049a0dcc84e827d0bae147c2fd82c50fce45fc8bb41198d9e0e5c126917b07aa171c2d592ac815f3e1450f89a080c700048d08a44803b10ac0578063003a04640a3852703be422a08cc119015e10ac1b98063003a407477c91c9052e051c2bf4297815e10ac1b98063003a407402582971a7225a44ba899f093a20b44ca401d80c6007414c807700ce00fc67a4299803a)) (q (ReplayFast.packedGroup 6 0x4a244ac4acb9d2633444354a6f947a07b44f08a6f10d22d223c2c7350f091cc602d8731031129be0f68a3d179627842748493093a12645a0838523be06540a58a6f028e21ac5a64a6f96ca0f545a74a5b89d23a4c96b8e79032e02a4642814d14251bb637693b0947b2d8c32b8a3c948b05a4341c6830ad60c3251ecb5909322d82509c0310011164648b843913d107b60f6859103462d024a8d14b09ca44dc27e87c51d1e3e0459a48d38a36466a0f6c1a303d9205e04a8edc83db07b42c88b848d0f139c40c426b847232dc98241ed834207b20f7d1571f022f020f6c59103da068c0f7898711a60f5478b41ef83de144c2498c0483df0e440f781c704d6199c771881684d7139c362880b09261cd48418afe83df0e4416c816303de09ac1ce8a6507321a1c04a935e84d709ac1a8c3d51d3907be27d835103de1b844a7c657180a12645fe41ef9df2383c5dc81ef15210d460b1839d14ca4c6c9d7426b89ce135419891ef15fe19bc57241ed8346164413581ed003a071c4308981072213548a38bc10ce63d7c8f741ed9302139c26a914715fa0914841833103da1ccc21a8bc11d1e2fdc7c083d5038d09ae2c8826b003a0d440e3480f8916260a1a8c6510523122c5fe426b8b22260457a839109ce09148418331052209ac39984310b2e16f474791e306a10a462738e9d066107b61c882b914ca3b8c66e80d10cce07b4362880f052116460d0859090cb0c6c5bd46b990163e042458b368b231ae44ac86b90b222194289849316c1219612e8acc8ee3122c5b446b98ee21ae44b447718b221ae45d187f90ee11ae643286b90b22267c24c8657132d219643286b90b22144c32b893b8926122c62448658d721644432865709aa3a1c471c499161921961b08fa70f161cd432b886491a7124c0e34857963a125c58446b98b221ae442b88d18a26218e249899e90af268426a8383066a0d8c1d5878b0e6a13541d793588ff3124c28946b98b221fe428986b91083124c62f47f98b2222741c1836107561e2c39a87f911c2124c406d08316591fe61c1836107561e443c384e709aa13f421a83d51d0e2c2a2c8c7f90b22144c325864909162e6a3fcc7f90b22192c4b447f98b221fe4325825d15951fe62c8864b0ee313547438ad88ed710e41db475b89aa0d848b7463386c234922c8c5910c651c569208f808c670e1c1778b628b2316441c182ef174916462c885130c661ae6269868987064562319c65109160d847d387891d1e07dc7c086671dc62f822c8c5910c6519967c089768c670e0c26a91590706253c1d5878b0e6a135442545918b220e8c3328fa70f161cd48418ad88b23164447083611f4e1e243c58e8f0e6a3e040fb86671dc62f648a48ae88b23139c1c184f702c60d847d387890f163a3c39a81f70cce3e2426a8ef7086a0f546138f4116051586225840e88bf436c8368622874f056c3d74389870a2c82173c39b20e10b460688332802f005c009817285570aac42088d085570fa41fa83f71a7d0a1e4ed8ccb13ed096629f910b0bbd094654e801e83bb0a1c18340f78ac2008a073c6a700323aac073881481d306a407b86890ba6080c60080e904b20aac1b081a101ee1a24128864b235e28141d3883503b909462e98e8d013209420eec0f70d12192c523866f13ce174c1bd82810506488c0ee83a713920b647a58f3501161e241c480d120050aae12c80e90c961dac62b4259870e1a2407b80e90cae192c2e981a1147a28ac4718c5716ba3114556836105ce136419287890152321412c8e931d1e00c44a840e981ee1a242e985fd01ee1a242e980e90407182c28f8047088e1fe2074c0f70d12174c07482ab1d6e080c46d824305a230745a38b8b177e2a541b3866f05621dc2168c7150d1203dc10185d301d2236c12182ab031e0d8446942ab8e2a080c07b86890ba603a43298641055630745c58a9525fa111c6098a5b081a203431286fb240d0aae10180e914de132446691fc840730041c380e9173e1d6c62240e98d1203dc07484470ba618ac2c8837b16da0a4c82480230c6618bc87c862705563adc16880b304050b4604c842d023d0aae16880c312763664155830b02b603aa168c281050607548218f068527174c32086530c39080e14982d081d3080c1498eb701ee1a2422380990ba6218c30e864101d202cc168c2d1242202a2074c0f70d12174c223809910c618741bd86a7148a0a0408f81d501d2385422f86b91fa1080e3448447013203dc2e988630c3a1904101461d8d1a1034704420381ee0dec34485d30132111c43188570406030c0d08a2b22221984318862f1426178c07b86890e96052c30e91fc942718942cd893ba0860c340b48a5684070264431827f1b3208dc12082ab0406166c07587c902b6322a42bc68901ee026443181a1088e174c1bd82810506047c0ea834d068e03440748e1502b60c2c183866704060f046458a13197a27da41ac2d907c203aa168cbbf18160a4c1688b8a8d1306a4344418d86d6091494e878905e20632419c3ab031b13641b587890f163a4c39a912b1d4e4d640c4805b017a02dc66340f7962203dc32581a90342300462b8a2b031a1dae47a8bd2831b0e1407b88e318ae0d7c1bc8657188a13643b58325155a1cac5ae824524424a740c681890f1202f405b893a8ed713bc1c288e306be) (q (ReplayFast.packedGroup 6 0x3b020ddc3970d4e0ae48539019096a4a5c3218e0b242e08b20a1c4e309f603e47968586827b138c35384fb01f23cb40dd814705ba129415284fb03620e5c0a1813d0d0a0f8441f42a5854a2ad424c8ac0854b122c9318a88837703e426a84e3055a05f40dd8657094a13ec0d88397029616747738cbf03cf0a941a981e707ae34622ced3430cf61f12252c9c7093227320ddc17d0d4e13ec796839b0572195c80c8169252e418c3219025036212d4260840f094a06ec80a842115923db46518938894b081c2b384a48b0f41440d845259466122c249926317bd138e10f839709f603e479682ad23d90b7615c90a705ba31c20f3c379114a079c7cb929a85bb060c32e42ad81f213ec796821f00ee4b6210fc4fb01f206c20cdc38b177103e60d080f882bf20344db40f9a352032c0af8f3323262c040bc852503b24e5407c8651048216749d640f982be3ccc0658b010a4a464c0bc939503b2486c8f880f903460e7c52a8cbd07921f24156415f8346297c799817905ae057c8c991f109f6087c32884e30c9e18fc31a819b0826008c16e85870de50b762b386a485af13ec03b86e2843f3ccc0bc81a323e2464c07c839f14aa148410f921b2599087e0d191f114aa191432c81c709ca3ccc0af8a5f09f61b841cf817f006a0b7416b901507ae3b9c379821f26ba294a65ed1f10346148452a4a5389aa294c27e4a5f8c96297a65bc0cb16012da67c08bb894bf068c8f8865714a9294e3e687010f8e1cd43e28e8f16d2420c5294a55838e13ec991849309160e1c26a89ad1d0a2c72529ca5514a63e1c52f4c8b95ee126457f4c7f9bc211ec7384c419bae11ec7284c2386de19bc6c48f7507821ccc3984c13887210cc4ca47e789d215f482f87fd0fcd16ae269836f0b552f8621984fc821339240848d32907f20fc9564b6f8cb20d525b6c36b09aa0622290c6590c8a14820cdc17f03352da67c0892e93b31a9c36e458b83fe162c11f41418282007a4d7c37125b1255e1268377135d244e51b857d13b120d62ce82408e072fec2198c22802300444ab808b002216440f681a9133212f626a84e7145212f43a092a9161d022e00881a90b22022c00e870309aa244c3288835133e12741ea898a92271c0c26a801d122620d627484bd0e821cd48d8884a8e07195c32584d526821c0c1ea92688ff3127458245ab8ec20622045c01103da2da40d4801d1242275c9908657251228c2008c5910022022c5ff864b23b2314a1a8d19725390a5e0a5886a811700440e381ed14522ffc628808b18a61e0c24c8e93188639e40a3849d029621ac61442518932310a045c4990cae310a008c0110b2207b43fc83510c960b645b482970ca2111c5b685ab00ee0244045883504a12db61b084d5070609f43fe8c8924562c5c0c68c4a852f194414b4b698ca2289c1ea849714310d463258a0d269e301c1a884471f5609f21a8c98106a21c0a4e8c8f517c11fe63fc89d10b220e3c1b08b6914a241825b4c3d516cb2d9424c8497185d2d96624849d184d0a5e2748361198a265c14b882503192d464a4849912992d3e053801e965f125c8cb8a2495a7277424c89d8802300446278011038e16440f68a2917fe0e3c1b08f8b1ffa0eac219812f0f122b2c61448f189d2071c1d9857d17e6026c06e40118b2207b40088c03145a2b4c28982d907063ebc3c48e931cf2052c1f080eb1ffa2a7409788f095a707b42c88011180628b45e5836109aa0b641c18faf0f121e2c74987351cf2052c1f08ffd031604bc059817d0132024400f90d1069a0cfc0f349df9d26253e668817c80231644319801091bb13a420d401180221644325934f07aa2372478c01f012205f246ec7ff216d03763fd88031d261bfc0ca9279121900462c887f9129e2ffc1c784e909aa0d847fe83ab0f121e2c7498735032e39e49ac80dd01be048c018801108c604ec39088dd0dd10046008849918a100464788010929f16443fc894f13a2277c537849d18b529be1ea8c2c93d327a48cc8c7e93d3126424e83d51869277e1c784e909aa0d847c58ffd075610cc3c4878b1d261cd40cb8e7926b2037406f812300620f544ef813b0e42233c37449df8932465c62049d1980a264624e83d517dd253e3fc894f1322316c32b8499188d264632b8f8b08660f541628499184d1fe60f685910ff228341c1895092a712745174951a6a60d841d589178f16264451847f983da28bc32b8499144d1ae653792a08b232cbc177c7f903da0bbc48b85910352192c454801d0a2619445b78fab0d7116460d4859113a2245c28987490d5a498c4a889528b2327440d484e709a616441db49d1922e13544f081a90a2625844ef91370726139c93191ef09fa199c3e28e931d4e052c7e38b3d0c922cda4b0c48b0a25255e0d48512922f25840d489170ca2256c9448ace922f2b344b089e9122e13a40d4839324821b1424b8667223a4a244ab491783522744944891693d325844f481a910ee13a426983b693d325844e889e909ce33fc0d4891692c327843258ad312c219445b549618352258423184d5221e1cd42748331086209f45b74b098916125c5a849df92c219244ad42ef9612277c1774b218916071a4efc86916810bbe0f68b0913be0e1c17789de96131fe43258b6294df296c3c44a3d89162d623fccb6114de06a43fc8a3d159a) (ReplayFast.packedGroup 6 0x4ec07087130e41087e1468c4709d2206410f8996851b01dc325836b09aa1264146896503520e5c09e89b30e56443c95d8bea851b12642748819051a06a4602428d8932267a0ddc39b0375087e0d48bfc80ef087c03b826181f2275a03bc21f161a0b5c03b821f04c20a34152838509d249048d89197092e39e49ce814b1f8a199c176903507122b9a16bc077043e098414682a512922d4492091b1232e122c7e28e79273a2664176858712810a9627482a503520e4c92091b11f8a1aec7538667029640d4572914f15f209b41c4922521a90a964a4894309321edc4a6428d84c221a4130836f043e01dc26a8289054a06a457e886d15ee1d842d591b1031604dc14642a580ee087c1308949129646c424584971d4e16ac4cc8945029604bc16c84b502f90a36099837084c3087c58f848b092e1974592421f843e03e41308a3b0916125c52183d514490986130821f00ee03e4513848b092e0a940d4828d05ae282c59793a485af06a404d83d509ce28441c392410d8e178c16b9056851b12641468a14854b126449387b7051a2472130c21f01f228c410f807701f209844898923100a06a438081db141d098607c8077043e122c24b826103520a941ea8a0b165e076a152ca11051b465c0ed426189161674788421f81f20a341528261189603e403b828d054a098426a82890916125c10f82e7070a18d461d88d50b0e1ae45e6463598a6026c2cb85610b0e41341208ee70f9e2aca173c7b718320f545fd421f8f6e087a130c4d505ce18d41c2929f04c248745e746358f6e2ff2292cea722561cec39843898136037475042e78916125c92091b1232e0b9c9d887b717de1edc5ff809b0b2e15842c3904d0d76090477342e78f6e2f2a152c28d06d601dc1528ee1035212941c282e718de12744e88c3722ba1d8c1928abc85cf126462f42a580ee135417382a517fa0e1494f8261066a48745ef42a5858e06a41cb82a5135220a46118b1b1ea50b9e03b8499232e0b9c9d88c0485cf06a44cf428d89d201dc26a82890a4a0a341738c1111f60e149d887890f163ff474987351cf2065c09381230eb10b9e2748289092e301c1c293b10f121e2c7fe8e930e6a04bc09b81331cf2065c093814b001205f4417809b11a90a3614682c706d618d41738ead07121fec40188bf1d261bfc32142e7981a0e14173929e8c6b13a424586351d5a0e2482f87fd086209f41c988f08c6b465c24b848b0c6a4ec460a46358b0e300c1ea826117910b9e13082e717b9149603b81a9134206a42748525134e1d241d98977131a498c2cec3d51331149624589990fce2672290c48b189d138e1488bfe851b0a3462f84990926127461b83d518c912964048c24851b13ec36e89af094a0a3499144a589f61b744d7836b220e0e141c489e8851b0e241468c6d091631da146c4990926318203bc4a501fa13ec146859d0a4a138c290809f135e01dc36e4525894a03f4146859d01f218fc4708b1b0a490a3625284d5051a220407e863511c2122c57b8b1f24c61d2457546358c6a193c58f84970cbb0f54585464f89d21dac58946439d4e1cc48954635910203f43db8af70916125c47083d515e50a3625286350f6e135488787350e663a4c2748331087203f431f88e1229e122c1468bdc8c7f129426a84e9066210c439d910e8c6b135488787330e6a13a41988431110203f431a827d11c118d6749914f09162eec173c2b905cd129607c89d7094a18d43db80f90c7e1a1c526463f894a18d43db80f9228228b231ac0fd043d161e33f8e90894b03e499041bb83f64eba09ec2a50cae04f427d81bb268a12942c389ac894b06ec09e93450926161c4cc43719d4e002489541bb827a0a943538379055a06ec274837120a2129416c863f0c6a0cc421a8439096a30fa31fc13d054a1a9c1bc82ad03760dc482884a505b2126431a849d09d20cc421c84b5186918d625a84e2894b13a431a84a509d2420c198873308723a4c63b914f17d512962528b228c6b124c24c8b19103231821b8c1bb06e20b6409e8635096a427a31ac881037514864408c8a86e3220499141bb854a0de409e807501f228cc56982d9037602ec8418e0d0e72414438f810d086a10e425a8a20854b0a9409e852111c20b641b889b7093a12d44ca43718b3a0a9429088e101f20dc449084d502de172e52887fa8a430a9443143718b3a0a940f3813d128625341b8849d273e12d44a242a58b3a04f427d82a50a4213a410f8371273e4a2425a884f06611486152859d027a03e45e58371273e148424e84b50b9514869448a4e854b16740a3813d0c6a087c1b88397054a4e7c968834d09aa148425a92cd01a22c0c24e8435137a2bba31ac59d03ce04f407c89d313ba0dc424e939f096a27522cec13d043e0a9407c859d05b212d45b2459d8a4a23822c3c2d90969138e42b84990ff112d665b87d0894b122c2498b1c854b0dc4152813c855b0ae416e92d0849732ec12542a585724b52116c4931359079e1d1821e8377097456941438bc6199c47c413d81f213ec79681b1072e0ed427d80f90376138c3538f2d05ba050c09e81e71dce382c2d383db0caa16820f3c4fb01f206ec27186a71e5a0b740a385250b8106ee27d80f91e5a138c09e8143036206ec1cb817d0296195c7738e0b0a723cdc15381e709aa03443ef8ad30f82)))) (q (q (ReplayFast.packedGroup 6 0x256c1c38949253a091405887890efa05841ce8a650ece0b420cdc0f900ee066c12e8adb019a46a4575419b81f2068403b896b019a46a44bb40f98342134407c84e70336200439a87c7091613f424b86d5034609841ea81a31d3909861ea897e8337066c8f881ec8337068c59040f981f207b409c83871ff903e60d083a3091603e209ec38711d103e68f881c6819b3e047448892816325dc66686648037005c00d8f010199024621a892080ef135407c80b1058e024403b801103da0bbc09e86510916066a10fca0f0c660b5a0cdca0f0d1228ea07cc1a90122194416380770022122c09e80f9016207b44918117a51228ea07cc0b101f103669318bc4816313540cd80b1058e01dc008848b05de04f41c784e501b2045c163807700220bbc1c784e5043e4a743c48e931d1e240c0ca421f858e01dc008813d012211d432893c28163066c09e82c7012201dc00882ef043e122c0d4865101621d244d5421f83360244163807700220bbc2458651035202c493189768337087c09e82c700ee0bbc1c780910022139423a82610922122c3288b05163e0e240cd4261827a0b1c0488077002219442458749163d087e16380770122004432884b483cf122c2488c26837741ac623419b86be22044a4413d8c96024609e82c700ee07b40488a2e827b0b1c03b80110926066c09e82ef037621041a88c04833706a4163807700220bbc249819b0a4904f632b813c83770b1c03b85250021066e058899e8327148c27e413d858e01dc49d801081f30b1c03b81ed13ad02c6482915a81230b1c03b8493002101de03b8651016203e45178077032604f404880b101f20a9209ec0b101f228bc10f813d09aa02c407c8a01122e3e1a0c9c1e7027b02c407c8273027a02c407c821f11c2057e2498a2e827b057c09e81bb016203e427382ad140228bc841928d2109057e13080b180ee194405840e398be124c62940b18162038c1b082c700ee118c10f819a816302c4071836109aa0e14274807708c60b1c32b8193022f045c35840b181c60d840af82c700ee118c32b80910162066e2d584d5070a13a495087890f163a4c39a8e79032e39ec9ac805b024602f405b813b0e4223b437440b18162057c03b80e30cae066c73c814b0c3607fe04c912083373a4c3c4878303fd038e03b815f0352038c048938681c7038c0af861b0161045e3fd88031d261bfc31f40e389aa01dc0af81a90132038c57a84e90cae301c0cd836b01bb037435840b180ee0b1c05881170cae0aa4231828905190aa626a8361070a13a4163846303261ac415482e70ff5064e31a8b24822f02c40af81a9270d02c60c982c700ee057c07e82890cae02443218117016116ae15484d3070a13a494f82e785ce320a154c73d100a4d4208bc463051902c61b0838509aa16ac73c80b109d20e14231879b0f121e2c39a82e6816313a41c285ab032e39e426a8af110f2298418c814d0152284c7fe409185b2051c15c839b214e05a47488a7102fa1a0432c81170122044c1aa8023003e0aa42db80b08c8701dc0af81a90cae118c57a8c0706da190c3fd88030dfe0b1c0d484d509d23a4c0cd863f832a0b9e749819703721cc20c9c07702be06a40a380990326195c07182e70c7e0e1495089df0f1118fe1c285ab129d038e15c81fb228a429c979801f01c6094c67042e789d20b9c0be814b0c7e190c3fd8e93032a0e2c5de84931785190e2be8c028c7f30642498c2482a730640a98bc48327057c04c8077028e195c0dd817d0296064c1c28e791d264a7c2d5ce930f12477c0ffcb2d1f0e2bc20c9c15f035201dc32b819309d2135427e8af503fe0db435887fb1d263a9a0ffc3d50e05064e27487c50f8e3a4c3fe8e79032a0e2c5e08bc51d5a2b920afc0770ca203e427d81b109aa087c2d588e1032604f403b849303fe1ccc3fd816f02bd16ae26a81930c7e16ac3fd816e8c7f087c2d58733109516ae528807683ff0e5c7478e931e7a1aec0ff85aa8327087c0c988e10a4b124c58a4193843e1354274819309fa0b1c09e8077028e06ec58b84d5162a10c4231849d0a4a0f545734525a17219bc4088f750e8e052c0be809f10e20dbc2924193827a087c27487c51d263a3c31f88e10c860ae41cd81fb228a429c18392f3003e052c12991b90325190e8a78caf15dd18fe03b8a510f8918d62498b2c8b5719145b7421f8cae01de03b864b043d12d6245926315d50d7e57b848b15f1087e10f88e316290b9e57f849315f10b5e51b848b147d087e03b864b043d0ab650681a91241087e07c821f26410a962498a2884e706a4506421f80ee192c10f82d7070a0dac03b8273054a2f7c15c839b20e24182152c36b06f2220427486a710f639e40a582ad16ca0a945e742ad827a1cac7a1427385ce0b5a10fc0770c960b5c1c2836b043e01dc24c848b05ce09cc480883284e722041af83790d4e2f5c0b4827305ba0ab40be435f827a1cac4bd42e786d60a240db87890edd0b5e03b821f05ce0b5c5fe42e780ee192c03b821f0932301416bc37920a1087e10f8289058e0a3414482d6836f1354440838514b606dc17842d7910213541c2835f09d24a847fe87890f1604dc0998e930e6a39e40cb81270013322400442a581360b740be428d910213541c284e925423ff43c4878b1d261cd473c8197024e016c09180bd016e) (ReplayFast.packedGroup 6 0x1e243c5843d1d261cd43d58e7926b21c8c09180bd016e04ea157c09b00ee165c2b0853107ae0f64869820d200e23aa115c4e7013601dc2c88b5b19d20a345b0831f0b2e1584534853121a505961ea809b088e02c41c3807713c227cc4eb8a29253a217c6748ffd0f162804517812f16e205942cb80b307ae0abc1068e0b138906de0048021001608ac03b81b706a2339405b832716290d461b0844709aa06dc03b8351016e48845819359092202cc58782af14a223ac3c48ce286a32b641a88649174906de2c88acd169a06dc59a83dd093a2d821eec8ef09222d6a115c0210016062e058807713c228644f989d70922217c24e8a29140223bc51740218012002c03b84fb0316026c225811f0bf2404c211822b002a0084462861b0b3644a417390b11ef10a5e90e8bd68317002400584fb088e0bd42fc9013084615ac3e481292136105440d822b0dc20abc30840518f2613f2004c0091806014414b8009024f2bd426a8b410bd2455c85b874b10161ffc0a5873510de2db2028c00918060a5c004800b15ea135414484e901fa01dc17884fd08621ffc1ea8bff0926498c6028bb90316026c26a8b6d024e04bc059886b02ca2c04028815b003d0dc61788be086b71abc3cf42f18f8a3a4c75387c70e6a13541b58b6d024e02f409182b59d260e4c0dc837082cb05940be4297801202760588a0c8013027458982970012027403b8b5f016e2e8204ec009052e02741b084e910862b3204ec29700120d849d88f8b0f1210cc7498e8f120e13a404e83d510862d6a04ec8dd1699002614b800b00120272159c42b0296222a04ec09d05660a240c68bd5189e05a41ad8a6f07ce127412a8c5a856701dc5d0409d80ee124c2488ba109d230b462d8e9517aa0274146831f155d0a361b082b280130a5c005846300120a3415a846300120bc41ea8b0e85e33e2c2198b02856b118c004849109260d842748b03162a498c574809d14b20c7c159c42b08f61322146c07715b100261b084d505120e1427480fd051a4ec47fe87890f1604d40988e930e6a39e40cb800926b10a5e0588a2d001602c426a89d7070e02c471e81db9462076c51483d50c92254c50c41db89261924517400b8016076c5fe420f85ce0aba0edc00b052e083c26a80770916076c39a84e90f8e13f4218827d17fd083e058807713de283c91e8499142e2854365848b1422125c505809b0b2e15848b983db07ba14c486989c1041e32aa14bc00b01622ff426a80770916076c39a87c7141a13a427e8431052e09f460a42978ffe091e1ea84e283b712d4292418b8e6604f67498e8f01bf228c753400b83b60a5c005864300ee2b6c24b848b15ae0f5456e400b827a18d405b8b5901fa037c1c28c4900161e2425640df836e0d841c28bcf111e1d8c18f8aa8816f06dc1b084d5070a13a494e92210f123ff40c58e931d1e06e409a8131016e39e40cb86c508f6037c3968fac836f217c0c6400b85120d8426a8601070a13a47498e8f1cf21b1423d81b7095a12743c8800b269106de1c284e91d26065c73c82890c02091a0c6c361112606dc3c4413d80ee2e6c03b8497091604f4159889103190ace26a84e909fa1804218836109aa03f45c9800b01361ccc63c400b86c23a4c0db800a848f3a3c02d86c70d8a154c123877d05660bc415a8674848f091c124871880170e142748e790016065a159c2f10efa0acc0ab429783b6135431f82970c8718d4586429783b6135414b8c4709aa18d431f42978c7e0e149d887891f163ff47498433025e04e473c8297184d18fe03b8ad909d201dc37684fd174210cc5cd8b9309160f545ce4635870a1be2005c05b087a1ea43898727001516ae058835e83b702c403b89f3144e200439a878b03b6275a2bdc3871ffa04e451b863313c5159e25a8af70a4b200456a44b596da2ff409c8b8487334a744f0435f80ee27ca173d0d30b3215ea16bc6cb0f750abe04c811e855b05240c08fe48553135460d425da63a267a0fbc4fb109e2682028c3c9012e205c1e4907b00a102c60d181f7034202c40bf81c709ee058c7c4856723e20f5415281ed05520ab421a8e9d04ba2c0a156c4d50cce139c27e8dfb23de1f1c1c887fd21e22d2a154c0b103ee06840e3817f09ee058c7c48567054a13548f881ed07aa199c154867f133e260419a849d13290aa62738eb712ea1b14409870111262602152c81b14c507de058807703ee0a94154843515b22c0c15681a315e90ab6066827315d10aa60d08946854b0dac152908304ba1ccc0d187671d1e2da40b0839d235229945a080d107220914199877c854b068c0d080b100ee25a44c080cd12ea05841ce8cf5073205140be8491012e262a139c16114ca33d407880f5037e44520fbc1a303ee135403b8ad906ce460457a41f7834613940fb4261930233a44cf41f7866213540d091b51301066e4c480cd12f903e62498491132502c607c80b10346066c27381f715ee0cc421a83d517e107de12e8b0c8337066c0f683670162068c07c81a112b625244c18391253a091442f878b0e0a25dc157839d07aa326c9a2419ba3e202c605880f903462ff2058c4d501f206841d18361038e13940cd81ed01620e1c12e80cd159e2bac7d38161073a1e247fe88f3201a3a3c097843501e207dc0be8b050cce0e9c3e840b1833607b41b080f90342)) (q (ReplayFast.packedGroup 6 0x24685b82b480d70024048806b01260dac21e816f04ba420c3998e93192209545b083971b120a5a12ec16f087a024c035899f04ab124c25a416f887a002408b8091012601ac0b786d3088215da0dbc493133105be274816f10320cc47bb849307aa313a0b7c3d51332124c29184d509d213f42118c5a812701ac048800909aa024c88e8667036e2a140b741b7801201ac049911d0cce06a404884d5022e19247e282551015024e04881170c9201ac21e80930122045c0358649087a06dc1ea88e1133a0f742be41b79342024e84184d10e6501ae0488077087a01ac0db898b21061cf4402825d01263afc672425d887a01ac04884e90012262c1988d1921061ccc7498c9106ea1b4c96c8b4c836f01ac048843d022e19240499289087a01ac4c5409389d226540fb833080d701ac356843d0122135408b816f0922172c470406b812213a4484843d00d6024c0db89a0812702442748909087a2684049806b012213a4484843d001201dc369907b019612744b7893d075e24da049c06b012213a426a843d022e002403b86490db2024c2cc86a521c215a42f98cc9086213f43e382558e6a212a049c09109d2242403b843d022e0024324897100d61b6449f907b10aa25f4248825511c101ae0358091087a1274274890909aa26cc04984e9121213541b889b280d702442748909022e192404884d509d210f44da8c1309fa1f1474780b100d60bc20dbc009022e01dc36984e121da19040de85850ad643820c5c8e51bdd024621e85ab0162135404887e910061bfc8418920812302440588a308123045c04881b700121b4c27090ed0c8206f40c5856b2391062e21e8009016206dc9b080cb0da60d7c03b907b1ab607144e240918162286424e843d0162097400481b7031610f408b80b100ee192436c85990d4a1fac32690e10ad2008c664843107320244944891e87332224494418b887a02c40c5825d924e0e64511418b80ee02c40048117087a09740db86490db241ec0c58091262a270a048c0911165062e0c58df8812302c426a878709ce024427e425d93e20e6448c41b7816228b405881b7087a24848a08a30836f06dc08b80b10c92097452584930a490976058843d09ce206449041b7887a02c412e84ad086606dc26a84bd09ce420c1d98928897b1cd464c41b78162045c21e825d095a19240db44ad924a0e6621a888884bb154c48f41b7893a139c40c8926822f045c0db8b0c84973a4c1c9912b04961df20dbc117092e122c58783d51605045e08b81b70162289c12e84e9066249a449d83d51885045e0db843d001202c403b84ad0732045c27484bd21060cc439984351d1e4a2461b921322390e6626a892313560e640b784e902871fec4018e931d1e1e1c8958ea71f8a438c27e80d10296050a1ccc521135625ac1b284d511c2269c248898d223a199c1cc452189d226ac1d9857d131a1fec268c13d096912b60db800901620dd412e84ad21ea289c84187331d2632445ac44ad816206dc12e84ad097b13a440c8c46895b1a1c51b425d836e10f44cb41b784ba0f540db843d095912d61ea88e0895b122c47041b7895a097421e84bd096a122c26883d5036d134627484d10012032c3698597017604e41988d53086205ec48744b5887a12d412e44bd887a09742568521093202c4517848b00121b4c06580b101760dd42cb90f51ae635fc25e857f1df247246b0821d138912f605884bd13c9148621e80b112411346058807706be25a424c8077174600241ba911d21ea199c9278590895b097421e84b50ac212b42688d6d0862148439d87e28ac310f412e84b501621a1c245852587aa28fa25ac48b0b39097625a843d0162447c24b8499144613a412e8330896b02c424b848b001210f403b84b50db214944708a1b0ac212e47498e8f1d4e3f140a586670d4a163433186311fdd158603b8b928a4b002403b80b1087a12d424b837520a214942b38a1909d215845c945678162122c25e8b088a4b10f44c544b5892e12d4245898b0a4a154c27485618e7e20022a9c6871441149644c8d6d143912d65cb896713e212b62748818887b06a40044423a16e0bc21eec13d0ff50e6654286b084a3165c2b0422b88f60f020dbc25118a1062e4fd81c5139d02de2d685ef0ebe1f9204ec78911250026115800901a2062c05b80ef013a0e640db818b00150e6627480770ace1ccc7498393032d02760c5809c864f2e3c2498b88824f2e1c24c8b8e816f062c60180090162062c05b80ef024e283216bc4e909aa263c27e838f0f8e1cd4157c59110022d0a115c0b11795062e05884fb03620d8400480d1266a02c44eb80b1001208ac077835f070e0b5c15783270f161cd44008a27145e062c674835187aa28a2193d29d095a27aa16bc38712a10abe058844706be0abc3c587351002192451342af80ee4a7467182d7137508ae05889d70162002407783990f123a3c4f091571459056e0ad8cf4816f2bd450684e913023d7c1984009816213ec00481b080430ac4948914e801302dc004800b980a124c4c88bfe8013002c00480b7004202740dbcaf5088e01dc5c28b41036e2ffc477827d0b062ee20dbc39309ce1924603849107122fba0b2ce0b152102de0108009001606dc0b283d507ce0e1c300846301fa08ac15780b7017b2c542498b0e816f135494e8f8b1ffa) (q (ReplayFast.packedGroup 6 0x39e00481a1001a111c08c8a3081c306840ed40c38c92003205ec649146100c64fd80090342224c504882b19c6273a012cbf7092e303200ccbef09222ffa006c4d5001200c404d80e1001a006422180ef023e06a4059802501e6061c9b88c04804b06a400c8c050062026c0068019035200945eb81870aae0c4c5d14025801200c422180e1013603bc08f80c303520304126839b0546081400f815b05de0024018844301c2026c077811f0166003426a93591e261cca00cc1a90012038405e8c9f004a00c407792c50bc60ddc00c812501ce0034088874b10163b141ea8152817b0064012812501ce003401882cb0179039e006800901c200c404d84d5070a08c42ab831b064a039c64f8a8d07762a3a088cee51771039e19a8b80804b0064006800901c20934018809b073620ac079802501ce056c04884310689039e16284d50bfe1292012c4d5070a08c42ab8325066a2a0200cc00901c209341bd80310136080c0128125003202f432a8f73193e03bc9628f3722e902f6006803101360a641c288650aad00660128203001a13a400480e101ce0064068812706c20e1405e8196804b080c004837b001a0384018809b09f613840eb86570dca3bb42e68025022208bc14cc3d5064d08be1c2855706360c942c58a7284070034018809b093208c45fe8031001203841bd84fb09c2075c3728eed0b9a0f5c0124111849a0e6c78c400d83520684517800901c206840068111142e0acc4f7837709f61b8410189fd1dca3b14405420399ee01a2088c1a1056600344f786570932283a006c00d0566002407081a109aa080c1bb82b501e70ddc1268069006a044419b400d86c20acc00480e1034200c404d84d50c1e0a64060800d137e3a0c11780f285330a644f642b5856a3e1c19a8a08856b1e243c58e8f1d8a3b9450442b383420acc50641d7849a112c3058641056a075c2cd821706ad0d16077811f0546081407542b381c20c84018809b09aa003622180ef023e0e1c00641258012038401884fb05cd03860d480e1180a04941af82b285df0f5499142b381c22d82092c12501c306a41778031056603842c88493068a0d7e1c7803101360d841d58ffd0f1204bc4ef42b381c20684249801113e503860d4835f006203841c782b30926077a159c4e906ce0aca0efc3d517fd038607081a906e10386274836709aa03f41c2832103be10ac24980a90146016c7fe83d501c204d4098888310410dc61ea8493168908c61c2823086bf00c40d0849306a10d161ea8b8886630f5460a42b381360c84159432f834227e431989ee85e300445c242cb89260f5460c88c301250b1624c8b8684630c842ab4203866a27ea0efc4e9070a2cea0c3c38b070a2f0a092c1a1145d00c60d48031185e04940188009030e068461681df040613545e388f50cde1ffc6f34203801206840ef81af073620ac78992350f12081c102881520aa2fbc0cf8b9283bf1354118860f03bd061e0d48031024a139c0c38b5517f2106c61f41878062049461684d5092600442738b9306ce2d3485b88430ffd00c60d480308123139c26a8f0e8063139c00480310512049426a80fd093a024421984fd0f8a1f1c3e68e930e6a1c040c38de71e26080c96b939d1d1e002474986bb1e262d4c5288ee7181e31ec4008b8e84073a9c26a8bc3115e0ee20c3c4d503424ef450a40918012068427384d51842292c1b08091058a13f2048c7c50f263c4c5f540318352049407e849d03420b1416584e709aa13f43e387350f8a0d9c0c38aa3160e00c40988091212230820c3ca4b142a210c4f54125835204940c38203185e00241268a0709aa06840ef82f111ea3b949208bfa85e32f3419a8bb6840700240c385d3040508c65058ce713fd061e0d481250342061c61784d5092600440ef823117060cd45cc4231892608c45fd88b5012508c626a83351861077e50583351449061e09281a1088e30bc24980111726002450c849306ce12640c3829906422f1c2648c27119a30a20c3c1af17e62fc4270829308aa0ad40ef83531fa1049600484d509f606842238125049a17e417a80ef220206a41ab9013068a0cec1cd92930f920f847739225023e03ac11880b302ba17dc305812d0b7a04bc64e81871a464ca2092c1a9024a111c24e84fb0dc2301426a82f10bc6189c2de8c5f16c23f7493d42f182b2317a092c125059712440088ce4824b0684223849d145e0e4c092827d09223142092c3670012174c1bd844709aa1cd45518b0701660a0c14082430e0a0b2c60284e706ce0b1c00484fb024a155c2f1841d06ad0b9e04d84470bf203bc77d811f0736186c882859b05ce0d5a107c39b0c36434c0e9820e85df124c008422f98e208ba15ac5d311b50a5e2e985fc84bb0d3446b42558186255a045c475011505be2c88b3080d7096c0354011858e00420a1c2c705dd03060608a9c822f084c9cb40bd89de21ea058c37b17550026058806b087a02f426a8077162e2b644eb84e900122c5424987e902862382004c16f00d602c44eb80bd162e002408b911d0cce49ca0b7c06b0162275c27480bd162e10f426a8255076d045e03580b1017a10f44eb84e909aa251c589876b162d02f603581170c9210f40b7825507aa02f212ac947086a2c0a0b7c06b022e02c44eb84e90c92135427e87c514a202f2049d261065d) (ReplayFast.packedGroup 6 0x144c2458a2680f301e400880090a2602bc060859124c603cc2698a6b16c22cd444088a9168103ce9318b3d1102124c5a588a916ed030605780090a2601e40088c910e821d1c4089263195e3eac0048c5f17b222a44408c06815f004403c80af01820024289926312ea21fc45489808183234400440af8012144c249926309f626dc4be88a9036101e603c80110182049c32480af1a720022057c591015e22042498b488183002403c80110a2634e432480c101b60f043368881180903062898d390c92195c27484d5092625bc4c3835d212210c4146829302c902be4af8ce912a901e600880af024a01e40948b6b11020304004851306e6498c079800f166d01e609280af00f20042092c0af002204a44d580090a2604949318977115221fc4c1412992c2002203cc15311c2498c648893b1d260024245878918962f3c03c88a9031903ce2498770815f004405780090a2624ec440864b0d9603cc0c640af8022002428984fb024a192c36580f3036100460088a2d015e00448b489e0817f0d747d340af9242004627480bf028600441c78129015e32443a38811091642ac0dd865118b504a605f814319da050c00884e9036e41ac40887870cae4df43288128836f064c008415188fa10443d040bf89d2054c05780bf10ee054435684d311c213f409e87c482a3054c5ad8b6309262d843248a3c817f054c64887410ffa02fc26987e10fd22e8205fcc910e8e204406d84e924be0f0462e8c4f0cda122c62d8649037502be4ac84e9036e054c4cc806b133a02bc412906b0e96202c1158151017d06de0db8153133226844cf8649032506de0a981b683af124c4b741938916265a0c6c1530522071a0b2c31f1279054e00e8008825313942498192824f144c004412588ea13ec11641198abe0c3208bc5f901a24222088c2d114c903ce31d86470ba63fdc1a380b1081a47d2076c6a521c248e47ad8f5901cf07340be409b8516026a06fc1c10d49030e12285d4813b10e4516409b85620e2c17d405186ba4b2a018c33d01d90096947826b113607ac0098f04803316f4133400d83520024006802501ce006402880310186091c004809d0136301a061c01900a2091c061864b0019030e01884e909aa0144004800d004a039c04e84fd0f8e1cd400c9113167d026e12684e909aa13f404886370f8d0066004802500a200c400684d501de039c00c809b0886047c05980c306de329439987611d263c4c06f40c380a2301c00480250c1e006402880c3006103062c8923d1685022e606848b18290096088802500a200c40458c0701e649d2045c0c1004a026c00682510b2e41341eb83d921a6083404541118012003414b80c1004a014401880f30e662ff4245880105e103ce74783d5027a438c60a85e9168903863888cd681bf0cc48a78bc081830094028800d0c92030460340c383be498c5dc40c180620e4c274838881170034626805102c9009600c80510062022c060847500220094218827d0ffa38ba012c4f5072613a426a84fd05ae3bac3e287c701a2178c81c873520260abc22390b70049030600c805109c5022e018839300a213a400684d500120dec14b809d09fa47bc04587c50cce13d481c906707be0f8422d81e0813b1ffc601408b8012003414b801900a200c427484d509fa1f143e38e931d1e1cd475382af011602740f78c14813b00c426a809c8033003401880510c92006452887fb1d42301a04ec4e909fa1f143e48cd6811713a426a84fd0f8a3a3c8728de708f62d12028c03101160274077838506c2135406180510182037c1dd84971861037e1dd8c4a8183002400680e701be311c004800d05be18d45d0405180a2002430782890182122c24b8c29178e06341f080e101e50146004860f01be0d8427484d5184e2f3c219805081bf002400680e7188e002400680e7018218d406f83e101c2125c5cb40e184aa0b6400f40df97aa498c627409d811600c4077838506c2135404e80c38136110c71d811e813b002400680e701de093427484d50c9202747d586b310161d043c584fd1cf24e74218814b077609f47e290e301be199c17685e324ea2f8c593829c813b31747c584331861022e1b0803109d2030c045809d01c20eec4218b6281c33174623848b247a00445d0409d8062022c7c580c3070a0d84092836109d204446168c5d274a12443c48a51189d022e7c58431001a002404e80e10136165c045811707aa2aa42458aaa81c3027406180e101e6079c00840f39736125c5c940e18c6a47a4625409d801200340708f8b018600343288431013a2e945c98fab092209f45ce409da3d230c42488c5311de294404e8bd881870e141b0800d00123e2c2188119018603cc092cffd075604bc565878881e70d84274811101e600442458491186904462198843169903ce0798497188d03ce61a86351725022e2c988351dba07541e9403183422834018808b0342289c24583508117139c0458009001a039c0d085590551039e077824d088e44042fc820e8063139c27d8009001a022c07380ef03421354018809b0886047c05993590e7a20140618ea1146100c600684d50ca2156427e87c70f9a3eac38086490061039e17a812905ce1f22045c1a1141a47a404540e1813609441e383d70c7a1a32045c1a101c2039c4f0857b065e0044045848b043d))))) (q (q (q (ReplayFast.packedGroup 6 0x8ee0038c1e8463001c60e422f800e2b7a116c00712d908ae0038b8a843f001c5d74217800e2ec2107c0071655081600389da8407001c5884201800e2bea0fbc007165107c60038a7c83df001c53641ed800e29720f3c007139107860038a8a83bf001c54a41db800e2b1a0ebc007156d07560038ac48377001c21d41b9800e26c20dbc007168d066e0038b728327001c5244191800e30f2087c0071855031e0038b9480db0e4c2778fab10161d047e281950cce2232023c04709f2451418840478322011c03681fb03aa0a047f88537012a08ea023c4f9008e09d40fd8237014f029c0878c6680db17e40c8404789f2029c0c8824d0736064c036827f06fa011c10b80c7084e18e2036c5bd0ba200040364193832213e40fd824d01de029c2e38ca91e9a319c36481d51fe214dc11d418d8a6e3fc20b2c4df0d9a14220afc6a90d56008a03bc4df00ed0566003898512f20c4c4b64153800e2d7204dc00718a90086339838f0042026c4114143800e28aa09ec007247a30ca098c00718ad04a600380e918b1049e0038b9e824b001c0d580e881f703ec35040f9800e30745fa8c0a81e7040c6c640e3800e2bec9788b8a817f38a471283ef017d03060038286817f001c7148e251b621eb42338ef0817b349c71283ed1c4d02be12f8768813b001c6004091800e2ab2045c387215501e61c3890a80ef1b34373406ba2861ac2016c0070059014e18b8752803b0f9c042400b800e002a008c08d040248ea006c35d09da3312005cca715d900262478ab8800f00440048077001648c4003838700d60d8417c800700f209a4004807700220934006801d00160e7c0298bd480f3001c1b0838700d60be4004807700220934006801d00160e7c0298974800f01e426a800900ee0044126800d003a002c1cf805300d613940038f5f09fa1f147478b6880f3002403b8011001a001c4c0405386ee218402981611dc632cc928400b8012003403b8011000e2f2a004c00d00f20044004806b0116246c1b990f50346002c50f815e8017002c2498bb4811701e400480bd001600445c28881246227ca03cc08b00f2002c00880090346287c4f9408b80f2002c045889d1719022e05e800b04d22e1203cc00b0116002400881a300f2027412683971cfe02444f9409d80d6002c4b8864903ad022e00580bd015e01ac27284d500f2002c73f84fd0f8a3a3c0458f81013902f60058968815f2ecc1348b90811701ac00880af2352022a057ce8f001632bc4408649171d01e6273800b0022135403c896b174e02bc21c881915b6280c0d189f4815f25ac5c38269174d02765bc896304d22dfa045c00b13e501e6245806a8017003426a806b09ca0024045800b002202fc05e807906e6287c76290f503461f1c04e84fc80f3002400880bd00f248c45e5407989aa01ac00880af019a22041348bd5235201e2057c4d500d613940088f5f09fa1f14747813d015e2da205ec00b011602fc0048011017a287c0d18920817b01ac00884fb130246b405e40bf89aa002400880bf06e643d40d189a118ba225451840bf801200444d08c07110209a4518923118b9022e045800b002200240358493003a038c50f81a3145d022e035849300223014066886311022f5c8d48a2e80170034005837500220e5c85a800b00d6124c0048011123609341cb81a30a460244517400b801a02fc0058011001201ac24980cd0116145c05e826917a902f60668974811703345eb400b801602fc26a80110012007428b864900d6122c5dd80bd01160e34339843923dd02fe00680bf0182192400880090a2e01ac2458c47070e01ac24584e70eb6265a060c649052201aa05fc06b092600241bd8011001624ec05f864100c2194c10b40bf870e1354273852311e502be8d48a0d00f3027443e406d849a0e6c2308217049a0e6c2308ecd040e01b4110827e80c3174c126819125c100460358079015e018400881ed1682033459a849104e62d32057c06b00c228f2035c00d024d018603c80af00c222740578061002203f4004851309162ff42488bef04e649045b4406181fa0024289806b0722139c00881ed01820d7442180bf19d21e243c587910e023a3c39a86c70d8a12442f685eb0ce2135440e847b08ee3ff45518781037204d409880b5020204143af877f0dde1e8c3ee87db0f3201842869001051607c4382850b059a14d2060c0fd0012144c0608493180e192460240c181fa0632057c00d09aa0024289839109ce00440f680af018203cc07c80cd024a1acc27e843102b249042f186c512ea199c1ce816102b614741868ccf0e210496006800904c2144a07cc00d130103ce00680090326144a060c01103da0da400684e71302210c4ce40af801a002428984d50926139c00881ed015e030407980f90c92066c532816102b6049407a80f109fa06fc0fb87d102f903e600680090a2600440f68493018226dc32086530d1a0f5c07c412586ba0e4477a40f3931219244c340c1801a13540048513204202f4060848b1355030636585d30c8e18ec206868d0b021884218887c817b0034004880f0a2502be00680090a26124c273801103da26044d0899f06ba210c2458649134d01e60d18011801a01e400880af0012144c2498a2f017a22a438a8a00817b227450640af8012144c03c80af017a057a057c0790012) (ReplayFast.packedGroup 6 0x5f20b5c19d044a031c02881a123e2058c0d184f702d60b9c0b7819b064e067c142878b248a09820bfc80104bd05ae1c18361044a068c02881a10322031c0b184f702fe0ea43c587350ffa09f41168ebf100205aa13ec38306c20ea43c58735064e0a1413e42bd87060d84152c3a90f161cd413e42859f121efc7b48421085a1b84935427d84fa041a0cec19d01ea03c40d18051044a06fc152828502b10a960d18051044a06840c880f101ea06fc06891f102c60a140db822b04ce482440087330ece0cca142c1a300a2068407880f5037e06440978c8504fb13641394225805a06e60d082ae82d706e487f827c82b308ac146826711ce08c2083c3610312049c09c8272818f0f5402881631fd213dc0638a651d3e3e242d483ce818f058c07880c707f2075a063c1631fd20bcc22e80d1034601440d081a5032201d40bd8e8121de0cf41a6849f013a15042a48e9f20ee3d3414282af075a1e3c38f810710a20ad441b8202817b02740a9918f052101460d18163034a05641ea817f07be014419a82a503ae01440d281a30342056401680bd07aa113c08780c7044a027409383130521031e0ac81a500a21a8c03740bd82b20694028816323e20e7475a867f18ea0f5407880f5084205ac7f48095021e375405e843707b101460d28159005a058c8f88051073a3ad433f8ba918ea23bc1ea80f101ea1084365859902d6031c7f48095055501460d2815902c60f7c8f881a309ee01447c486770c9a1a34016809d024e0a44101885f02a50a5605d820284ab08ac133923d0475075e1e68fd51d3d014602886cb034a05640d181d6844b089472983f51ca908961f783e91cb1014612a91f1034a068c0ac8599005a0bec028822502c61a7c04e82f505d60eda12ac159034a058c1ef81a30fd6075c0de8647004610348c28621068e108480641d783be00b426c81d70456318c10b41df84ce47a412a41d789b2200439a878b013a224c631828682b305648f881a1034a075c5d488ef11421b2c13e822d247a06e20acc1a5034247c40d182b306c20b9c0b184f705de077c13e8f890ca2199c116815911260ac417b41df834206940d182b303be192c15e822c83bf06940d084d903460acc1c391590371075e0d182b306c20b9c1c38163133a17a41d587891d1e1d9c3618667052a3be417582ee80a3077c0f081f103ae20047598050876f0a4c495826885ef0bdc3c443a589e6059204dc53d0b420f5c2d34047a08a3c5474f400d8136106c0d5809b001a2e8460183a5189e011c0d283dd1459011e6018c5b001a2e841b0838709d642ac336881307761c0418d832525423e9c5ea8aaf16262d7c4168046874b267404d8c03074a316c1e0800d17420d8447a84ef17aa33140b482b916be40d47ce8667155e0c941dd43a5813600345d083b907b22f543258c5d09b60d840d28a2d23c21ac2006c2c7001a0edc04d400d9742026c0d5809b133a0e9462783c7034a28b420e8c5b07da00345af43ed88220fb220ec3a519d2313a1e3c3a317aa0c4c1dc83c6874b026c1e0841d18b60c841ae8385074a1e243c5873510022944623441d87720c4c1ec8bd48823026c1dc81a5063e28b4557809b0d9a137c18387410e6a20043248c46860f07ec1cd8ea7060e44aa1f6c38718ba136c74283b916260c7c0238aae87bb0d841c9864b233231721ecc3d91742192c20d8c5d23d2300a1ecc169013613c433f8f89188e2afc0d28a2d10021ccc749912b076e026c0d28a2d063e2abc0fd8b5f01b60f721dcc09b08222e841f68c5d09be06943668a2d0836300c1c283d90c92311c40082bd0e6a2f543c581691ef60ee21ecc3d9083a2f521ecc09b189e106c0d28a2d08222e841ec9319188d107620d8c0308222e8404d83ed18ba069451683850d9a137c3248c4710021ccc39a8e930f163a9c7bd814b07730ee458943ed813606b41f644118822106e0d6809a8823192c62e83ed90b2300a1ecc3d918050f760d5899c87b319445d083d9145a0f7474a8c4e87bb026c324806d18b90f660d2809a878f2f5462d809b078223d460143c1834a28b21ddc38721ed0ee637386470a3219f408c80de876f06b4601416b82d61ebc00f43b39c9a4bfc724439f9e5e3dba183c0d1029643f4183833d0d82207a1ccc6d119010e3e0fb81c5043d0e3616e901887131a6414c435393ae170c51843418066485c1a98341000216f4896437d915202720c8c09d06e206440984371805a0aba0c8c321024d04a609484db0352318c04e413d89b629aa063c191027a031a1afc33d1a350d5e1a8835f06ae04a21afc1a901390d5e3c2890c86a306840a143458d320bc219bc26303a103a61f787ad1db20aa2003c00701d10cd600388c08663001c25f432f800e47f2193c00719f501be003806e85f7001c97442f9800e462217ac00722d90bc6003879685df001c4bc42e7800e257216bc00715a10b4600389e6859b001c5ba42cb800e2212162c00718f90ad60038c588567001c4c242af800e266a154c00709410a8e00384a2853b001c2534299800e12a214bc00716710a4e0038b7c8523001c5e9428d800e2efa145c00717cd0a1e0038be884fb001c4d24273800e3112135c007146909a60038bda84cf001c6054261800e2d9a12fc00718d109560038c6a84a3001c5024247800e27da122c007148d)) (q (ReplayFast.packedGroup 6 0x7c412d806300160c5c0ea86d90d9e00348a081da80c7079c0f882c9059e05c400686d90da6018c1c980d5015d05c60f381f106ca13bc59981ef0176079c66f8184821f071409340af86d6096c031810f071e0c740058395038a02ba087c4db03e20b3c86c8ebe815f068c26d836b048e0e4c8878c9d015e1cca059c10f01662fba087c1ad021d02ce127817101660e1c26d8e85160505c60b88c30816705c4618820917260d8c1c383ab06c6069c3c587350ffa329489280b30b7a082c2778cc520622d32104c387197205c41168209144908b60b881a706ba0e1c2778cc516ae09341168bc707363cf453b422d82e208b408783a306263a5444988fd038e1e246e78c36842f478475041a7845a05c48f4899482e305c4616847f021d05c61c3810f0412093c1b083ab119e085c50c87890f1613bc92f8e931d1e05c43fe86c70d8a3a640ca8e85034e4d640c485e70bca035c0698c310172048c12591250dee18b42df850e849f262c116c1ab021d08a627783931d263a3c75386c5195e052c33388b1038d085e39a8aa084172864104c1a5021d05c608780fd1d1e0e8c25584db09b230c46138209219630bc333866d0cde071c5e384f108aa22c481c81711431069e3c5873501fa4d640d39099001a02d405c910f06c2062446787891d1e0e8c1048c2f2156071c02d80511431016e7478e9306c244ac7538fc521c6497c47a805b024619a42f28c390dea0adc1254209870e0d84325864923562e4c4008c26840f12cc25d41f389e2214a071c6ad0c02038c45580b081d302ec58640e381c617242e786cb01be038c2c0863b0379038e365864b03e64b04311859901d241b4103800701c5081e0f986cb088a189a071c0cb01c60aba0f9c6ad0c0222ac00380b10c9607cc2cc92c101d20abc83680cb01c70a540938d5701c6358c18f809083e71b2c3f586470819069e1598b0282c71894006413d827a0b441658092827b068c0db80f9112d042636982cd00424a2416b410786ea4072031c1db05ee085a010c1a900c601ac0d1802102c6041a031c107049a068c0d48395055e0dcc0a19235040e04242368cf300c504260108107035204f40d1814302120abc1268395246a081c109837313b20cc42368cf306b237fc12e413d8122069c083c02103520abc0d18107027a1b4c006815324be050a09ec14302a64b243a087fd027a0ad20d3c24d03e633848a281fb034e0c420f9c0210352068c0f981638262042636782b5143e050a083c1a906e10086114806f01fa00841b9901d034607cc11690f502a500861b9901d052203f40d18373203a07cc098802d1fee04240938599068e18041b9901d01620dbc01686ad0346041c0b187eb0c9a437407e88e10042050a084c09106e64074144802d22c6082c8b0907d0211041e3008373203a02c40d181a9055e07cc016824f020e087c12390f51fee08240b7424f83460dcc80e81a903e60abc30080b104be09ac87a8ff704c208261a382091179041e3008373203a02c41b781a31002041c09c87330e6e16f4749876d049e43d47a381c305a60ac412892c9052d093e40087331d260914964822da27e066a104c60106e6407405885bd041208a60d482ae841300b4093810704e5058e352863d0b3208a2035c1f3055e01ac0d1802d05261a44193828d0c020e1c44b80b080d71a4410482af064e180405886ad005a07940c881f3049e058c0e384db00d5058e27b81630459093e35682550e2e12ac413422d9f1216a47b44209834607ce0a1829124020abc06d8153055e0824058802d024e0abc3488601064e0e5c0f94209805a04f43fd8e8f217104f675f8126812704f4049410790023b1c26b40ed8da232c205ec1690d023e242f040b1856a0ee400680ed005a041c1bd80bd0da63ca405841e5813a0d7409340bd81da0244076800d07720ad401680fd020e174c0f282810a3e082c05e41e585f6174c1bd85c7206e182c13f8209049e319c8744107805a03f4048812701960a5410190291f8641b40f292f48017002c14940ed820e0ad41dc800d1e361b4c257802d045a166407480ec845b0ee400682b5020e3c6c11686d3052a43ea116c3b9001a0ad40838f1b06ea1b4c1da8347095e03f42e982830b8e3d84718802d045a366c06d8251048e0c5c122422d852e066c18b816e820f0ee415a822d005a0f1c13984d9020e0a441e08126878f068c028802d0c920cba1e0c73523490ee615a8007055d0ede02881b084ab00b412a43a99b6e18246dc4391a12a2faa1c1c51524a90db680d8df0866715c4191869a85ef0c8c16242f59c86181472242f389be001a177c36906da2b82173c00d1566170c52c42bd80a2071a159c0bb13150a1679893aa84fb15547f1422581762bd20cec37706f6234a0bfc4dd1f4905ae2c2861482b310dc00640f9870e0e440db40e98d9625ca067c16f10020982028c1a500a1031e5d1831317ad014e23380e880a3014c0ce817b034601440d080cf05660c9c1128053033a03c4063816309ee0a140ac816d0fa203e2067c16b00a708b411281a300a206840c891f100a605bc13e82bc80a708b4067837f14ca01440d091f1034609f4029819b052e239c130405386c206441d480530f164914134405386c20ea43c4878b00a61cd40bf427d94ca0144849422d834602720cec163033a) (q (ReplayFast.packedGroup 6 0x5cc6f687091be106160c2900b1be106160f584070bb20a740f58df10d2637dc0ea8df120160aa46e384791be234540c68deb035609040d6817d044e24f454c812f034a0d844e68385030a10fc6f74185820a040c8be818483ab37c48058df103aa10046f682f102f6369a154cdf11f9e0aa480582ab03ab34546f88deb0482089c0ea42ab813e0c143e781d485533f3c6f8900b02f2345421f8def1be237ac0d58241044e24f408281031aae16d46c242a184ca0a7623a8ea2852f1f6c38681cb040705d46d3419f8c5e3bcc0f38660824b107c6fa40b98c3e37e205bc18d016637c47e58dec80c3018405b8291015e0e040cf40b780c202dc15780b9024a067e44b8126824b016c030812500c202dc15784db01720c9467c4125908e024205cc38506a102de07e8ea506e2049a030c05b0d220e8c15a8125055e0c9c15a860101620e8c0f38127024a0abc348837b065e067c3c48e931d1e01440a192c921c6054c2f1806080b72b0c3c4805b1d1e022c587829704060e8c028822913ad016e5618b0d052e251c10184d906c221cc3c4878b1d1e1cd4045935903122c3c05c80b509e2016c0d289d680b73a3c04584ef198a3f14871805b0d7a19ac05b429984521e2214bc1ab04050a367398e710c0e39d2141c44901d909f60d682ae81ef1a94314862f01ed09e60c181810fa109de0218e9f04eb137427f427182e603bc71a426f87ce15e2135c3e7055109961f3829c84c30f9c1e1425f87ce0efa12ec3e7053109461f3850a83770f9c0dd40b387e202ca127c5730165092e1f780b280fb01f4059407b80f602ca123c49b0165084621b80b283ff0fdc05941eb892a02ca0ccc48d016506361fd80b282e70fd405941638aea02ca0acc56f016501864168060827f413c1cf413b87f60e2202ec05d04f904ae306818c81e7192447040ef87d202ca075c06f055d032633b8ea881770d4c51640ab81762b3200dc0b3052a03f406585dd05f2113c0ac8d7c800b013c2a480731dae127c1fe80ab00363be4002811f07a603240ad80ea8193006c77c85310572152402783d3019202ac01a91311dae0ff424f8005023e102c039815b03fe007c18082570a960d62064c04f22623b5c1fe80ab0a9215ac24f8005023e006c77c8023009e15241e9812b006a09bc13a82fd0e9a21aa002c01b1df202ac002804f22623b5c1fe856b00e611cc2a482af09e6032406c842f098616cc0118415003e0b042a4804f07a619143a681eb1d020c0413840d98c4a03944ce40c9800a0abc2798549009e3d5401a91310ad60f4c06485b71b2d032601184571fc1006e0558005006a013c8988ed707fa152424f80ef07a6006c2d880c9055e3d5427986788193152402783d3023e1fd413c86570bbd006e2a4804f1dae0ff405580ef0816127c064811f0fea09e41ea83fd093e047c0d083d303f6006c89040c9809e3b5c1fe800501de11cc15784f301b209e406440d981564afc00282af09e615240278f55006a44c476b80ab01de0f4c20581fb0ad601cc00f8459099a16cc01183d50586266409d833b06fe2904108864503d606fc096814b11be17cc079914d0e821d0c762877312fa0364132897082773bec095c6450a6103be01a8549009e11cc76b80ef093e04ec09f8f5509e604ac0be8163084a0ab20b1d131093e05f4279842508dd04ae01a8549009e11cc8988ed7081607ec077813f1eaa0694039812a827f00140b8413b806a15240279131093e102c76b800508e602ac0fd80ef053e0a6c1fe90c305aa05f409d81a1023e0f5400d413ba26201cc1578f55034a04ae1ea8429084a04ac0b940f3923a249c48c8ea5125103be1fe8625001a03967ae816305e902ae8268035009e44c49c4800509ba0abc077804f000a137415780731df2056c0724005806a013c8988ed707fa152424f80fd000a343c1e980ab027603cc7e48fd0827702ac039804f0a920f4c01a91310ad6127c76b83fd01fa0014687813b1df2056c7a5845708d6008c216817d230a09dc17e413ba2620a843fb80f302fa04fc18840f383323f4426e8021036102ae2a4804f07a600d4898849f1dae0ff40028d0f0a6200b47aa9388810b377c23d8e6c800b013c00280fd1e990016042800501fa00d402791310a92127c826817d26d202ac2374085809e152424f8ed707fa11cc09d800501e6021421481639eba181c3048e4a8277364c69681031c7103ce3fa912122c902162148162800b102c0278549093e3b5c1fe80f307ce084c23980051a5634b434c83d308c60a643d387db0a16180430386091a6234bc2d882790bb50016205804f0a92127c76b83fd01e60f9c1098473000a38e46c8805502ea36d47ed870b0f6a10141c440058816013c2a4849f1dae0ff407983e7042611cc0818d9302ea1a646c0802b07a6118c14c87b30f721e9c391870f0fb6021428580050c1204ec6568d9481e7389c0798d2681ab367406a8d111a9d08b6549813914e9083e6cb93ac841708dc7db830c84130aac20780b283e338a471386071c59079e003837083b70bcc26f8370838b019c20c817f07c9069e2c38c7482e304a4157413d827a0b32087c38f03a9035608181011a1502be094837080c700b40578021045e043c03140af80c60b1c0e28323059e00841c786cf237e083a031c1a3005a018c01081ec80c7) (ReplayFast.packedGroup 6 0x10c41b782950196227c652811d01a2036c3998739024e01cc38f85f921120434121807d01f20e4c035877d05620a2a07cd10d012103d630080b1016e0ad2078c44501e103ce0f7816f05ae042439240f1888e3fb2067c14301720a42061c0c301de092c71c40c39c6605cc71a40b98346068405c837100a20cba030d14900c102e60d180c30172038c090837c818706841b881e5055e02e407191a9052a0ad407c8161073a136c65287330e6a1d9c3c593a5036e080408880c2817346a400680b9034202741b8908f03ca03cc275884302a502e61ce80b9001a0684157816103460dc48d48a6501e203d406880eb00a21704067810b02fa04bc04e8153243e09ca085c0750216084404f87d1057e0772067c71b0e3a3a3c39a9233019d033627583871d1502e60dc80fd0346180405c80b106e206c4066822b05264e943c48e8f00a23e040e340cd855e02e430080b10d5a095430080b9016206c491e8269019a0af205cc1b103be096405c82bc84b30dc40f291ad03be064407c82a483bf0dc407181df04b204841154259a35a03e41b881e510021cd43c583ab055e038c12a4251800e1b7211dc5391ed508c668e802f042a349a113c35d06d208ea10dc2110019082e11982039c6e07860598d3283b73cac52b41d5855e008406582951acd073e72980b31a6d00ee01d83c480b7016c57a41cb89b22ff20e2c507041107061cd87c909823d920cdc183003d015602a8cd880b7016c58a4185830a3cc40aa418589ba0eda0aac1551cce07fc6a0415581de02cc6a4413d8676406209dcd9101de363a05fc0af09ba05a428181d7008a02bc28281db09ba05a425984b10912075c0bd84cb08ea02fc6dd8e37068a3922092c67f1dfd04868f482b4823f28e4887411d8db235ba02cc0e300b1018604e80610261016622085970db218ac66480f70c9a0962014c059003a00ac0148d50820f13c474983b122550416686818d1af5040e6a5824b1a8103166ba824b1af502e6118848f04cd02de3698106810f13cc3f68f9a8103094c12680c480e7066c09e816e80ab19b41c84045808a07fc0778d28808b34ac0598e32805f061468a80030d2200bc0c681ff016637c46f78ded0aba02e4571402f805e37ac0c28d1500b2378c2b580571b8e000c34886970d1637da017c0030bb201540228df10ab6000c08e8691030a34540e78cc307fe37b4017801d0e1614e431787b5004609ac23184cb033e198426f83791d46474c2438283090a082c2dc8fa080ab01146f8855b030a34541098deb043637e46f185390c5e3ffc30c802315921c42022d00b0007061402a8dc71bd60114120800305c60ba47738de28007061468a8deb008a37c4113818d048201546e3805700060074039843f012101ce02a8dc7008a37c46f587070ea23cec6f181851a2a063438587b504821c44773813b08c6089c38687db04a201cc6f782090c120db46f9842d0bf615048b2811f0382343c49e4003830a34546f580451be2089c0c680551b8e015c0018029005e355c6f6808107fa37bc043813b08c645946f9860904a21f543ec87db0e4e3c2c386815506560ca4897835d02064852043c057031a020423c82270f621ee4393870f0ef60554897832b0652040c98040819f720992039c1851a2a37ac0228df1044e063402a8dc700ae37dc7fc82ed04ca1ec43dc87270e1e055c001801c808b37ac0c28d1500aa371c02b80b71bee3fe4176812504ca0ffc20187b10f7237b46f787510e4e1c3c0178087154a055c0408de31b4e0484082810300e6355c6c28045169d04960c28d1500aa371c05b8df71bd60bb40ff80b31bde37b420484211aae361407f81251bc608dc186821b1e920784226892e824b48943e48f891e6102de6f581851a2a02dc109821b1bc604940598ded1efa0222092c1851a2a37ac05b821b1bc6084c2ad81cf198640241ff8ee70e2237b4181802f0a7218bc1aa8fdf08c605da05bc1851a2a04946d380b7030a345402a8dc700ae0ffc6f6802f003a1c2c3da82a0824b061492b8055830a345402a8ded016600bc0e2817680ff119c0bb405580aa37c40c28d150a76072c09281ff1bde3ec421080711aae36143a7847500fe3cc438584630f6a0a8a0e5c0551be20ffc10981851a2a07fc03e8def1e92111422382ae824b01541ff8df080ab06142b681cb1bda082409281d51e3e1f6c38681851a2a0fcc02a84211b0907560c287ca824b15b40c282090a9a04920e5c1851a2a06342b6874d1b4e0ff46f782031bc6401c0e581d50e1a14a43ed8df304a2180412e836c8407061468a818d07fa37bc2a2856d1bd6090411383051bee153c101923f04a214a4300836d1be609767e98df88407061468a8227031a0ff46f787d90fb61ed4386813b225e118c08283d30092355a0eac1851a2a06342a88297247d061602e8401030907162338202830b37b402e84071be205ec6d383451bd505de12e8ed904bd0476348818480bb073c66181d51bde107c6fa811d088a10846c281c51bda092c6f88dc90aba11d414e859f0b461a4410982331bc60a9c147805d0eaa1ed455f82a308ce369c59a869f02ee0b6a14ec1d51bde330c08e81cf038a37b412585391be1071602181c4823b07546f7811d053a37c40ea8def0172113a14ec24b0f8637b20e2c3cf05ca14440e241d581de)))) (q (q (ReplayFast.packedGroup 6 0x17e42fa802480df00a40d1806e80bb01740109289040901be00e80f10285018e010802d01264524117405d803a180405882e300ba018600e80b700510086010802880af11046774029813a03f40148191003a180478d80b901620eb43c5873500c100a604e8387013a007407186010152089c01480b105c6017427791fb198a054a014d1b30139007605d80b90106018c10980ab004203f40658295015e02a4163806f01d6358c04f8d090d6e050c6b580571aa204e409a82cf005e14c48848d650a5e09843cf870f005200746ae80d703f64de46a64057813e34241098395004205d40e6874d1aaa00bc1208d6500ae165434a84630cc2067c64340638106008407e80cb052a02a4163806f1ac6018c83d802e817703f4057806b026102be041806f0d9e02aa056cf09018502ae041802105f2177407e829522a5011e1ea80468107020c04e40a9805a049a041c3a3066a03f40f383a303ca17141c383ab0f123a3c0c7806f00a217047c080ce80bb064c05c8286808339f4652401b82d20144003801b00ba1a0c02084451fe6011c08c8083015202ac09f8e49049638da055cff30862046c2ee8e4d1c9235bc05680bb031a4b9c05540a9888a140c7f984f5275a00ce019837b1dda37fc3178ea8806706bc08d83e1083200cc2428e47075e35a41258d648107010400380a90236140c02e844500363fcc041839b008e06bc1f084191e1200cc242833f1d224192054c083000e01042228047035e140c00d8ff302d21a0c27a806906f6151c77684890d0237fa041c169000e010422280470232006c7f9805d0106046c2ee8b01015235bc72683af1c92058c17340a99222075c0814083808e06bc02e80690bc1011e0038041088a006c7f981690d06017455f917303ae14e410585a2808305a4023875d0152001c27a8169010619fc24484c70062011c7f4812511b20e940648abf0d06017402080af1ba62f42057c20900ca02ba054c169010619fc0188007008e004c00a8c71015102be9578280808305a40238fe9008a05a40038083024a23641d2804700ba006c04a8041034e177400c883b0436062a041c083008e02bc02180c2815f02bc0238083000e025402e816902321b4495140af800e017427a850909be02fc2f04083808e001c0d6801b09ea05a404185091fd202f2041c04702d202bc04140d99a1e0362057c16900ba08ec08c82850089020e7f48208808f0f8400380af040e01740b481090572020c085867f006202a4023817b0d460712085c007040e06b40b481190dbe04a41bc817b0151020e08481690216001c057845d003e081c22d84b311b2020c094817b0152120401841298572001c103805d02d207142408031008d042e0848a4500ba006c0b480a1034e05f41e68fb50411042605784b300ba131426184f5055a006c0b48109157e05f475e87c301850426057845d003e001c103845b0986017400d805102d2042411d8119182e426c462808324da0112084c05d1d3e030a057c3e1021202bc0c18181003d042602e8e9f1c8203bc71b40bd830a0822057c00709ea05a424483e100ba14140d784851d3e105400f816d02f6011202ec00702b60f840d7805d003e060c20a817e80bb001c26e816908aa05143f7817c803706ac003c00702520eda003c1a90042001c0b482af00ba19fc018800f00350176003837109ea02f4057817b055e008409380cb052a358c6a882cf26120172003c007021202dc0754109800e0eda075c2af001a084422781d4815f13d40b4810b01d623bc8b9867f01920f7c77f826d0062122408484c7015e2f92075c0eb02d20f8427a810b00a205f409781bf06ae10540c1817d0362008480e833f068611bc06580450842437a075c10b00a205a40be812f06ae03ac0d88371016e1782085c149026e13d40b4816107c2042c0d7817d037e0d04022841508dd042e003810a82c3075c0224149826e05a4477867f20ce05f40b0837102923fa4022416182d219fc13683e107be2afc477813709ea06a400386e321aa08342cc858f1d3e082209bc051026e05840d48447000e1b8a0b0c1b10db23fca09bc137055e05847f980b900421b4c07882052512064a09bc44704a1046629c81188207040c0c680b31cd1046609b81190b3d058605c8160810708ec30c808302d505863708007036104de29c8eca82433e541044111822234140c68c8e822307fc0b98c92821706a43704109800e3bb40de80ea81530ae40d78a4502d20ef480c92970356445c928830d06921a0401180bf0826121200cc01904fa260200cc109124213bc1b0810b12d20abc08889a106f2192c4cf88f512ea02a419289350cae1cac4cb895909b2210c9108189133a04bc368909920323bbc4a381c3003102a60848921021625a408889a10c96267c47a897509de0d841c283a3104a0abc1dd8e9b224e4c9433389990f123a4c7478229132e136464280a9026e028c74888ff12b104461b0810910ce2482085c27d1302042c088884d132d0446157810b0212248413e89810532351a085c27d021626844c0899f01c6044447e8649132d0446084892109de26044ce835d1086256418f8313126a25d46398079128d042e13e89810212336c49040f7999203da084c1a5055d03e6497892d127a498449f40f1888e111407880f50d5a0abc010802d0882) (ReplayFast.packedGroup 6 0x3982025c5bd026e28bc624818709b202a40938c0500e6024405e8c8d18be00ce1ef8032808300642188f95026e01d408f804b145e3014624818718be1364054800d1c7a016c02081d32271013e05481268097047c0318247070e2f3c625831b25d901260bd809f012a3e5400d80af009e038402580490185012e09b8063070e02647298dbd0096119c0938c4901da02b204cc099018d03860bd809f012a3e5409b80f5009e006c05780b7043603b403180ef02e60e1c07080ad17ae039e6248c5f0fe62e8a056c247015903860268137009242ec0658d77075e091c07440ad9896225c5cd409986422192027c04f009a0384006404f817a03c405580af013228c4603804f270a178c0838788813302dc04f809502f63e5409b8019009a006c04680af23d22ff491e9141170a2bd40e98831047203942b28f0501ca0a7c14d80ac809f28c46038cc121c5012e1258e58809314e400283cb0092157429c85a5003601340258e8d217e093477c404b8aba14e42d282d90036012405b804b03b21afc1f0801f082a039c1f08341017a120c266808302a9012e11b8ef903fa032c9b68e128093157429c85a5003a03b416c8005017a025404680990682007c20a81790996196c77f8f26800b013406080d901da0014309804b0092191429d8455017202f42ae87bc8093013c00280d901da012c06080b908aa02f405b8f67254e42940fa83411f523f4402480d59a1e0062027c00501b203b402581451f51012e05e813702ea051c4638f88800b001409b817b041100162a2849f0a8a11c422a80b9017a05f40b3815d009600d466a804f0306047426683db082e008c322800503d1012e238854501b2013406a864524360f7c206804a81ab1154238817d02d203641208ee7200e03b405c80ab016e4a9c07c8121079201240888fd101aa26fc53f806d02710486238845507aa047206cc0d902f605141ea8127024103661ea8455022e02f405b80b9009a06bc0938ff5023a04440248d971fa2109406c404d825e013405e853f026a02e422a80c107c21adc2ee90750bae3bf41bb8147226a0d3c1f14135992a14b40358092825f02ac05e80f1025e28c409780bd01e202bc09d8789270a301a097c12f0b7a0dbc26d9125204604d43fd413b9d1e438c09ac5e3020d04be05780ab141a16f41c38e1a81eb02dc00c404d809a05ec097813702f203b409a8619099603d209cc13917da0c845e24139862e0c4c612413587aa04d209bc455022d04d6061812f809a150424f404d81da02ac05b80bd025e150402683d500363ecc09a81111e5e02e422a81af000a13347738ed70b66401c2ef83df1fa20884687864501f303e448a41358c3203044994005847e0014120404d825e02c40608f2f009a165c65a86a48263073c07781ff1a6904be104861907aa0552094cda1031a344a093c55d003901360268f24824b303c5498c09063a006c5dd4007915a001a08fceef000d047613a8006823309dc00341179da2001a043c087000d041e0838006821f0e64003410b8452001a084c207000d03b6076800681fb05fc00340f583e6001a079c845000d03c60b2800680db01b4003407780ee001a075c8f7000d038e5d6800681c31ddc00340cf8db6001a060c8cb000d02fe4648006817b13c400340bb89e6001a05cc4dd000d02de0d5800681631b5c00340af835a001a055c1a5000d02a62228006813b1b3400340938a12001a048c507000d020e282800680e7140c003406f8a02001a035c4df000d018e602824717f900a6014800680c319b4066405d86963c2202cc43f000d00b620f88b68053141c081402584360062010caa7000d007629c859e802314e42d1400f8de6004c6c5400b842a381a003c1710052068c0058007003a0084016806b001e050c0788011005e06cc08780630e664874070401181fa436c32f906d1f86078c7bc9118801f00a407a801c8017003c023800a801f002c028801d00521b640038021005a004401780c101e2003c1cb85f911760cfc87a400f803a00a4003802d0042002c02886010162004401780c101e21b6477c800f0c5200742cb8007005a008400580510052004401780c109de03c407e84db004a01f4079823101b649b4384813a804b001c01081ed023e07ba007c00700163be400e8029005a00840288011005e030407884f50be2003c02c858d081a2a7c22d842d03ea01147d88d0e801f001c3e78090801700a40d1801d01c603f44708007004200b400780250bc6004401780c11046002a008c01d0052001c010802d0cbe0042012c01d00521b640038021005a117c01280f1018200ba012c01d0052001c010802d0db2117c31385bd003a180400780b101c603f44708007004200b4017836f0182002c26d914f0e821ff435a400f803a00a40038021005a01640074011852a0472007c00f067a070436c800f067a0e543888ffb1f9e0c22003c021005a0074014806f000e1b642cc80250c5245cc02c80110bea0f92003c05d01260f54003405d8126018407e88e100ba00a40498061072a00840168b1b00e6036c6c182c505de1d140fb405d81060172049c08300d7007430080b10d5a00a4010802d01fa01ac1b784db048a087c0fb828b0726443c27782b10e661bfc08f83391d2601cc12181172255020e0d18028804b1b642cc86290c56)) (q (ReplayFast.packedGroup 6 0x199c01c804d08620f5c05d8023000e3efc34e80f1017e00ec98683b28013007c3338039009a10c413c80af016e008c0e3817902f6001c773871106060bfc0178b010fa242bc09681090d3a0fac3ca8ab101ca0022017c02f016e013401c817b000e32a40658081134621d44438a7900760b3c86483a8803f0f5c0478179016e001c0278ee70e2200c41cd830b074e0d34160801f118a2c04065827f1bfe4322027c179061a0bac543404d807205ec029804d00b2013a029c401009f00e40bd8023009e3734026404f816e02bc01181c71efe05e40488c408073008c6e44003800e084c1048279011e025c0bd804d007236c46db8699043a088c0018dab0ad63ce42a183a9001900e6104817b009a00e47128e2900921eb42b887990f4a06ea01cc209004609e40278e350072119c0bb8691200a391a027c345043a088c7038ded0ad60192026ce331c72389c1a28db48097001c04d82088093389471482f11b6101164bd821117d5010e02c87c8807b2a4466989c4807702bc00389cb19a62a5a019c0af038e001c02a81590ce62f5a003c007006602c401d853f00ad00ee01980b1000e11042cb80f6806702ac057803b141a00f401d8007015e00cc862810f180d00f601d80af180900ee003810f006600f41c2803a807b02ac0198361070e01848d98a4e80770d841d587891d1e46cc6578c5e80670124013c0af002f02dc0e340078152012400380b1002e009c7bf86a4804f005c0248dc8802f001c02480b1008a038c05c88a6800f02bc0248007002e1f2476b800f1b9a08f200bc007009200f405b81c7002e0824187851b0a22158c013803303d60eba019c0c502e603bc6bb4027804e187200bcdc9107a02dc06a40078092010c00387c9002e00ec6e4855d0262169401981ff01de14f410a8d16807702dc3e481c704123dfc0f58c0506c203343398179061a2f5a00bc0b70092071c0f58ab0800f02dc00880491dae229c05d80ab000e37f4234817d023a295c00b88d3027a00ea021c04900861f240448ed704324efc7e783831fd20f3a021c0ab009200f405b87c900963724379883d0aba01c42d2853d070626e41868d0f0085012e3e480b704124d947bf8219277d00f602480b70b8e0f9437985111f620824053803d010d01261ea804b00924eb2025c0a907aa008c0224049809202a4002c0af0009012601183d50152033c02493ad041101261ea80a90046033c7988044808724f448a892f11ea24c2020c6050d8d00fe02182e50c9a0f3a01dc2b90f9213049284037a75a02ec20c8d96806b03f479840338066385c0598d20806703bc0ff8d1e804f0004314401d8176024a000c033000200cc35b853f003a01bc0418091035e04441048ed71e5e1f4c7d984691b2e004c77e8fd1084a0f94058802711a60d7c0ce82ba8067024402640018f921adc00e806f010602442de81af00ce411c1f287ed05c20454058933d11a600040199013007e044c8e591da806713343f78117082a0502013c1150bbe16cc997401d80de02442ae85370c32007404e85d7025616cc0268a66804702dc011800b0023010c03384010141002e0088e25002202dc033802307aa028401e802700363b9c9b2817b02f202ac23a8033001637946e58d59036a017c09182e902ae1ca439786eb0eae028c6c3926d085a0a24700855503f1002e05b80af015605ec0bc8023026e0f5400d8ee7002211d40058049048e2ac4111821527723862005c13726ca3b9c019800b059e00d453d8a930c962af426d803a806b019c0508027006a1a4416781b300ea11940208931045a2704196864b02661dd43bc8a9b1e4632ec937803680833b9c01d809d1bb900ee6318ab2806b0b3c5448a7315061194325885c8067368c6d4803b1b59004605b806700460f54050803d00363b9c9b2817b049600cc0088035012237141ea80b702f6008c9b2801b1dce019c050803d0066004401a81370046006c04880b7008101260928049064a0c645ef404995120c6c55d404188ce3b9c9b2885b155100d612580ef026e01346f780351b81004601983d501de02dc0338023014200f400d8ee726ca05ec09b81790aba00440268def006a36946d7803b85d20854543403581de119c16780351abe0cdc70f4035842a2aa2019c3d501de02dc0338023014200f400d8ee726ca05ec0bc80330aba00440268def1c2235c46de8dd91cb606cc299805f0032119c131803b03a202d41ad401181520042019c3d5049603bc0bd847501d639846df80531cad008e01a808d012a0124025801f04a6024401980230d4a01740564035813e006c77c8049012200cc01186a5047200d4056402382f202f401980c90d2201240398091013e02540bd8f950036023410980ab015e14e411a82330b12057c0118413226a3e7c266801f04ae108420f80ad005a3ae42dd83a1023609ec12d90cf058e0bac0178e3106521dd4791814f006e36ca019c049013e013c04f80b7009201040398091012a3e540bc80bd006501060208049013e02547ca8098815b01cc0468095009610640cd8484813305ec09b801b015e02645eb80e71809012e039817902f602f420c852680830254024809102f6027c7ca801b02f202ac05780b70082012c04cc0a902f604dc00d8127001a02641238bce81330564048817b026e02bc1238bfd0636) (q (ReplayFast.packedGroup 6 0x2bc004801707aa000a004c0010cda001e00280af141a2b0c00080af0f123a3c04580170f1a1bec01783d50002001400d815914020c6c34d40038002002400180068013000400280ab048e289a003c1eb004d001600480068007000c002400986c24e143c4800100c2005401340038d220006055800100122f5c003800307464e143c48e93229e002a004c001145e001c000800910d2317a005c015002d00260048001005e001c01083a3105a01e402d40098002001c1d1800317460d749c187890f163a4c747873510023124753800d1f89000e517800180121a8c00480830022001c1d1802f000606bc000800b041204440148545001e00b47d88fd1084a041409480130c05002e014802302f200fc00b8f7f0016092c042400f898637f400f848302f9000e008800700060f540a583a3002e00cc1b0876f070e1e2c41c801880070044001840f0e9a05f2005cddb08f61a7473240098022003c0058009003a000c207401d800e0e8c008800f00160074019802500560f5400b402b8d3e31fa012c4cf07460e1c1b083d50756005c3c5873500564854012935880570e1c1b083ab0f1600667d58a30801300247f48616801f0044003802f02f2003c015801907fe121c352401982960e8c00b801d00660064720402b8022001c1d18179001e05d40a5801d006600bc1ea8017003235246e18e67005601fa00cc4cf070e0d841d587891d263a3c00c8c8d09d60102016c0bb041d007e05d801e8053084407a4025820203d2009c0ff01e90046048800700b2002c0bc81750022004c9d6802900e21d3a009c09100b2002c0d78073002600b40128028805b024402c80370027131c08e803500261d3a008c09100b2002c0bc817500e6011c01693ad1dae1944324801110920d845bd8ba5042e27ca016c059001606bc7958c970166340a010c0f524be2d8200ace931d4e052c1ea801480333a9c5184007815e001a00ac0150275003605b814b0cce11ec76a81c6800f02dc00c8007001a0084353802d0156283401c8c0524be2d0401d8bfd00862ee40228031170a0de416e803c806302dc24788010e7600c2022c0b700862ee401d8bfd0032001c00680ab141a497c5a0872b03f62e1466b84b8808702dc01d80ab141a00e4931803107aa018a01ec3790d4e20b415c838d25a24134025403b816e006401680ab141a001c01c8c0501b200c46c180d10076032c0018d0e807702dc0108019005a001c0068039180a02ac50680d90062498c5dc8657170a497c5a0866d02161fc46398333152100e6010802d006702ec078402d816e00e401880ab141a13b400c8033152210c402c807d19e200b45a0403980b200cc548802100362ee401c864b0c922e145fe82b1062a482201cc051141a13bc00d8bb9000e00341278c05063a421a019c03300a2283427780b7000e01640198051141a006c5dc838b017610c400c802100d61a9c00688b90072192c3248b8517fa072c1b382b110021ccc39c8e930efa1c7c3b28197032a035c069814b029a0f7c03b8af5019608940e48249021a01ec37786f70efe1e8422884530912143c20c841f0bce3284242403980b200cc0288a0d00362ee41c58c050cde3f144088747032a052c00a4033816e00c40558a0d09da02dc0188021006630143258b8500762ee498c80388077008404e806b00763e3c32380770b9a162406f403b816e0064010864b170a02741c9843100d6089437e80db16820c1c3a08735100200e63248bfc806702dc1c98019004201ac003800d2156497c931881116822ee43a38091060d008605b8019180e0dbc26d8007001a02ac506914124be2d04010806d0062498c5dc839b00661fec3584033872613bc7498e8f0ed244ac75386c521c602942d786f102a1008605b8033003202ac5068007001a497c5a08c0722822bd41b784db17fa48f45c2802101220b7c5dc9263006200e4011813b100e05f201cc14b23623a9a010c0b70032301c0558bfd247a2e14003800d22822bd4506839309de00e405b8019000e003492f8b4107aa008401884b724c601a45dc403986de136c005817901b900ce05b8c070156283460290c500620f540368062805b1f2401640158122002e01d8e49007600f405b8039002a002c0218f7f061a1a94019824b1cd500f605b8039002a375c01d8067000e002c0bd8109022e00c47bf87ed0d4a06640f5847b051a31b201dc039002a002c6e44039802a00e40bd8109023100e600a843100a5005600a800f82aa003c01c8e6f03fe352a01cc18d02e63522007c00f01823cc200ac015006a040c01bc1af006d00d664b818d1a0d005601c801308321d3c21080b703c200d47f48d9f003202dc00a80ff26d235e201ac1af192e00d46a040399b16080a018c0af038d00962ae81da803f3c9c2a284cd1b2e0f42008c0b901f5002605d80f28007002404f80028013013401c80b7015e001c01181c704e200fc0f58f7f0f9205e4175830d0089000e055804d016e001c0048003012e0092004c0b70021000e02684310072007c0018008803f02dc89d400980460134218803902f600247128e291b62012429587ad1c8e3ba471887d707d607c4137854d1c5900261eb8279003e0022017c0070019007e0578065009e199c01e400987ae008c00f80090c5e1a3a004c17b02f200243ce9019003e) (ReplayFast.packedGroup 0 0x15600140578001000e000c02c866f0cda005c00d8a008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35240 : (runProg 6 (evenMask 217) (s35240,get4 s35240 0) p35240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h63 h64 h76 h80 h88 h92 h99 h102 h103 h108 h122 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,(R (R Z5249 u38 38) u102 102),Z970,Z970⟩,⟨(R u99 Z1848 99),(R (R Z5720 u38 38) u102 102),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2840,Z7527,Z2840,Z2840⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4386 u38 38) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1144 u88 88),Z5350,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u99 Z2229 99),Z5956,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3041⟩,⟨⟨Z357,Z4681,Z357,Z357⟩,⟨Z1403,Z5462,Z1403,Z1403⟩,⟨(R u80 Z2471 80),Z6564,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4850 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z5596,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2659,(R (R Z7041 u24 24) u88 88),Z2659,Z2659⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,Z5273,Z1003,Z1003⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5747,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2887,(R Z7611 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z190,Z4470,Z190,Z190⟩,⟨Z1193,Z5376,Z1193,Z1193⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6086,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3083⟩,⟨⟨Z406,(R (R Z4775 u38 38) u102 102),Z406,Z406⟩,⟨Z1426,Z5494,Z1426,Z1426⟩,⟨(R u113 Z2517 113),Z6810,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3412⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4874 u38 38) u102 102),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1604 u127 127),(R (R Z5621 u38 38) u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2676,Z7146,Z2676,Z2676⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4218 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5300,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 Z2062 103),Z5786,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u122 Z2978 122),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z276,Z4526,Z276,Z276⟩,⟨(R u93 Z1293 93),Z5405,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2321 109),Z6352,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3208⟩,⟨⟨Z495,Z4801,Z495,Z495⟩,⟨(R u93 Z1487 93),(R (R Z5533 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2554 113),(R Z6847 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5197,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1735 u38 38),Z5659,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2747,Z7266,Z2747,Z2747⟩,Z3741⟩⟩,⟨⟨⟨(R Z113 u35 35),(R (R Z4278 u38 38) u102 102),(R Z113 u35 35),(R Z113 u35 35)⟩,⟨Z1105,Z5325,Z1105,Z1105⟩,⟨(R Z2133 u97 97),Z5839,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u122 Z2996 122),(R (R Z7722 u64 64) u92 92),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4599 u38 38) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1354 u92 92),Z5440,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2361 109),(R (R Z6462 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3313 u127 127)⟩,⟨⟨(R u76 Z544 76),Z4824,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5556 u38 38) u102 102),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2612 113),(R Z6970 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3527⟩,⟨⟨Z928,(R (R Z5226 u38 38) u102 102),Z928,Z928⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5691,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R Z2786 u102 102),(R Z7376 u64 64),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z983,Z5256,Z983,Z983⟩,⟨Z1856,Z5732,Z1856,Z1856⟩,⟨Z2852,(R (R Z7570 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z167 u12 12),Z4406,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1148,Z5356,Z1148,Z1148⟩,⟨(R Z2238 u108 108),(R (R Z5984 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3048 u127 127)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4687,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1408 u92 92),Z5470,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2482 u108 108),(R (R Z6719 u24 24) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3352⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4857,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),Z5602,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2663,(R (R Z7095 u24 24) u88 88),Z2663,Z2663⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4021,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1010 u24 24),(R (R Z5279 u38 38) u102 102),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z5755 u38 38) u102 102),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2891 u88 88),(R (R (R Z7637 u24 24) u88 88) u92 92),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u65 Z226 65),Z4491,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),(R (R Z5383 u38 38) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z6124 u24 24) u88 88),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z446 65),Z4782,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1437 u12 12),Z5500,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2523 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3424⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4886,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5636,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2680,Z7205,Z2680,Z2680⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4230,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1051 29),Z5305,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2073,(R (R Z5799 u38 38) u102 102),Z2073,Z2073⟩,⟨(R u122 Z2984 122),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z296 u102 102),Z4538,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1309,Z5415,Z1309,Z1309⟩,⟨(R u109 Z2325 109),(R Z6398 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z510 u78 78),Z4806,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1491 93),Z5539,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2558 113),(R Z6862 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3467⟩,⟨⟨Z901,Z5203,Z901,Z901⟩,⟨Z1753,Z5668,Z1753,Z1753⟩,⟨Z2762,(R Z7309 u92 92),Z2762,Z2762⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4314,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),(R (R Z5331 u38 38) u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u122 Z2170 122),Z5844,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3000 63),(R Z7758 u64 64),(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4606 u38 38) u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1368,(R (R Z5445 u38 38) u102 102),Z1368,Z1368⟩,⟨(R u45 Z2386 45),(R (R Z6474 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3317⟩,⟨⟨(R u76 Z548 76),(R (R Z4829 u38 38) u102 102),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1507 29),Z5569,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2616 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3540⟩,⟨⟨Z933,Z5231,Z933,Z933⟩,⟨(R u44 Z1829 44),Z5700,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u63 Z2796 63),(R Z7500 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,Z5262,Z988,Z988⟩,⟨(R (R Z1894 u38 38) u39 39),Z5736,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2869,(R Z7580 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4433 u38 38) u102 102),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1169 u24 24),(R (R Z5364 u38 38) u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2247 44),Z6000,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3052⟩,⟨⟨(R u80 Z381 80),Z4722,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1412,(R (R Z5476 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u113 Z2506 113),(R Z6737 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3372⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4864,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5606,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2667,(R (R Z7110 u24 24) u88 88),Z2667,Z2667⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,(R (R Z5283 u38 38) u102 102),Z1019,Z1019⟩,⟨Z2030,(R (R Z5759 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u122 (R u113 Z2927 113) 122),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z244,Z4502,Z244,Z244⟩,⟨(R u29 Z1255 29),(R (R Z5387 u38 38) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2313 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u14 Z465 14),Z4788,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1470 29),Z5516,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2529 49),(R (R Z6825 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3430⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4896,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u80 Z1642 80),Z5645,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2708 113),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3725⟩⟩,⟨⟨⟨Z87,Z4243,Z87,Z87⟩,⟨(R u93 Z1077 93),Z5314,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2083,(R (R Z5804 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u122 Z2988 122),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z300,Z4562,Z300,Z300⟩,⟨(R Z1330 u58 58),Z5426,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u45 Z2330 45),Z6412,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3304⟩,⟨⟨Z530,Z4813,Z530,Z530⟩,⟨(R u93 Z1495 93),Z5545,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2579 49),(R (R Z6905 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3498⟩,⟨⟨Z908,Z5208,Z908,Z908⟩,⟨(R Z1762 u97 97),(R (R Z5674 u38 38) u102 102),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2773,(R (R (R Z7332 u24 24) u88 88) u92 92),Z2773,Z2773⟩,Z3774⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4329,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1128,Z5338,Z1128,Z1128⟩,⟨(R u122 Z2182 122),Z5853,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3011 63),(R Z7817 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u103 Z341 103),Z4649,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1376,Z5452,Z1376,Z1376⟩,⟨(R u109 Z2409 109),(R (R Z6486 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3323⟩,⟨⟨Z557,Z4836,Z557,Z557⟩,⟨(R u93 Z1527 93),Z5577,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2646,(R Z6984 u92 92),Z2646,Z2646⟩,Z3574⟩,⟨⟨Z942,Z5237,Z942,Z942⟩,⟨(R u44 Z1833 44),Z5710,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u103 Z2816 103),(R (R Z7506 u24 24) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,(R (R Z5268 u38 38) u102 102),Z993,Z993⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5741,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2877,Z7591,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z184 76),Z4447,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1186,Z5370,Z1186,Z1186⟩,⟨(R u44 Z2254 44),Z6036,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u44 Z3072 44)⟩,⟨⟨Z392,Z4771,Z392,Z392⟩,⟨Z1418,Z5488,Z1418,Z1418⟩,⟨(R u113 Z2511 113),Z6801,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3390⟩,⟨⟨(R u80 Z755 80),(R (R Z4870 u38 38) u102 102),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1582 93),Z5615,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2672,(R (R Z7116 u24 24) u88 88),Z2672,Z2672⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4202,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5295,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2050,Z5775,Z2050,Z2050⟩,⟨(R u113 Z2939 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4517 u38 38) u102 102),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1281 93),Z5399,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2317 109),(R (R Z6246 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u122 Z3196 122)⟩,⟨⟨(R u14 Z478 14),Z4793,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5527,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z6834 u92 92),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5193,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5654 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2726 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4258,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,(R (R Z5318 u38 38) u102 102),Z1091,Z1091⟩,⟨(R u109 Z2116 109),(R (R Z5809 u38 38) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u122 Z2992 122),(R Z7706 u92 92),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z306,(R (R Z4594 u38 38) u102 102),Z306,Z306⟩,⟨(R u122 Z1343 122),(R (R Z5434 u38 38) u102 102),(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3308⟩,⟨⟨(R u76 Z539 76),(R (R Z4817 u38 38) u102 102),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1499 93),(R (R Z5552 u38 38) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2602 113),Z6949,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3509⟩,⟨⟨Z923,Z5215,Z923,Z923⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z5678 u38 38) u102 102),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2782,(R Z7345 u92 92),Z2782,Z2782⟩,Z3797⟩⟩,⟨⟨⟨Z148,Z4361,Z148,Z148⟩,⟨Z1140,(R (R Z5343 u38 38) u102 102),Z1140,Z1140⟩,⟨(R u44 Z2196 44),Z5863,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3029⟩,⟨⟨(R u103 Z346 103),Z4663,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1383,Z5458,Z1383,Z1383⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6496 u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3328⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4844,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1533 93),Z5587,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2651,(R Z7000 u64 64),Z2651,Z2651⟩,Z3586⟩,⟨⟨Z962,Z5243,Z962,Z962⟩,⟨Z1837,Z5714,Z1837,Z1837⟩,⟨(R u103 Z2823 103),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,Z5251,Z971,Z971⟩,⟨(R u99 Z1850 99),(R (R Z5721 u38 38) u102 102),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2841,(R Z7556 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z164,Z4397,Z164,Z164⟩,⟨(R Z1145 u88 88),Z5352,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u99 Z2230 99),Z5964,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3045⟩,⟨⟨Z360,Z4682,Z360,Z360⟩,⟨Z1404,(R (R Z5464 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u80 Z2476 80),(R Z6566 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3341⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4852,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z5598,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2660,(R (R Z7056 u24 24) u88 88),Z2660,Z2660⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4011,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1004,Z5274,Z1004,Z1004⟩,⟨(R u103 Z2013 103),Z5748,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2888 u88 88),(R Z7622 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u1 Z195 1),Z4474,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z5378,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6098 u64 64),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,(R u122 Z3089 122)⟩,⟨⟨(R u1 Z408 1),Z4777,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1428,Z5496,Z1428,Z1428⟩,⟨(R u113 Z2519 113),Z6813,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4883,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1606,(R (R Z5622 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2677,Z7178,Z2677,Z2677⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4219 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,Z5301,Z1042,Z1042⟩,⟨(R u103 Z2063 103),(R (R Z5796 u38 38) u102 102),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u122 Z2979 122),(R (R Z7673 u24 24) u88 88),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z285,Z4529,Z285,Z285⟩,⟨(R u93 Z1299 93),Z5408,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2322 109),(R (R Z6354 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z499 76),Z4802,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1488 93),Z5535,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2555 113),Z6857,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3463⟩,⟨⟨Z883,Z5198,Z883,Z883⟩,⟨Z1736,Z5660,Z1736,Z1736⟩,⟨Z2749,(R Z7271 u64 64),Z2749,Z2749⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4294,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5327,Z1114,Z1114⟩,⟨Z2136,Z5840,Z2136,Z2136⟩,⟨(R u122 Z2997 122),Z7742,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z329,(R (R Z4601 u38 38) u102 102),Z329,Z329⟩,⟨Z1360,Z5441,Z1360,Z1360⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6464 u24 24) u88 88),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R Z3314 u127 127)⟩,⟨⟨(R u76 Z545 76),Z4826,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1504 29),(R (R Z5557 u38 38) u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3528⟩,⟨⟨Z930,Z5228,Z930,Z930⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5694,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2787,(R (R Z7489 u24 24) u88 88),Z2787,Z2787⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z984,Z5258,Z984,Z984⟩,⟨Z1857,Z5733,Z1857,Z1857⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7572 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z172 76),Z4410,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1161,Z5358,Z1161,Z1161⟩,⟨(R u44 Z2243 44),(R Z5988 u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3049⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4698,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1409 u92 92),Z5471,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2490 49),(R Z6720 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3355⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4859 u38 38) u102 102),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1565 29),Z5603,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2664,Z7099,Z2664,Z2664⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4030,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1011 u24 24),(R (R Z5280 u38 38) u102 102),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z5756 u38 38) u102 102),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R Z2892 u88 88),(R (R (R Z7638 u24 24) u88 88) u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u65 Z227 65),Z4494,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),(R (R Z5384 u38 38) u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2297 45),(R Z6166 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z447 65),Z4785,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1438 u12 12),Z5501,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2525 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3425⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4887,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5638,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2682 49),(R (R Z7215 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4233,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,Z5307,Z1065,Z1065⟩,⟨Z2075,(R (R Z5800 u38 38) u102 102),Z2075,Z2075⟩,⟨(R u122 Z2985 122),(R (R Z7678 u24 24) u88 88),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4542,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1310,Z5418,Z1310,Z1310⟩,⟨(R u109 Z2326 109),(R (R Z6402 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3301⟩,⟨⟨Z512,Z4809,Z512,Z512⟩,⟨(R u93 Z1492 93),Z5540,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2575,(R Z6873 u64 64),Z2575,Z2575⟩,Z3489⟩,⟨⟨Z904,Z5204,Z904,Z904⟩,⟨(R (R Z1759 u97 97) u102 102),Z5669,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2764,Z7310,Z2764,Z2764⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4322,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),Z5333,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2171,Z5845,Z2171,Z2171⟩,⟨(R u63 Z3004 63),(R Z7768 u64 64),(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨Z334,(R (R Z4610 u38 38) u102 102),Z334,Z334⟩,⟨Z1369,Z5447,Z1369,Z1369⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6476 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3319⟩,⟨⟨Z550,Z4831,Z550,Z550⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5570,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z6977 u24 24) u88 88),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3560⟩,⟨⟨Z934,Z5232,Z934,Z934⟩,⟨Z1830,Z5702,Z1830,Z1830⟩,⟨(R u63 Z2802 63),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5263,Z989,Z989⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5738,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2871,(R Z7583 u92 92),Z2871,Z2871⟩⟩,⟨⟨Z179,(R (R Z4434 u38 38) u102 102),Z179,Z179⟩,⟨(R Z1170 u24 24),Z5366,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2248 44),Z6006,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u44 Z3060 44)⟩,⟨⟨(R u80 Z384 80),Z4723,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1414,(R (R Z5477 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u113 Z2507 113),Z6740,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3382⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4865,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5608 u38 38) u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2669,(R (R Z7112 u24 24) u88 88),Z2669,Z2669⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4043,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5292,Z1025,Z1025⟩,⟨Z2047,Z5769,Z2047,Z2047⟩,⟨(R u122 (R u113 Z2928 113) 122),(R (R Z7644 u24 24) u88 88),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨Z247,Z4506,Z247,Z247⟩,⟨(R u29 Z1260 29),(R (R Z5388 u38 38) u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2314 109),Z6196,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u14 Z466 14),Z4789,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1473 29),Z5521,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4898,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1648 80),Z5648,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2713 113),(R (R Z7228 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3726⟩⟩,⟨⟨⟨Z88,Z4246,Z88,Z88⟩,⟨(R u93 Z1082 93),Z5315,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2089 45),(R (R Z5805 u38 38) u102 102),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u122 Z2989 122),(R Z7689 u92 92),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z302,Z4578,Z302,Z302⟩,⟨(R Z1332 u58 58),Z5429,(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R u45 Z2332 45),Z6418,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3305⟩,⟨⟨Z531,Z4814,Z531,Z531⟩,⟨(R u93 Z1496 93),Z5546,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2586 49),(R Z6916 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3500⟩,⟨⟨Z920,Z5211,Z920,Z920⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z5675 u38 38) u102 102),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2775,(R (R Z7335 u24 24) u88 88),Z2775,Z2775⟩,Z3783⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4333 u38 38) u102 102),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1131,Z5340,Z1131,Z1131⟩,⟨(R Z2184 u108 108),Z5854,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3018 63),(R Z7842 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u103 Z342 103),Z4650,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1380,Z5454,Z1380,Z1380⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6488 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3324⟩,⟨⟨Z564,Z4838,Z564,Z564⟩,⟨(R u93 Z1528 93),Z5578,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2647,(R (R Z6991 u64 64) u92 92),Z2647,Z2647⟩,Z3575⟩,⟨⟨Z957,(R (R Z5238 u38 38) u102 102),Z957,Z957⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨Z2817,(R (R Z7507 u24 24) u88 88),Z2817,Z2817⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3994,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,Z5270,Z997,Z997⟩,⟨(R u103 Z2006 103),Z5743,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2878,(R Z7596 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z185 76),Z4450,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1187,Z5371,Z1187,Z1187⟩,⟨(R u44 Z2256 44),Z6046,(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u80 Z394 80),Z4772,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1420,Z5489,Z1420,Z1420⟩,⟨(R u113 Z2512 113),(R Z6805 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3392⟩,⟨⟨(R u80 Z757 80),(R (R Z4871 u38 38) u102 102),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1590 93),(R (R Z5618 u38 38) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2673,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2673,Z2673⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4206,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),Z5296,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5777,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u122 Z2973 122),(R (R Z7662 u24 24) u88 88),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4518 u38 38) u102 102),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1286 93),Z5400,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2318 109),(R (R Z6248 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u122 Z3197 122)⟩,⟨⟨(R Z483 u12 12),Z4795,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1484 93),Z5529,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2551 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5194,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5656,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2731,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2731,Z2731⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4266,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z5320,Z1095,Z1095⟩,⟨(R u109 Z2121 109),(R (R Z5811 u38 38) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u122 Z2993 122),(R Z7707 u92 92),(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨Z308,(R (R Z4595 u38 38) u102 102),Z308,Z308⟩,⟨Z1350,Z5436,Z1350,Z1350⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3310⟩,⟨⟨(R u76 Z541 76),Z4819,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1500,(R (R Z5553 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2603 113),(R Z6958 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3512⟩,⟨⟨Z924,Z5217,Z924,Z924⟩,⟨(R u99 Z1799 99),Z5688,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2783 u102 102),Z7354,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3799⟩⟩,⟨⟨⟨Z154,Z4362,Z154,Z154⟩,⟨Z1141,Z5345,Z1141,Z1141⟩,⟨(R u44 Z2199 44),Z5864,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3033⟩,⟨⟨Z347,Z4665,Z347,Z347⟩,⟨Z1386,Z5459,Z1386,Z1386⟩,⟨Z2435,(R Z6528 u92 92),Z2435,Z2435⟩,Z3333⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4846,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5589 u38 38) u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2652,Z7010,Z2652,Z2652⟩,Z3587⟩,⟨⟨Z967,Z5245,Z967,Z967⟩,⟨(R u44 Z1838 44),Z5715,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u103 Z2829 103),(R Z7517 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z979,Z5253,Z979,Z979⟩,⟨(R u99 Z1851 99),(R (R Z5722 u38 38) u102 102),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2843,(R (R (R Z7567 u24 24) u88 88) u92 92),Z2843,Z2843⟩⟩,⟨⟨(R Z165 u12 12),Z4401,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1146,Z5353,Z1146,Z1146⟩,⟨(R u99 Z2232 99),Z5976,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R Z3046 u127 127)⟩,⟨⟨Z366,Z4683,Z366,Z366⟩,⟨Z1406,Z5466,Z1406,Z1406⟩,⟨(R u80 Z2477 80),Z6606,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3347⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4854,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5599 u38 38) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2661,(R (R Z7083 u24 24) u88 88),Z2661,Z2661⟩,Z3596⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4013 u38 38) u102 102),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1005,Z5275,Z1005,Z1005⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5750,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R Z2889 u88 88),(R (R (R Z7633 u24 24) u88 88) u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4478 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1196 u88 88),Z5379,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6118,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u65 Z440 65),Z4780,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1431,Z5497,Z1431,Z1431⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6817 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3417⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4884,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5623 u38 38) u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2678,Z7180,Z2678,Z2678⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z5303,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2064 103),(R (R Z5797 u38 38) u102 102),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u122 Z2982 122),(R (R Z7674 u24 24) u88 88),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨(R Z294 u78 78),Z4530,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1304,Z5409,Z1304,Z1304⟩,⟨(R u109 Z2323 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z500 76),Z4803,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1489 93),Z5536,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6858,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3464⟩,⟨⟨Z894,(R (R Z5199 u38 38) u102 102),Z894,Z894⟩,⟨(R Z1737 u38 38),Z5661,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2758 u38 38),(R Z7282 u64 64),(R Z2758 u38 38),(R Z2758 u38 38)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4298,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z5329,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z2149 44),Z5841,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u122 Z2998 122),Z7746,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4602 u38 38) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1362,Z5443,Z1362,Z1362⟩,⟨(R u45 Z2383 45),(R (R Z6470 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z546 76),Z4827,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1505 29),Z5566,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2614 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3531⟩,⟨⟨Z931,Z5229,Z931,Z931⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5698,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u63 Z2789 63),Z7491,(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z985,(R (R Z5259 u38 38) u102 102),Z985,Z985⟩,⟨Z1863,Z5734,Z1863,Z1863⟩,⟨Z2867,(R (R Z7576 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z175 76),Z4422,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1164,Z5359,Z1164,Z1164⟩,⟨(R u44 Z2244 44),Z5992,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R Z3050 u127 127)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4702,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1410 u92 92),(R (R Z5474 u38 38) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2491 49),Z6723,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3357⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4861,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5604,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2665,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2665,Z2665⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4038,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1014 u24 24),(R (R Z5281 u38 38) u102 102),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z5757 u38 38) u102 102),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u49 Z2908 49),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4498,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R (R Z5385 u38 38) u102 102),Z1200,Z1200⟩,⟨(R u45 Z2298 45),Z6184,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3158⟩,⟨⟨Z455,Z4786,Z455,Z455⟩,⟨(R Z1439 u12 12),Z5506,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u49 Z2526 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4891,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5643,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2693 49),Z7217,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4238,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z5308,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2076,(R (R Z5802 u38 38) u102 102),Z2076,Z2076⟩,⟨(R u122 Z2986 122),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4546,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1315,(R (R Z5422 u38 38) u102 102),Z1315,Z1315⟩,⟨(R u109 Z2328 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3302⟩,⟨⟨Z524,Z4810,Z524,Z524⟩,⟨(R u93 Z1493 93),(R (R Z5542 u38 38) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2576 49),(R (R Z6889 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩,⟨⟨Z906,Z5205,Z906,Z906⟩,⟨(R (R Z1760 u97 97) u102 102),Z5670,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2769,Z7318,Z2769,Z2769⟩,Z3764⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4325,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1121 u24 24),Z5335,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u122 Z2179 122),Z5847,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3005 63),Z7806,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4613 u38 38) u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1370,Z5449,Z1370,Z1370⟩,⟨(R u45 Z2395 45),(R (R Z6478 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3320⟩,⟨⟨Z554,Z4833,Z554,Z554⟩,⟨(R u29 Z1509 29),Z5572,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2628,(R (R Z6980 u24 24) u88 88),Z2628,Z2628⟩,Z3566⟩,⟨⟨Z936,Z5235,Z936,Z936⟩,⟨Z1831,Z5705,Z1831,Z1831⟩,⟨(R u63 Z2805 63),(R (R Z7502 u24 24) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3982,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z991,Z5265,Z991,Z991⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5739,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2872,(R (R Z7587 u64 64) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4435 u38 38) u102 102),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1171 u24 24),Z5368,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z2250 44),Z6012,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3061⟩,⟨⟨Z386,Z4768,Z386,Z386⟩,⟨Z1415,(R (R Z5478 u38 38) u102 102),Z1415,Z1415⟩,⟨(R u113 Z2508 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3384⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4866,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),Z5612,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2670,(R (R Z7113 u24 24) u88 88),Z2670,Z2670⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4190,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z5293,Z1031,Z1031⟩,⟨Z2048,Z5770,Z2048,Z2048⟩,⟨(R u113 Z2933 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z249 14),Z4513,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1261 29),Z5397,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2315 109),Z6216,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u14 Z476 14),(R (R Z4790 u38 38) u102 102),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1474 29),(R (R Z5523 u38 38) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2548 u58 58),(R Z6829 u92 92),(R Z2548 u58 58),(R Z2548 u58 58)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4899,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5650,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2714 113),(R (R Z7230 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4247,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),Z5316,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2110 109),(R (R Z5807 u38 38) u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u122 Z2990 122),(R Z7691 u92 92),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z303,Z4581,Z303,Z303⟩,⟨Z1341,Z5432,Z1341,Z1341⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6420,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3306⟩,⟨⟨(R Z533 u12 12),Z4815,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1497 93),Z5548,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2588 49),(R (R Z6920 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3503⟩,⟨⟨Z921,Z5212,Z921,Z921⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5676 u38 38) u102 102),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2778,(R (R Z7341 u24 24) u88 88),Z2778,Z2778⟩,Z3793⟩⟩,⟨⟨⟨Z141,(R (R Z4334 u38 38) u102 102),Z141,Z141⟩,⟨Z1138,Z5341,Z1138,Z1138⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨Z3023,(R Z7851 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u103 Z344 103),Z4651,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1381,(R (R Z5455 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3325⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4840 u38 38) u102 102),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1530 93),Z5579,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2648,Z6993,Z2648,Z2648⟩,Z3582⟩,⟨⟨Z959,Z5240,Z959,Z959⟩,⟨(R u44 Z1835 44),Z5712,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u103 Z2819 103),(R (R Z7508 u24 24) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z5271,Z998,Z998⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5744,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2880,Z7606,Z2880,Z2880⟩⟩,⟨⟨Z186,Z4458,Z186,Z186⟩,⟨Z1191,(R (R Z5373 u38 38) u102 102),Z1191,Z1191⟩,⟨(R u44 Z2259 44),(R (R Z6054 u24 24) u88 88),(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u122 Z3079 122)⟩,⟨⟨(R u80 Z397 80),Z4773,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1422,Z5491,Z1422,Z1422⟩,⟨(R u113 Z2514 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3393⟩,⟨⟨(R u80 Z758 80),(R (R Z4872 u38 38) u102 102),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),(R (R Z5619 u38 38) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2674,(R Z7120 u92 92),Z2674,Z2674⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4210,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1039 u92 92),Z5298,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5781,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u122 Z2975 122),(R (R Z7663 u24 24) u88 88),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4519 u38 38) u102 102),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1287 93),Z5401,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2319 109),Z6256,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3198⟩,⟨⟨(R u76 Z488 76),Z4796,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1485 93),Z5530,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2552 113),Z6840,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5195,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z5657,Z1712,Z1712⟩,⟨Z2734,(R Z7240 u92 92),Z2734,Z2734⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4270,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,Z5322,Z1101,Z1101⟩,⟨(R u109 Z2122 109),(R (R Z5812 u38 38) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u122 Z2994 122),(R Z7710 u92 92),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z314,(R (R Z4597 u38 38) u102 102),Z314,Z314⟩,⟨(R u122 Z1351 122),Z5437,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u109 Z2356 109),(R (R Z6454 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3311 u127 127)⟩,⟨⟨(R u76 Z542 76),Z4821,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1501 29),(R (R Z5554 u38 38) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z6959 u24 24) u88 88),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3524⟩,⟨⟨Z926,Z5219,Z926,Z926⟩,⟨(R u99 Z1800 99),Z5689,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2784 u102 102),(R Z7361 u64 64),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3816⟩⟩,⟨⟨⟨Z160,Z4378,Z160,Z160⟩,⟨(R Z1142 u88 88),Z5347,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2205,Z5866,Z2205,Z2205⟩,Z3034⟩,⟨⟨Z353,Z4666,Z353,Z353⟩,⟨Z1400,Z5460,Z1400,Z1400⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6530 u64 64) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3335⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4847,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1552 u78 78),Z5593,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2653,Z7011,Z2653,Z2653⟩,Z3589⟩,⟨⟨Z968,Z5247,Z968,Z968⟩,⟨(R u99 Z1845 99),(R (R Z5718 u38 38) u102 102),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u103 Z2832 103),(R Z7520 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3880,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z980,Z5255,Z980,Z980⟩,⟨(R u99 Z1854 99),(R (R Z5723 u38 38) u102 102),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2846,(R (R Z7568 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R Z166 u12 12),Z4402,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1147 u88 88),(R (R Z5354 u38 38) u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u99 Z2235 99),(R (R Z5982 u24 24) u88 88),(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R Z3047 u127 127)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4686,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1407 u92 92),Z5467,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u80 Z2481 80),(R Z6670 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3351⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4856,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5601,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2662,Z7085,Z2662,Z2662⟩,Z3613⟩⟩,⟨⟨⟨Z35,(R (R Z4014 u38 38) u102 102),Z35,Z35⟩,⟨Z1009,(R (R Z5278 u38 38) u102 102),Z1009,Z1009⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z5754 u38 38) u102 102),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R Z2890 u88 88),(R (R (R Z7635 u24 24) u88 88) u92 92),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u65 Z221 65),Z4490,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z5380,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z6122 u24 24) u88 88),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z441 65),Z4781,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1434 u12 12),Z5499,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2522,(R (R (R Z6818 u24 24) u88 88) u92 92),Z2522,Z2522⟩,Z3422⟩,⟨⟨(R u80 Z813 80),Z4885,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5634,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2679,(R (R Z7203 u24 24) u88 88),Z2679,Z2679⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1050 29),Z5304,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2066 103),(R (R Z5798 u38 38) u102 102),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u122 Z2983 122),(R (R Z7676 u24 24) u88 88),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4534,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1307,Z5410,Z1307,Z1307⟩,⟨(R u109 Z2324 109),(R Z6360 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z501 76),(R (R Z4804 u38 38) u102 102),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1490 93),Z5537,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6859,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3465⟩,⟨⟨Z898,Z5201,Z898,Z898⟩,⟨Z1752,(R (R Z5663 u38 38) u102 102),Z1752,Z1752⟩,⟨(R Z2760 u38 38),(R (R Z7308 u24 24) u88 88),(R Z2760 u38 38),(R Z2760 u38 38)⟩,Z3759⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4306,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1117 u24 24),Z5330,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z2151 44),Z5843,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2999,(R Z7747 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z332,(R (R Z4603 u38 38) u102 102),Z332,Z332⟩,⟨Z1363,Z5444,Z1363,Z1363⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6472 u24 24) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3316⟩,⟨⟨(R u76 Z547 76),Z4828,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5567,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z6974 u24 24) u88 88),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3536⟩,⟨⟨Z932,Z5230,Z932,Z932⟩,⟨Z1818,Z5699,Z1818,Z1818⟩,⟨(R u63 Z2792 63),Z7496,(R u63 Z2792 63),(R u63 Z2792 63)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,Z5261,Z986,Z986⟩,⟨(R Z1870 u108 108),Z5735,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2868,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z176 76),Z4426,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1167,Z5361,Z1167,Z1167⟩,⟨(R u44 Z2245 44),Z5998,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R Z3051 u127 127)⟩,⟨⟨Z380,Z4715,Z380,Z380⟩,⟨(R Z1411 u92 92),(R (R Z5475 u38 38) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2505 49),(R (R Z6736 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩,⟨⟨Z724,Z4862,Z724,Z724⟩,⟨(R u29 Z1567 29),Z5605,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2666,(R (R Z7108 u24 24) u88 88),Z2666,Z2666⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R (R Z5282 u38 38) u102 102),Z1018,Z1018⟩,⟨(R u103 Z2027 103),(R (R Z5758 u38 38) u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R (R (R Z7641 u24 24) u88 88) u92 92),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u65 Z233 65),Z4501,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z5386 u38 38) u102 102),Z1254,Z1254⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6186 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z459,Z4787,Z459,Z459⟩,⟨(R u29 Z1468 29),(R (R Z5512 u38 38) u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2528 49),(R (R Z6824 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3428⟩,⟨⟨(R u80 Z823 80),Z4895,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5644,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2694 49),Z7219,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4242,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z5310,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2082 u102 102),(R (R Z5803 u38 38) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u122 Z2987 122),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4553 u38 38) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1321,Z5424,Z1321,Z1321⟩,⟨Z2329,(R Z6408 u92 92),Z2329,Z2329⟩,Z3303⟩,⟨⟨Z525,Z4811,Z525,Z525⟩,⟨(R u93 Z1494 93),Z5544,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2577 49),(R Z6890 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3496⟩,⟨⟨Z907,Z5206,Z907,Z907⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z5673 u38 38) u102 102),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2771,(R (R Z7320 u24 24) u88 88),Z2771,Z2771⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,Z5337,Z1127,Z1127⟩,⟨Z2180,Z5850,Z2180,Z2180⟩,⟨(R u63 Z3006 63),(R Z7807 u64 64),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4614 u38 38) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1374,Z5451,Z1374,Z1374⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6480 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3321⟩,⟨⟨Z555,Z4835,Z555,Z555⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5575,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2645,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2645,Z2645⟩,Z3572⟩,⟨⟨Z941,Z5236,Z941,Z941⟩,⟨(R u44 Z1832 44),(R (R Z5708 u38 38) u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2810 u39 39),(R (R Z7504 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z5266,Z992,Z992⟩,⟨(R u109 Z1917 109),Z5740,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2874,Z7589,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z182 76),Z4446,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1173 u24 24),Z5369,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2253 44),(R Z6026 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u80 Z390 80),Z4770,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1417,(R (R Z5479 u38 38) u102 102),Z1417,Z1417⟩,⟨(R u113 Z2510 113),Z6796,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3385⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4869 u38 38) u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z5613,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2671,(R (R Z7114 u24 24) u88 88),Z2671,Z2671⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4194,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5294,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2049,Z5772,Z2049,Z2049⟩,⟨(R u113 Z2934 113),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4514,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1278,Z5398,Z1278,Z1278⟩,⟨(R u109 Z2316 109),(R Z6230 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u122 Z3195 122)⟩,⟨⟨(R u14 Z477 14),Z4792,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1477 29),Z5525,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2549 113),(R Z6831 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4901,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5653,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2719 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4254,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),Z5317,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2115 109),(R (R Z5808 u38 38) u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u122 Z2991 122),(R (R Z7696 u64 64) u92 92),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z305,Z4583,Z305,Z305⟩,⟨(R u122 Z1342 122),Z5433,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u45 Z2335 45),Z6444,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3307⟩,⟨⟨(R Z536 u12 12),Z4816,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1498 93),Z5549,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2590 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3505⟩,⟨⟨Z922,(R (R Z5213 u38 38) u102 102),Z922,Z922⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z5677 u38 38) u102 102),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R Z2781 u102 102),(R (R (R Z7342 u24 24) u64 64) u88 88),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3794⟩⟩,⟨⟨⟨Z147,Z4358,Z147,Z147⟩,⟨Z1139,Z5342,Z1139,Z1139⟩,⟨(R u44 Z2192 44),Z5857,(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3028⟩,⟨⟨(R u103 Z345 103),Z4662,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1382,Z5457,Z1382,Z1382⟩,⟨(R u109 Z2421 109),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3327⟩,⟨⟨(R u76 Z593 76),Z4842,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1531 93),Z5584,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2649,Z6995,Z2649,Z2649⟩,Z3585⟩,⟨⟨Z960,Z5242,Z960,Z960⟩,⟨(R u44 Z1836 44),Z5713,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2820,(R (R Z7510 u24 24) u88 88),Z2820,Z2820⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z5272,Z999,Z999⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5745,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2883,Z7607,Z2883,Z2883⟩⟩,⟨⟨(R u76 Z187 76),Z4463,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1192,Z5375,Z1192,Z1192⟩,⟨(R u44 Z2263 44),(R (R Z6056 u24 24) u88 88),(R u44 Z2263 44),(R u44 Z2263 44)⟩,(R u122 Z3080 122)⟩,⟨⟨(R Z402 u88 88),Z4774,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1424,Z5492,Z1424,Z1424⟩,⟨(R u113 Z2515 113),Z6808,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3395⟩,⟨⟨Z776,(R (R Z4873 u38 38) u102 102),Z776,Z776⟩,⟨(R u93 Z1593 93),(R (R Z5620 u38 38) u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2675,(R Z7136 u64 64),Z2675,Z2675⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4214,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5299,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2061 103),Z5783,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u122 Z2976 122),(R (R Z7665 u24 24) u88 88),(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨(R Z270 u38 38),Z4525,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1292 93),Z5403,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2320 109),Z6288,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3199⟩,⟨⟨(R u76 Z489 76),Z4797,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1486 93),Z5532,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6842,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5196,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1734 u38 38),Z5658,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2745,(R (R Z7247 u64 64) u92 92),Z2745,Z2745⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4274,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1102,Z5324,Z1102,Z1102⟩,⟨(R u109 Z2128 109),(R (R Z5814 u38 38) u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u122 Z2995 122),(R (R Z7711 u64 64) u92 92),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z317,(R (R Z4598 u38 38) u102 102),Z317,Z317⟩,⟨(R u122 Z1353 122),Z5438,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u109 Z2358 109),(R (R Z6456 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3312 u127 127)⟩,⟨⟨(R u76 Z543 76),Z4823,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1502 29),(R (R Z5555 u38 38) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2605 113),Z6963,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3525⟩,⟨⟨Z927,Z5224,Z927,Z927⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5690,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R Z2785 u102 102),Z7371,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3818⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4382,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1143 u88 88),Z5349,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2215 u35 35),Z5869,(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3035⟩,⟨⟨Z354,Z4667,Z354,Z354⟩,⟨Z1401,Z5461,Z1401,Z1401⟩,⟨Z2469,Z6540,Z2469,Z2469⟩,Z3337⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4849,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z5594,Z1553,Z1553⟩,⟨Z2654,(R Z7026 u64 64),Z2654,Z2654⟩,Z3591⟩,⟨⟨Z969,Z5248,Z969,Z969⟩,⟨(R u99 Z1847 99),(R (R Z5719 u38 38) u102 102),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2835 u127 127),(R (R Z7521 u64 64) u92 92),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35240 ok35240)
