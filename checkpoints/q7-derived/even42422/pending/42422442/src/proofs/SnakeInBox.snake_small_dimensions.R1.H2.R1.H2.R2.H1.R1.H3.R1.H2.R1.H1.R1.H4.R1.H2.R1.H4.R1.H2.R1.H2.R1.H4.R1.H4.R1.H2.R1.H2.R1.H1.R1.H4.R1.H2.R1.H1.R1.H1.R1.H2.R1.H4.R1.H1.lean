import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s40501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 6789140491931134230550) (lf 57349)) (node (lf 3154485291) (lf 139648178307096) (lf 9076734941847163109446) (lf 3154485291)) (node (lf 117111747289221) (lf 7896107278036934131756) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 936838890701586468) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 10939990040) (lf 891813885987192864) (lf 1138699)) (node (lf 3691421747) (lf 900805692213231644) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 7822284278442500816950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 1071957876786708536) (lf 7449976937) (lf 7449976937))) (node (node (lf 46732801187861) (lf 13691805772) (lf 8707745998485074772004) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 105564793733166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 1130484879725854732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753864818872) (lf 1071933684510359564) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1269907) (lf 918839882200670272) (lf 936857585956028486) (lf 1269907)) (node (lf 4094009373) (lf 819754091852234792) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 1130534358286712852) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 1153029266276384782) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3375457) (lf 1107982275423682582) (lf 1204363)) (node (lf 11068532865973856010252) (lf 774702707113295896) (lf 1153052360450097232) (lf 11068532865973856010252)) (node (lf 1646665) (lf 9371954890327439704108) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 882796796832153638) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472331) (lf 954870333587488792) (lf 1044943972181000224) (lf 13758472331)) (node (lf 64324987297813) (lf 7896026204447548293148) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 1008906380411404342) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 936857584546742342) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670533) (lf 94568939094056) (lf 8707908128071660404772) (lf 117108525670533)) (node (lf 11511025036863824265240) (lf 139650057355316) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549291054145634376) (lf 1062934733606715404) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 14093884496544365527102) (lf 1071953477733564428) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53330676293661) (lf 954875284275494988) (lf 1108013063494090856) (lf 53330676293661)) (node (lf 8523341871) (lf 954868679756480552) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652176) (lf 1130512368188047382) (lf 140752589652176) (lf 140752589652176)) (node (lf 3326247) (lf 1071938082556870676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1613957) (lf 3375473) (lf 8707908120375079010326) (lf 1613957)) (node (lf 8707709974640019669132) (lf 7896071238244798824472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 9371909855430677545006) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 140754334040102) (lf 1941613) (lf 1941613))) (node (node (lf 1215997189164187654) (lf 900827138327379996) (lf 1108015258624950304) (lf 1215997189164187654)) (node (lf 134702859460773) (lf 7896161312436369653788) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 963875881695756352) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386390102) (lf 1130534362313244752) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100615582834835) (lf 117660831105064) (lf 1098975077242667046) (lf 100615582834835)) (node (lf 499755) (lf 112163608428616) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1130511268139532302) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 792716007318929422) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044227608610) (lf 1144030862041055299) (lf 8707755016679445807160) (lf 88255274414894044227608610)) (node (lf 141300197744825) (lf 1008922871206674472) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 11812429856) (lf 1892547) (lf 1892547)) (node (lf 3473719) (lf 891809493175287828) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1368199) (lf 3219847) (lf 828753594659684384) (lf 1368199)) (node (lf 131403384971431) (lf 1008889887736987672) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 7896107282434980642868) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307430383788) (lf 138004682637422) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1543675923) (lf 11543273516) (lf 891809494249029668) (lf 1543675923)) (node (lf 65424633159703) (lf 15033172008) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 1144024264971616328) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372058511608756486326) (lf 1108016360619688046) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1677910037) (lf 1008913530458210348) (lf 1153055656166457382) (lf 1677910037)) (node (lf 2056383) (lf 14362312790) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 137998641659924) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 7674584203072756809742) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 7895909108658213191704) (lf 8560181070686570725444) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 8264952087519248678956) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 134150821412896) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 8707800032884510294036) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548871) (lf 3178841) (lf 8781388851895389683734) (lf 548871)) (node (lf 11611234443) (lf 918817891967893528) (lf 9076843028238220197958) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 7822338316140471222316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1062939682415673380) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 774708756306296856) (lf 1071957873766367264) (lf 11476787339)) (node (lf 12282388627) (lf 7084324429206577840156) (lf 12282388627) (lf 12282388627)) (node (lf 7449747527) (lf 9371810780636921724982) (lf 7449747527) (lf 7449747527)) (node (lf 1657385143260479568) (lf 140754334187576) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 99516071190675) (lf 14362632278) (lf 8560181053094384680996) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 117659421818926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 1130493675819008012) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089211) (lf 7305649320498383061004) (lf 2089211) (lf 2089211))) (node (node (lf 51129505521677) (lf 105564056027200) (lf 1098987172541661254) (lf 51129505521677)) (node (lf 12953559213) (lf 954862082686615592) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 85222217744406) (lf 17114587351) (lf 17114587351)) (node (lf 3211553) (lf 675621310113693716) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3539297) (lf 8707691947592964833302) (lf 1597587)) (node (lf 103915728511141) (lf 9371729699350954491928) (lf 1153051262549065832) (lf 103915728511141)) (node (lf 5436416071) (lf 7527136368864564609070) (lf 5436416071) (lf 5436416071)) (node (lf 7047028777) (lf 936839992360697894) (lf 7047028777) (lf 7047028777))) (node (node (lf 10537246853) (lf 89620399226904) (lf 140750776483872) (lf 10537246853)) (node (lf 93091568025198314593222676) (lf 7822284264148849655836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448841) (lf 8265042170506912530496) (lf 5436448841) (lf 5436448841)) (node (lf 13724936101521842143284) (lf 1062958374113345606) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7822122132367603810436) (lf 98966985670696) (lf 9076861023945032040484) (lf 7822122132367603810436)) (node (lf 101717107974297) (lf 116560447045686) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054011318296) (lf 140754333827084) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 141304358887615) (lf 8560117989505461846028) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 303139) (lf 112161125793868) (lf 1108015262517346412) (lf 303139)) (node (lf 12819292335) (lf 1144019866924613672) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 1130531059885998102) (lf 942183) (lf 942183)) (node (lf 3391789) (lf 6125057704176870785044) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3195253) (lf 1153052356557783062) (lf 11074183301)) (node (lf 61026049777679) (lf 7527172385566955733016) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747652) (lf 7379517383576880857140) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8389501005) (lf 138001864065092) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171597) (lf 954848888547205148) (lf 140753461166112) (lf 1171597)) (node (lf 9002857885867424759972) (lf 963856090486456348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 7822338331533634011208) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 140754334384208) (lf 17114783987) (lf 17114783987))) (node (node (lf 118209782161559) (lf 139648916504616) (lf 7674674288259443916838) (lf 118209782161559)) (node (lf 516139) (lf 13422788680) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1130517865209397262) (lf 1728715) (lf 1728715)) (node (lf 3260675) (lf 96766552965134) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499013) (lf 1144037463741677664) (lf 8707800052675719594040) (lf 99517413499013)) (node (lf 141300197695665) (lf 117656066375720) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925283) (lf 107756703186971) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 1071953478270435348) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 1107976775717404704) (lf 13355835527)) (node (lf 7010555477762724118670) (lf 98966515908636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 7896125296833490157620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927727) (lf 138005219508342) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 12080930868) (lf 1071953479344177188) (lf 14161191059)) (node (lf 101717107957927) (lf 98967589650476) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 963882478765523020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001705) (lf 140754334679156) (lf 17249001705) (lf 17249001705))) (node (node (lf 31338296188949) (lf 1144021519413788718) (lf 1044936280431722552) (lf 31338296188949)) (node (lf 1400987) (lf 17046683772) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 1130494775867523092) (lf 8389369885) (lf 8389369885)) (node (lf 3260687) (lf 9076536752677232869390) (lf 3260687) (lf 3260687))) (node (node (lf 127005875364007) (lf 10200875032) (lf 8560226106682844512324) (lf 127005875364007)) (node (lf 46734412161093) (lf 7527091331768779194412) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 747687708499165220) (lf 16443580645) (lf 16443580645)) (node (lf 3293509) (lf 9003074038853966594068) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3293529) (lf 6789149499130388987926) (lf 1138821)) (node (lf 15771984011) (lf 83571205537816) (lf 1153055658313941062) (lf 15771984011)) (node (lf 98531217821732469624815622) (lf 9371864818334892130348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1130537657895387172) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932939) (lf 864780748853870616) (lf 891820483057057824) (lf 42333143932939)) (node (lf 1482805) (lf 8264925057125391384604) (lf 1482805) (lf 1482805)) (node (lf 7449665551) (lf 8265042165009354391606) (lf 7449665551) (lf 7449665551)) (node (lf 202317388120144) (lf 1130517868833275972) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 117110136283283) (lf 15033172035) (lf 9076689887159191650340) (lf 117110136283283)) (node (lf 31339772813337) (lf 100067638165556) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839167513) (lf 138000521592844) (lf 5839167513) (lf 5839167513)) (node (lf 14020088513050675347516) (lf 1153011673955860492) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 85837127663780156267462668) (lf 918844280247222339) (lf 1062963873080770640) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 1144013269854748712) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600452128) (lf 747682760361295894) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195173) (lf 747678904554356756) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 7674728322658879438870) (lf 2483134469)) (node (lf 130304007577741) (lf 7527082313574408159256) (lf 1153055660864077932) (lf 130304007577741)) (node (lf 57729796874309) (lf 864786794288775214) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 1062940781927301158) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13758603405) (lf 10469531676) (lf 1107999865461932064) (lf 13758603405)) (node (lf 134702322573477) (lf 7822320292945868685340) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 8265060184905422045248) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 1130537660177088582) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309060) (lf 109955995164712) (lf 1153055656032239652) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 139650191573046) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 738675560569667598) (lf 778315) (lf 778315)) (node (lf 9445881521099733975230) (lf 8707800028486463782924) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351843) (lf 1144026463994478659) (lf 140753864360052) (lf 1351843)) (node (lf 1581121) (lf 1008916274136809512) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130537656955863062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 7674584206371291693076) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543626759) (lf 3162487) (lf 891802890870751264) (lf 1543626759)) (node (lf 11142328850567594819598) (lf 9371846792941266337816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772246155) (lf 7379562419573154644020) (lf 15772246155) (lf 15772246155)) (node (lf 110016824868412175078228012) (lf 138002669371472) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1712271) (lf 89620667662364) (lf 792724804888477732) (lf 1712271)) (node (lf 9002857885867424645268) (lf 11677319208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704818709) (lf 7896161336625625464904) (lf 5704818709) (lf 5704818709)) (node (lf 17114783959) (lf 1130534363923857512) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 864785697394393132) (lf 1153029267886997542) (lf 963853893275631750)) (node (lf 1564861) (lf 123158993305676) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1130533258372415502) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 1044913185855111182) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631049378) (lf 85772107743256) (lf 8707908139066776682552) (lf 1026919682631049378)) (node (lf 1153027620231151792) (lf 7379481350381815316524) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 108862053597216) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 8560117993903508357140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 3359103) (lf 108863462883360) (lf 1253511)) (node (lf 8781505959783715618958) (lf 112160655638556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301381) (lf 8265096207105371308084) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 1130511270958104632) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 12885426211) (lf 7305739405685070168100) (lf 1220629)) (node (lf 101717107859607) (lf 112161729380396) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986667603) (lf 963886876812034132) (lf 7986667603) (lf 7986667603)) (node (lf 17248985273) (lf 792714907673067532) (lf 17248985273) (lf 17248985273))) (node (node (lf 10330428900450345598996) (lf 1008905283517022260) (lf 1107986675215024184) (lf 10330428900450345598996)) (node (lf 1548349) (lf 900814488306286632) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 882790749048438804) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 891809492772634638) (lf 3162391) (lf 3162391))) (node (node (lf 1035927981061849222) (lf 100065759117336) (lf 8707908145663846449220) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 7527136367765052981292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 828752501791981604) (lf 15906676933) (lf 15906676933)) (node (lf 3227975) (lf 891795194289324054) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 936845489583292438) (lf 1138823)) (node (lf 11068316684945203691532) (lf 7527046284777389129752) (lf 8781713142954398154832) (lf 11068316684945203691532)) (node (lf 963880284776317062) (lf 8265105209906579554348) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 96768164585510) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797112474035109892) (lf 918823944382414872) (lf 1071964470836232224) (lf 9887797112474035109892)) (node (lf 64324987412501) (lf 7896017197248293535772) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 7896161326730020814902) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 1130534361507938372) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 1597564) (lf 8781587017975575740452) (lf 99516071190661)) (node (lf 35737953542185) (lf 116560312827956) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510256201) (lf 1130512367516958732) (lf 6510256201) (lf 6510256201)) (node (lf 2089087) (lf 882802293383659532) (lf 2089087) (lf 2089087))) (node (node (lf 990895282651873420) (lf 109964250021960) (lf 140751448440912) (lf 990895282651873420)) (node (lf 4362592303) (lf 963870381587218472) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 1130504671606538262) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162407) (lf 891794094777696276) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 8560181045397803286550) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 7896026202248525037592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512069) (lf 8265060175009817395246) (lf 13490512069) (lf 13490512069)) (node (lf 15906726091) (lf 1098969578946330662) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552966797) (lf 878296495806578716) (lf 1108013059601661984) (lf 112711552966797)) (node (lf 101716973625493) (lf 9371846795140289593372) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 8265096213702441074752) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1044949473161969744) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238889312274) (lf 116553870016547) (lf 936845490657034278) (lf 10256777044238889312274)) (node (lf 12953526425) (lf 117660629778496) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 96767426281486) (lf 1810643) (lf 1810643)) (node (lf 17249067201) (lf 9076861010750892507148) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351717) (lf 1008922877850550356) (lf 8707746009480191049784) (lf 1351717)) (node (lf 11806208975238779568160) (lf 1008918473160097832) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 90170355646496) (lf 1876163) (lf 1876163)) (node (lf 3473717) (lf 792724803814735892) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4764917767) (lf 3309943) (lf 1071946878649925664) (lf 4764917767)) (node (lf 97318524477583) (lf 9371864807339775852568) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 864790092823658548) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307833233580) (lf 129754184507500) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14027202701) (lf 1144021518205829148) (lf 8781397866791225835556) (lf 14027202701)) (node (lf 65424767508519) (lf 13422362664) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 8265105225299742343240) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 1071986464089030764) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 918841537910636588) (lf 8707800042780114944038) (lf 963870385950048390)) (node (lf 2056381) (lf 123159530176596) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 140754333843470) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 792723703900438542) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 7084252369413516525592) (lf 1153051259327840312) (lf 30239724216359)) (node (lf 581699) (lf 7379508371979579588652) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 138004279394336) (lf 7047258149) (lf 7047258149)) (node (lf 3473729) (lf 8781532965983954173972) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1646725) (lf 3473791) (lf 130853695766560) (lf 1646725)) (node (lf 12953460911) (lf 10469998620) (lf 12953460911) (lf 12953460911)) (node (lf 130305886822541) (lf 1008905280899776564) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 1130517868027969592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29139004497941) (lf 13423108168) (lf 1153022670682914852) (lf 29139004497941)) (node (lf 135801968418983) (lf 11543740460) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986667543) (lf 9371954913417183887446) (lf 7986667543) (lf 7986667543)) (node (lf 1153056760913526968) (lf 882782497342226444) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12416393365) (lf 864791194952532022) (lf 1044942877501489220) (lf 12416393365)) (node (lf 8389140541) (lf 1008900880973791272) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 1130517865612050452) (lf 6510338135) (lf 6510338135)) (node (lf 3408153) (lf 7231952417295469838350) (lf 3408153) (lf 3408153))) (node (node (lf 57728185999399) (lf 116558433779736) (lf 1153052359644790852) (lf 57728185999399)) (node (lf 125907840344261) (lf 864785694777147436) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 891802896575283236) (lf 15369543845) (lf 15369543845)) (node (lf 3375437) (lf 1071939182068498454) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 7305649325995941199894) (lf 155653)) (node (lf 3154468875) (lf 810731499300388888) (lf 1153035867104346182) (lf 3154468875)) (node (lf 8412670172896167502018) (lf 8265042159511796252716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 1130517866685792292) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 10201096216) (lf 936849882931986464) (lf 1006739467)) (node (lf 12282405043) (lf 918820090991149084) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 7896071254737473241142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976913) (lf 1130534360702631992) (lf 7449976913) (lf 7449976913))) (node (node (lf 83418980732527781374738436) (lf 14228414548) (lf 8781532974780047196196) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 109962840309806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 1130485979237498892) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 1107962482066194444) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 918841539252813888) (lf 1044943977013116998) (lf 1269899)) (node (lf 8389107757) (lf 864790088797028392) (lf 8389107757) (lf 8389107757)) (node (lf 1040479) (lf 1130537656821645332) (lf 1040479) (lf 1040479)) (node (lf 3473693) (lf 8781713106670514438158) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3408225) (lf 140749300744214) (lf 1335435)) (node (lf 97318390292645) (lf 7379481339386699038744) (lf 1153055658985029712) (lf 97318390292645)) (node (lf 44535120453701) (lf 7822230230848925761582) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1130511269750145062) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 963859940656201752) (lf 1062958370958917664) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 8264961085922410414108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 663625) (lf 7527172407557188288576) (lf 663625) (lf 663625)) (node (lf 13724936101522781798484) (lf 1130517868967493702) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117110136348821) (lf 107213926793256) (lf 8781695104366632828964) (lf 117110136348821)) (node (lf 11511056563710617518104) (lf 105565330604086) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1549291054145634328) (lf 1130533258238197772) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 115457101795695841518534718) (lf 1098975075497836556) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 53330676293657) (lf 963882483530252364) (lf 140753059053672) (lf 53330676293657)) (node (lf 12953575607) (lf 963875879145439272) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 936833944711200790) (lf 843877) (lf 843877)) (node (lf 3457321) (lf 1098959680723746836) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 9076843001849941131286) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 8265006119719660945432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399365) (lf 1008901982364893230) (lf 14027399365) (lf 14027399365)) (node (lf 8389501035) (lf 101166882185272) (lf 8389501035) (lf 8389501035))) (node (node (lf 11745222795) (lf 918820090991370268) (lf 140753326932000) (lf 11745222795)) (node (lf 134702859460757) (lf 8265096193911231774748) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309215443) (lf 9371909865326282195008) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386258998) (lf 1130537660848177232) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118207768879251) (lf 123156241842216) (lf 1107982276497424422) (lf 118207768879251)) (node (lf 499739) (lf 116561655005256) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 891797947900542990) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 6789077437138304417806) (lf 3187075) (lf 3187075))) (node (node (lf 88255274378863047984037892) (lf 1008923977362178134) (lf 9076689898154307928120) (lf 88255274378863047984037892)) (node (lf 141300197744817) (lf 116556554731560) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892515) (lf 16845766688) (lf 1892515) (lf 1892515)) (node (lf 3178809) (lf 936845489449074708) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1630343) (lf 3375485) (lf 936839987327189024) (lf 1630343)) (node (lf 131404458746023) (lf 10469310492) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 900818889842688052) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 134152231018612) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 11677319203) (lf 936845490522816548) (lf 5570224147)) (node (lf 93694038668630720082395158) (lf 1015848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990909030104334484) (lf 7896161338824648720460) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001717) (lf 1130538762373087342) (lf 17249001717) (lf 17249001717))) (node (node (lf 31338296188951) (lf 94568939749420) (lf 882806693846089784) (lf 31338296188951)) (node (lf 1466539) (lf 139652339056726) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 738675560972320788) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 8560027918612425900046) (lf 3260685) (lf 3260685))) (node (node (lf 88859811120682653817520134) (lf 8264843990133075312664) (lf 8707755023276515573828) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 810742499248603180) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 138005084799008) (lf 7852564517) (lf 7852564517)) (node (lf 3195205) (lf 8781587009179482718228) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 9076536757075279380502) (lf 155659)) (node (lf 15772000427) (lf 954846689523728408) (lf 8781713137456840015942) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 7896125292435443646508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 1130533259848810532) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 878296495538143256) (lf 1098979471933243424) (lf 13624270987)) (node (lf 16308953267) (lf 7379472334386467536924) (lf 16308953267) (lf 16308953267)) (node (lf 5436399631) (lf 7527172402059630149686) (lf 5436399631) (lf 5436399631)) (node (lf 202317522370664) (lf 891820488761327684) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 117108257235091) (lf 14362001475) (lf 8707755005684329529380) (lf 117108257235091)) (node (lf 1515577) (lf 123156980039726) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 747682759690207244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 7674584201973245181964) (lf 2056435) (lf 2056435))) (node (node (lf 85835946946058649289785356) (lf 105561438314560) (lf 1107994371796418630) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 963869282075574312) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 137998775877654) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 792716007721582612) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 8781478923887937257494) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 6715425574329711493144) (lf 1153052362060709992) (lf 97318390243469)) (node (lf 57729796874311) (lf 7822284274044454305838) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 1130517866820010022) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11610988677) (lf 1144003925751349272) (lf 1044949469739221024) (lf 11610988677)) (node (lf 101716973740197) (lf 7896071240443822080028) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 900825486912454720) (lf 6510223437) (lf 6510223437)) (node (lf 16443662549) (lf 1130533262130511942) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230220957885309074) (lf 100066497314856) (lf 1153051257985663012) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 117659958689846) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 698140415144149006) (lf 778333) (lf 778333)) (node (lf 140204310388927) (lf 8707691942095406694412) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 319523) (lf 112158508154947) (lf 140753327489132) (lf 319523)) (node (lf 17114325175) (lf 918844280247222312) (lf 17114325175) (lf 17114325175)) (node (lf 843843) (lf 1130533258909286422) (lf 843843) (lf 843843)) (node (lf 3440941) (lf 792723704303091732) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3277173) (lf 747687700647411744) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 7822320290746845429784) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 630859) (lf 7822239241346715402292) (lf 630859) (lf 630859)) (node (lf 8389500973) (lf 108863463579718) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879440525) (lf 954870333855924252) (lf 1108019656671526944) (lf 11879440525)) (node (lf 9002857885867424759956) (lf 1008892086760243228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933445) (lf 7896125307828606435400) (lf 5704933445) (lf 5704933445)) (node (lf 16577880279) (lf 1062977065811017832) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782145171) (lf 139651063988264) (lf 8707691956389057855526) (lf 118209782145171)) (node (lf 516123) (lf 139651399532616) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 1044920335231418382) (lf 2056403) (lf 2056403)) (node (lf 3285391) (lf 828740400520101902) (lf 3285391) (lf 3285391))) (node (node (lf 125906229502117) (lf 139648916504700) (lf 8781587028970692018232) (lf 125906229502117)) (node (lf 869299194305118384) (lf 1144031961552699432) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 107762541953056) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 1107982275289464852) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 140748628738080) (lf 11208417415)) (node (lf 8781505959783715651750) (lf 100066027552796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 8265060178308352278580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1040495) (lf 17181311131) (lf 1040495) (lf 1040495))) (node (node (lf 12013723795) (lf 12080144436) (lf 1098975077108449316) (lf 12013723795)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653250196) (lf 1008918475039309900) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001657) (lf 140753998405750) (lf 17249001657) (lf 17249001657))) (node (node (lf 2214797333) (lf 819754099167117364) (lf 1062950678941237304) (lf 2214797333)) (node (lf 2056363) (lf 783720896249823272) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 96767426330644) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 1153011674090078222) (lf 3195157) (lf 3195157))) (node (node (lf 819750800901554310) (lf 94568200896536) (lf 8707800059272789360708) (lf 819750800901554310)) (node (lf 55531042086981) (lf 8264961094718503436332) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 1130494776941264932) (lf 15638241477) (lf 15638241477)) (node (lf 3342661) (lf 9076861015148939018260) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 7305658333195195957270) (lf 1204357)) (node (lf 1417261) (lf 6641602569237720039448) (lf 8707908152260916215888) (lf 1417261)) (node (lf 127008023060679) (lf 7896161321232462676012) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1107975678689460260) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932933) (lf 900809545872900120) (lf 936856480001851424) (lf 42333143932933)) (node (lf 31339638579237) (lf 7084360458003596869660) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879407054918) (lf 900819989354315830) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7986913395) (lf 1044942876092203076) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657349) (lf 15033983072) (lf 1153030367264423972) (lf 86321931657349)) (node (lf 35737953558569) (lf 105565196386356) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510272585) (lf 1130504670935449612) (lf 6510272585) (lf 6510272585)) (node (lf 14020088513050675216444) (lf 7674593209172499939340) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 846763051944411276) (lf 954873085252239432) (lf 1071971072335528016) (lf 846763051944411276)) (node (lf 864795044384964764) (lf 864791188308672552) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345490641) (lf 1130494776001740822) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260709) (lf 96766955618324) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 8560172038198548529174) (lf 4630618117)) (node (lf 103915460010125) (lf 8264952076524132401176) (lf 1153055660998295662) (lf 103915460010125)) (node (lf 7047028805) (lf 9371810776238875213870) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 1130533259983028262) (lf 1925227) (lf 1925227))) (node (node (lf 13758734477) (lf 13087506460) (lf 140751447654432) (lf 13758734477)) (node (lf 103916265447589) (lf 7896107269240841109532) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 918839885421969472) (lf 15101206733) (lf 15101206733)) (node (lf 16443416757) (lf 1107994370387132486) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 112155286634531) (lf 828759099599945766) (lf 1237015)) (node (lf 106115288703129) (lf 109964048269376) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 1130493675953225742) (lf 778267) (lf 778267)) (node (lf 9445881521099197104318) (lf 8781587004781436207116) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368227) (lf 1144026468625399884) (lf 140753998577782) (lf 1368227)) (node (lf 35738356228129) (lf 109959484866600) (lf 35738356228129) (lf 35738356228129)) (node (lf 1892581) (lf 1130538756467507222) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 8560027921910960783380) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617368583) (lf 3211639) (lf 936838887815544864) (lf 2617368583)) (node (lf 97318524510375) (lf 7822338305145354944536) (lf 97318524510375) (lf 97318524510375)) (node (lf 1053954476615417994) (lf 7822284277342989189172) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 127555161251944) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14027202703) (lf 85770229014556) (lf 7305658340891777351716) (lf 14027202703)) (node (lf 1499191) (lf 12080021544) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 8265096218100487585864) (lf 7852433429) (lf 7852433429)) (node (lf 17114783927) (lf 1130537662458789992) (lf 17114783927) (lf 17114783927))) (node (node (lf 963870386017198226) (lf 864785690951942188) (lf 9076689888258703278118) (lf 963870386017198226)) (node (lf 1548467) (lf 13691224140) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1071941932995690510) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 1071934784021987342) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284114751620) (lf 702645107438092312) (lf 8781695115361749106744) (lf 1026915284114751620)) (node (lf 1153027620231119024) (lf 7527055302971760164908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315726437) (lf 138001997414432) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 8707691946493453205524) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1646727) (lf 3383707) (lf 114361021104160) (lf 1646727)) (node (lf 8781505959233624260750) (lf 116558702215196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 954862085371232308) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 891813891691561016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15944596496403) (lf 12886237248) (lf 7674674287159932289060) (lf 15944596496403)) (node (lf 135802102669479) (lf 116559775957036) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054855) (lf 9371909876321398472788) (lf 6376054855) (lf 6376054855)) (node (lf 16443580601) (lf 8707529812508821061644) (lf 16443580601) (lf 16443580601))) (node (node (lf 10268893333) (lf 1008913530995081268) (lf 140749837828152) (lf 10268893333)) (node (lf 4362575925) (lf 918828887084204072) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1130511268542185492) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 1044931880103510030) (lf 3277079) (lf 3277079))) (node (node (lf 8486322024707295297670) (lf 105563317338136) (lf 9076843027138708570180) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 7822284272944942678060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1130504672546062372) (lf 15906676901) (lf 15906676901)) (node (lf 3260743) (lf 936831191234117654) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1044931880640380950) (lf 1204359)) (node (lf 11068532865973856059428) (lf 7822194189957278826520) (lf 9003074071839315427408) (lf 11068532865973856059428)) (node (lf 1035937878814244998) (lf 963864886579478572) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 138000521805862) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270128132100) (lf 918817891968114712) (lf 1107993268392067104) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 8264952078723155656732) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 8265096208204882935862) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 1130537660042870852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 17046986878) (lf 9002947946860493013028) (lf 117108257235077)) (node (lf 35737953542169) (lf 117659824472116) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510256153) (lf 1130517865075179532) (lf 6510256153) (lf 6510256153)) (node (lf 14093884496544902529118) (lf 891809492638416908) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8117414155484147122316) (lf 1144024264971190339) (lf 1062977067220303976) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 1008906378532012072) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 882790749182656534) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211559) (lf 936830091722489876) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3342697) (lf 8707800033984021921814) (lf 1155205)) (node (lf 8707709976289488486564) (lf 8264961083723387158552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 9371864819434403758126) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 1130537658029604902) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980775231620) (lf 810737553593761820) (lf 140753058463776) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 7896125283639350624284) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 954868682440998976) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260727) (lf 1130531063778312272) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 84023517546404981246148614) (lf 116559171977256) (lf 1044931881714122790) (lf 84023517546404981246148614)) (node (lf 864792845495992472) (lf 123158187999296) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 138000521609230) (lf 1810635) (lf 1810635)) (node (lf 141304358772929) (lf 1153051256375050252) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 29140078370853) (lf 116559172304980) (lf 8781532985775163473976) (lf 29140078370853)) (node (lf 1441187619047702560) (lf 112158508154920) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1876131) (lf 137999715434528) (lf 1876131) (lf 1876131)) (node (lf 3506485) (lf 6789149498030877360148) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4765048839) (lf 3342711) (lf 1107975676205760544) (lf 4765048839)) (node (lf 131403519221927) (lf 7896161310237346398232) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710733) (lf 9371810779537410097204) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 138004548419692) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1712305) (lf 1335336) (lf 1153012775078117412) (lf 1712305)) (node (lf 65424767508503) (lf 13690830888) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206597) (lf 963880279742267464) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805995245751) (lf 1130534364192292972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1253401) (lf 954857689941966892) (lf 8707908129171172032550) (lf 1253401)) (node (lf 1564851) (lf 14228095060) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 698140415546802196) (lf 8389402717) (lf 8389402717)) (node (lf 3383707) (lf 6789140487533087719438) (lf 3383707) (lf 3383707))) (node (node (lf 56628540153895) (lf 7379400274593406222360) (lf 1153052358839484472) (lf 56628540153895)) (node (lf 614467) (lf 7527082324569524437036) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 138004547862560) (lf 7852630117) (lf 7852630117)) (node (lf 3506497) (lf 7674737328758622568468) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13490135173) (lf 3506559) (lf 135251742343200) (lf 13490135173)) (node (lf 12953460909) (lf 139648446742556) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132676) (lf 9371954894725486215220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877742) (lf 1044936279022436408) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46731190542357) (lf 13422362691) (lf 7305793448880598712356) (lf 46731190542357)) (node (lf 105015642742935) (lf 139649520484396) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 1144037459111149664) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134904) (lf 891789696731185164) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 101165338640532) (lf 1144014371850010678) (lf 1062957276011003972) (lf 101165338640532)) (node (lf 4094074925) (lf 94566321848360) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 1044920335634071572) (lf 794719) (lf 794719)) (node (lf 3424537) (lf 9076626824669780443150) (lf 3424537) (lf 3424537))) (node (node (lf 57728185999397) (lf 117657945423896) (lf 8560226107782356140102) (lf 57728185999397)) (node (lf 125908377215173) (lf 9371810775139363586092) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 1130512369127571492) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 1107967979624333334) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 7674584207470803320854) (lf 90119)) (node (lf 90068884478223274941366282) (lf 864774695634141208) (lf 8707908146763358076998) (lf 90068884478223274941366282)) (node (lf 7822338331541218279556) (lf 900814491796176940) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986864231) (lf 1044925283906158628) (lf 7986864231) (lf 7986864231))) (node (node (lf 2885787659) (lf 13087473688) (lf 1044936275599491104) (lf 2885787659)) (node (lf 12148170899) (lf 954848888546983964) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 8265006136212335362102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944145) (lf 1130537659237564472) (lf 7449944145) (lf 7449944145))) (node (node (lf 83418980840614172431630340) (lf 14227767363) (lf 1153029267752779812) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 85221546655756) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1024123) (lf 6125057699778824273932) (lf 1024123) (lf 1024123))) (node (node (lf 1286173) (lf 954868685058244672) (lf 1062958375522631750) (lf 1286173)) (node (lf 8389107741) (lf 900818886352863272) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 1130538756333289492) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 9076861011850404134926) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3490145) (lf 7305739397988488773654) (lf 1597579)) (node (lf 130304007577771) (lf 7895990173451506008088) (lf 8781713156148537688168) (lf 130304007577771)) (node (lf 4899528773) (lf 8264952088618760306734) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266164902) (lf 891803996086911014) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093899) (lf 1008895936929988632) (lf 1071965570347876384) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 7379562406379015110684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794705) (lf 7822320312737077985344) (lf 794705) (lf 794705)) (node (lf 13724936101522781667380) (lf 1044943975603830854) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 117110136283269) (lf 95668450738216) (lf 8781713118765142343716) (lf 117110136283269)) (node (lf 11511056563710483300376) (lf 109963377180726) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1549285556453179416) (lf 1130534357749841932) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 141304358953199) (lf 7231952416195958210572) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1297089471455658008) (lf 1008918477656555596) (lf 1071986465498316908) (lf 1297089471455658008)) (node (lf 12953575599) (lf 1008911876090232872) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1130517865746268182) (lf 942181) (lf 942181)) (node (lf 3162411) (lf 1107966880112705556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 9076861016248450646038) (lf 11074117765)) (node (lf 1433647) (lf 864774699660869656) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 9371954891426951331886) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478797) (lf 138001058758712) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222791) (lf 918841536836894748) (lf 1099009158747635744) (lf 11745222791)) (node (lf 134702322458773) (lf 954848891231698972) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 1008911877969543232) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 1130538760359821392) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100615582834823) (lf 10939760680) (lf 140749300875302) (lf 100615582834823)) (node (lf 1007677) (lf 117661166649416) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 1130512367651176462) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 738668406630514702) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414891845003001860) (lf 1144031966183538774) (lf 1153030368606601272) (lf 88255274414891845003001860)) (node (lf 141300197728441) (lf 1144030862041055272) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 101165472088096) (lf 1990891) (lf 1990891)) (node (lf 3211577) (lf 1044931880506163220) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 1044926379994693664) (lf 10134610055)) (node (lf 131403384938639) (lf 94568469331996) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 9371846808334429126708) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909419) (lf 138005085290612) (lf 909419) (lf 909419))) (node (node (lf 10134659219) (lf 11678277678) (lf 1044931881579905060) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 17046683688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364884) (lf 8265096220299510841420) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896681) (lf 140754334629998) (lf 16577896681) (lf 16577896681))) (node (node (lf 2214797335) (lf 107213927448620) (lf 891813893100847160) (lf 2214797335)) (node (lf 1466523) (lf 15033401440) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 1130493676355878932) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 8781388847497343172622) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 702645113075236888) (lf 8781541999571487998020) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 7084369473998944649260) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 135250333057056) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 9076734914359372414996) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 1153011674626949142) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 963853888912687128) (lf 9076861042636729712710) (lf 11745452171)) (node (lf 1630279) (lf 8265060173910305767468) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1071946881670430756) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 810737553325326360) (lf 1107986671322202144) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 7822194192156302082076) (lf 16308920467) (lf 16308920467)) (node (lf 7449747471) (lf 7822320307239519846454) (lf 7449747471) (lf 7449747471)) (node (lf 202317522370640) (lf 1130512371275055172) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 99516339626131) (lf 14362894422) (lf 8781541981979301953572) (lf 99516339626131)) (node (lf 35737953558581) (lf 11677958190) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272597) (lf 1130494775330652172) (lf 6510272597) (lf 6510272597)) (node (lf 2056427) (lf 8560027917512914272268) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663781805736280084) (lf 1144019869408149568) (lf 140750777352262) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 1008905279020367912) (lf 12685058221) (lf 12685058221)) (node (lf 6510338081) (lf 738675561106538518) (lf 6510338081) (lf 6510338081)) (node (lf 3277089) (lf 7674521155976508391444) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3260771) (lf 1153022669743390742) (lf 1089541)) (node (lf 130304007577765) (lf 7084360455804573614104) (lf 9076870070726705397868) (lf 130304007577765)) (node (lf 7047028807) (lf 7896071250339426730030) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 1044926383417786406) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758472325) (lf 1143997876692082712) (lf 1062963868517138464) (lf 13758472325)) (node (lf 101716973740181) (lf 8265006121918684200988) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 7822338327135587500096) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 1071965573368102982) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230218758660702340) (lf 105564055535656) (lf 9076870031144286797860) (lf 7822230218758660702340)) (node (lf 106115288719513) (lf 123157516910646) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 1130485979371716622) (lf 761931) (lf 761931)) (node (lf 9445881521099734106334) (lf 1153022669072302092) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 352291) (lf 112163273277516) (lf 1099009162774216814) (lf 352291)) (node (lf 17114325167) (lf 954873077803057192) (lf 17114325167) (lf 17114325167)) (node (lf 942187) (lf 1071941933532561430) (lf 942187) (lf 942187)) (node (lf 3457325) (lf 6789140490831622602772) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3309941) (lf 96768029392928) (lf 13221798021)) (node (lf 11142328842320922066958) (lf 7896107267041817853976) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15772262603) (lf 7896026217641687826484) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 138001998282822) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026924173) (lf 963877533110681628) (lf 140753863868448) (lf 14026924173)) (node (lf 9002839869819446395028) (lf 9371954881531346681884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158341) (lf 8265060189303468556360) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 1130533264412213352) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782145159) (lf 810742501865848876) (lf 1153022670817132582) (lf 118209782145159)) (node (lf 417835) (lf 116561923440716) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1130531059349127182) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 891790796242812942) (lf 3293443) (lf 3293443))) (node (node (lf 125906229436549) (lf 139646433460291) (lf 9076734934150581715000) (lf 125906229436549)) (node (lf 9445602264933595545776) (lf 123153624596520) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990819) (lf 138001863180320) (lf 1990819) (lf 1990819)) (node (lf 3473723) (lf 140749300727828) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 101166881374240) (lf 13355901063)) (node (lf 8781442908838841073806) (lf 105563585773596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 918833288352202804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735087) (lf 17181925552) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 13087703092) (lf 1107982276363206692) (lf 14161207443)) (node (lf 105015777091751) (lf 105564659515436) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 9371954907919625748556) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 140754334695542) (lf 16577798329) (lf 16577798329))) (node (node (lf 3825410069) (lf 864790095440904244) (lf 1071957878195994680) (lf 3825410069)) (node (lf 2056347) (lf 810742494416699432) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 138000521658388) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 792724803412082702) (lf 3277077) (lf 3277077))) (node (node (lf 1035927981531652258) (lf 95667712540696) (lf 8781587035567761784900) (lf 1035927981531652258)) (node (lf 97926681115943860034904130) (lf 819749698503360556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 96768030367780) (lf 15638241445) (lf 15638241445)) (node (lf 3162439) (lf 96767089836054) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 828759098526203926) (lf 1335429)) (node (lf 24741897609229) (lf 7084324427007554584600) (lf 8781695128555888640080) (lf 24741897609229)) (node (lf 127008023044231) (lf 8265096202707324796972) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 1130538757407031332) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217674757) (lf 900803493190197272) (lf 1044942872669356064) (lf 42334217674757)) (node (lf 64325255864371) (lf 7379508363183486566428) (lf 64325255864371) (lf 64325255864371)) (node (lf 12322848423588385046542) (lf 9371846809433940754486) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577896691) (lf 1130531062973005892) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 1335420) (lf 8560226089090658467876) (lf 99516339658901)) (node (lf 35737953558553) (lf 109963242962996) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272537) (lf 882790748511567884) (lf 6510272537) (lf 6510272537)) (node (lf 14020088513050138345532) (lf 8560036924712169029644) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990878240020267148) (lf 963880284506996808) (lf 1098992670099800144) (lf 990878240020267148)) (node (lf 1564735) (lf 900819985864507432) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 96767426347030) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309861) (lf 828743699054985236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 8781532967083465801750) (lf 2483200005)) (node (lf 130304812884133) (lf 810731504132325400) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047094345) (lf 7896107279136445759534) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 1071947981182058534) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 89620666974236) (lf 1062977062656868384) (lf 95118293049477)) (node (lf 103916265447573) (lf 8265042150715703230492) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206729) (lf 9371864829330008408128) (lf 15101206729) (lf 15101206729)) (node (lf 134705544077493) (lf 1130538759688732742) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447000599) (lf 112161125400616) (lf 882802295128490022) (lf 47832447000599)) (node (lf 12953526453) (lf 112163071557696) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 747682759824424974) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9408965512754617893054) (lf 1153035863212032012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 963886874261880899) (lf 7674728341350577111096) (lf 1400995)) (node (lf 11806208975238779568160) (lf 1144024264971190312) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 140747891458070) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 8707601874500905631764) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 1044925280483049504) (lf 4764852231)) (node (lf 131403519221931) (lf 7896125281440327368728) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679437) (lf 7896071253637961613364) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 138004279984232) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1450125) (lf 107212853706780) (lf 7674593222366639472676) (lf 1450125)) (node (lf 31339772796967) (lf 12214255656) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 954873080487510088) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 1130538761970434152) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 900827139401121836) (lf 1153030367398641702) (lf 7896026202252887867526)) (node (lf 1548459) (lf 139651667968076) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1130534357884059662) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 1107963581577822222) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682161262724) (lf 6346382606463792283672) (lf 9076843020541638803512) (lf 1026919682161262724)) (node (lf 1153027620096901296) (lf 8264925065921484406828) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852597349) (lf 114359611818016) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 7674728321559367811092) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490135175) (lf 3408255) (lf 127555160834080) (lf 13490135175)) (node (lf 106114751783085) (lf 117658213859356) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 9371900851529957670964) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 1130512370469748792) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004465171) (lf 12885450816) (lf 8707691955289546227748) (lf 29139004465171)) (node (lf 135802102669463) (lf 117659287601196) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667591) (lf 1008922873085821012) (lf 7986667591) (lf 7986667591)) (node (lf 17248886969) (lf 8707538819708075819020) (lf 17248886969) (lf 17248886969))) (node (node (lf 101715094462613) (lf 98966986260532) (lf 891820490170613828) (lf 101715094462613)) (node (lf 4362575917) (lf 954857684640038952) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 891797948303196180) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 1071953477867782158) (lf 3326231) (lf 3326231))) (node (node (lf 31338833174565) (lf 109961363914776) (lf 9076861041537218084932) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 7896071249239915102252) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 882795697320525860) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 1044917583901622294) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1062946279149895702) (lf 1335431)) (node (lf 11068532857727317475340) (lf 7895981166252251250712) (lf 9076861048134287851600) (lf 11068532857727317475340)) (node (lf 8486466154191170060422) (lf 9371909854331165917228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 828753601303609382) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246859) (lf 918841536568459288) (lf 140750642249760) (lf 10537246859)) (node (lf 64325255864357) (lf 810733703155580956) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 8265105215404137693238) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1130538759554515012) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 17046683715) (lf 9076734923155465437220) (lf 117110136316053)) (node (lf 31339638497305) (lf 123157382692916) (lf 31339638497305) (lf 31339638497305)) (node (lf 5704851481) (lf 1044920335097200652) (lf 5704851481) (lf 5704851481)) (node (lf 14093884496544902529086) (lf 936845488912203788) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 35736342732825) (lf 1144024269602144328) (lf 1071984266475061352) (lf 35736342732825)) (node (lf 4228309039) (lf 900825483422728232) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942032) (lf 1130511268676403222) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 1044916484389994516) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1220741) (lf 3244397) (lf 8781587010278994346006) (lf 1220741)) (node (lf 8707655931444491223180) (lf 7379562404179991855128) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 8265096203806836424750) (lf 14027399367) (lf 14027399367)) (node (lf 16040943819) (lf 1107976778201088038) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 864780749122306076) (lf 1071986461069115424) (lf 1171471)) (node (lf 134702591025301) (lf 8265060165114212745244) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 9371900858127027437632) (lf 14430150867) (lf 14430150867)) (node (lf 65428660084791) (lf 1062963871671484496) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10256777044238889312262) (lf 116561319460904) (lf 1062946280223637542) (lf 10256777044238889312262)) (node (lf 516157) (lf 12885917760) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 828747553117241358) (lf 2056413) (lf 2056413)) (node (lf 17248821441) (lf 6051198666989325418510) (lf 17248821441) (lf 17248821441))) (node (node (lf 24741763391493) (lf 116556554731587) (lf 1153029269094957112) (lf 24741763391493)) (node (lf 1441187619047669792) (lf 1144026463994478632) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925351) (lf 91269867290656) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 8560036929110215540756) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1171591) (lf 3449251) (lf 140748494503968) (lf 1171591)) (node (lf 131404458762415) (lf 8265096191712208519192) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 7527172400960118521908) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833036972) (lf 130853695766555) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 114361021612172) (lf 1597480) (lf 828759099465728036) (lf 114361021612172)) (node (lf 30239992635415) (lf 14227767336) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 9371909869724328706120) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310323415) (lf 1130537662727225452) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 18143619768341) (lf 954870334929666092) (lf 9076861025044543668262) (lf 18143619768341)) (node (lf 1564843) (lf 139652204838996) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 1130485979774369812) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 7231862345302922264590) (lf 3178765) (lf 3178765))) (node (node (lf 56628003266567) (lf 7526974227183351070744) (lf 1153055657374416952) (lf 56628003266567)) (node (lf 680003) (lf 7822230229749414133804) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 130852286480416) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 8707754996888236507156) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646745) (lf 3539327) (lf 17181311008) (lf 1646745)) (node (lf 105564995961004) (lf 810733698323644444) (lf 105564995961004) (lf 105564995961004)) (node (lf 8117504253868195217548) (lf 7379562420672666271798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663150) (lf 1130531062167699512) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801155093) (lf 13423370312) (lf 7674728330355460833316) (lf 46732801155093)) (node (lf 135801968320663) (lf 98967723868206) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 137998775836694) (lf 122609976533143) (lf 122609976533143)) (node (lf 135256306679992) (lf 936825693675978764) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 237595) (lf 900825489529700416) (lf 1071964475265761348) (lf 237595)) (node (lf 4094074909) (lf 864786790262095912) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 1130531059751780372) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 1153022669206519822) (lf 3375389) (lf 3375389))) (node (node (lf 1333096278779019300) (lf 123155503644696) (lf 8707800060372300988486) (lf 1333096278779019300)) (node (lf 117111478853765) (lf 7527172396562072010796) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 936838887815544859) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 140747554947094) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 8707601875600417259542) (lf 155655)) (node (lf 11745468587) (lf 900803493189976088) (lf 8781695123058330501190) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 9371846803936382615596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1130531060825522212) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 89620398538776) (lf 1062950674377408544) (lf 11476770955)) (node (lf 16308936883) (lf 1008892084880736284) (lf 16308936883) (lf 16308936883)) (node (lf 5436432455) (lf 864791192335286326) (lf 5436432455) (lf 5436432455)) (node (lf 7315726417) (lf 1130538758749208632) (lf 7315726417) (lf 7315726417))) (node (node (lf 86321931657363) (lf 14228676692) (lf 7674737337554715590692) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 116559910174766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 738675560435449868) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 792723703766220812) (lf 1040507) (lf 1040507))) (node (node (lf 18143888187405) (lf 954868679756505152) (lf 1071965574777389126) (lf 18143888187405)) (node (lf 12953559221) (lf 918833285130780712) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 140754333892628) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 1153051256509267982) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3514795) (lf 8560117995003019984918) (lf 1335443)) (node (lf 130303739125925) (lf 783709906368053272) (lf 9076861061328427384936) (lf 130303739125925)) (node (lf 57729259987013) (lf 7896026214343152943150) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1130512369261789222) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 1008913529116033048) (lf 1107994367903711264) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 7527136358968959959068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 7896107289032050409536) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724904574675183108148) (lf 1130531063107223622) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6641530511650192507012) (lf 107214061027368) (lf 9003074047650059616292) (lf 6641530511650192507012)) (node (lf 106115288719541) (lf 112162400469046) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054145536024) (lf 1130537656284774412) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 141304358953151) (lf 7674674273965792755724) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1297089473536073752) (lf 1008918479804039244) (lf 1099008063262589036) (lf 1297089473536073752)) (node (lf 17114341567) (lf 105561438289960) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 1044920335768289302) (lf 827427) (lf 827427)) (node (lf 3375405) (lf 140747420729364) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 1153051257046138902) (lf 13221601413)) (node (lf 25841409253391) (lf 9371810764144247308312) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638077641) (lf 7084369478396991160372) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 107763951951940) (lf 8389501029) (lf 8389501029))) (node (node (lf 95667109314694) (lf 954852741669879836) (lf 1108016358136594464) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 9371900838335818137628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 9371954901322555981888) (lf 16309182611) (lf 16309182611)) (node (lf 13798732086115580952630) (lf 140751448268880) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118207768879239) (lf 13087244328) (lf 7305739406784581795878) (lf 118207768879239)) (node (lf 516147) (lf 123158724870216) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 936833944174329870) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 747675606019473422) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044026257412) (lf 123156242071648) (lf 8560226100085774745656) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 1008923970718318632) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925315) (lf 138001057775648) (lf 1925315) (lf 1925315)) (node (lf 3277113) (lf 1062946279015677972) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 1071947978161569824) (lf 11208351879)) (node (lf 131404458745999) (lf 95667980976156) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 7822338320538517733428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735143) (lf 135251742646390) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 11677491246) (lf 1062946280089419812) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 95669054717996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 954875279510765644) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896633) (lf 1130538762775740532) (lf 16577896633) (lf 16577896633))) (node (node (lf 3825410071) (lf 1144008874291871788) (lf 936849889374634040) (lf 3825410071)) (node (lf 2056371) (lf 139653010145376) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 747682760227078164) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 9002749776382260445198) (lf 3244303) (lf 3244303))) (node (node (lf 100617059360903) (lf 9371648634557661675544) (lf 1153030369411907652) (lf 100617059360903)) (node (lf 1613893) (lf 7379517379178834346028) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 17181925408) (lf 15906709733) (lf 15906709733)) (node (lf 3260741) (lf 8707908119275567382548) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 792724803948953622) (lf 1106053)) (node (lf 15772016811) (lf 1008889885857480728) (lf 1153051260267364422) (lf 15772016811)) (node (lf 5839069255) (lf 918828890305691692) (lf 5839069255) (lf 5839069255)) (node (lf 6912794663) (lf 1130534359360454692) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 819744752580083736) (lf 140749836845088) (lf 1155085)) (node (lf 8929043885775664726162) (lf 774704906136551452) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5033746447) (lf 7896107283534492270646) (lf 5033746447) (lf 5033746447)) (node (lf 202317522337872) (lf 936856485035114564) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 117108525670547) (lf 15033720928) (lf 9002902910864219226148) (lf 117108525670547)) (node (lf 31339772813353) (lf 139649654702126) (lf 31339772813353) (lf 31339772813353)) (node (lf 5839167561) (lf 96767426265100) (lf 5839167561) (lf 5839167561)) (node (lf 14020088513050675347548) (lf 8781388846397831544844) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 85837127663781805736280076) (lf 1144019866924638272) (lf 1044949474571255888) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 98964368425000) (lf 12685058205) (lf 12685058205)) (node (lf 6510223393) (lf 1130493676490096662) (lf 6510223393) (lf 6510223393)) (node (lf 3178789) (lf 738671705165398036) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 7305793441184017317910) (lf 1409392645)) (node (lf 130304812916909) (lf 7379508360984463310872) (lf 1153052362329145452) (lf 130304812916909)) (node (lf 5436416069) (lf 8265006131814288850990) (lf 5436416069) (lf 5436416069)) (node (lf 15638241481) (lf 1130531060959739942) (lf 15638241481) (lf 15638241481))) (node (node (lf 11611119757) (lf 10940022812) (lf 1071971067906097184) (lf 11611119757)) (node (lf 99517816152213) (lf 864776898684125212) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 7896125303430559924288) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547861) (lf 1130534361642156102) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957683957892) (lf 109962102112296) (lf 1153052357497307172) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 12214829110) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 137998239006734) (lf 761883) (lf 761883)) (node (lf 9445881521099734106302) (lf 8560226075896518934540) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 417827) (lf 1144026466477916236) (lf 140753461706862) (lf 417827)) (node (lf 1144019871287656622) (lf 963880277192015912) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 942147) (lf 1130534358420930582) (lf 942147) (lf 942147)) (node (lf 3522861) (lf 7305649324896429572116) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3342709) (lf 828752495148040224) (lf 1105927)) (node (lf 11142328850567594852366) (lf 900803496679899160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 8264961099116549947444) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 114361021718608) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1450127) (lf 1008895937198424092) (lf 140753998102560) (lf 1450127)) (node (lf 9002857884217955877012) (lf 11543085096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433477) (lf 918844283468480584) (lf 7852433477) (lf 7852433477)) (node (lf 17114783975) (lf 1071984265065775208) (lf 17114783975) (lf 17114783975))) (node (node (lf 819738705199775878) (lf 819749701120606252) (lf 7674728331454972461094) (lf 819738705199775878)) (node (lf 94905178124558540946620442) (lf 117661435084876) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 1062934733740933134) (lf 2056395) (lf 2056395)) (node (lf 3318163) (lf 936826793187606542) (lf 3318163) (lf 3318163))) (node (node (lf 810742502000967812) (lf 139651063988348) (lf 1153035866164822072) (lf 810742502000967812)) (node (lf 1153027620231151800) (lf 1144037459110920232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 108856349032475) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 7231952420594004721684) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 107763951239200) (lf 13356032135)) (node (lf 8781505959783715651726) (lf 109961632350236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 7896161325630509187124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909359) (lf 882806692436803640) (lf 909359) (lf 909359))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 140749300858916) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 109962706092076) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151175) (lf 1144026463994871884) (lf 5839151175) (lf 5839151175)) (node (lf 17248985321) (lf 6051171644292049518604) (lf 17248985321) (lf 17248985321))) (node (node (lf 3825475609) (lf 954862087988478004) (lf 1098979475960266808) (lf 3825475609)) (node (lf 9224227824150015983770) (lf 864785690750451752) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 1130504671472320532) (lf 15101304989) (lf 15101304989)) (node (lf 3326229) (lf 882802293517877262) (lf 3326229) (lf 3326229))) (node (node (lf 1035923583015338118) (lf 98966247473176) (lf 1153035866970128452) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 7379562415175108132908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 138000521789476) (lf 16443613413) (lf 16443613413)) (node (lf 3211591) (lf 828744798566613014) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 891809493309505558) (lf 1597573)) (node (lf 59926403915789) (lf 7379472332187444281368) (lf 1153049061915164752) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 954857687324721196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 140754334023716) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 900827138058944536) (lf 1062957271447273504) (lf 42334217805837)) (node (lf 64324987412517) (lf 7822230220953321111580) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920488879407054862) (lf 8265060179407863906358) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662515) (lf 1130533261996294212) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525703317) (lf 1015875) (lf 8707800041680603316260) (lf 117108525703317)) (node (lf 31339772715033) (lf 112162266251316) (lf 31339772715033) (lf 31339772715033)) (node (lf 5839069209) (lf 891797947766325260) (lf 5839069209) (lf 5839069209)) (node (lf 114852565098911132447113276) (lf 828759097855115276) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282651873428) (lf 109959484866627) (lf 1107999869354557520) (lf 990895282651873428)) (node (lf 4362592311) (lf 918834384642424872) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 138000521674774) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326245) (lf 882786895388737556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3260777) (lf 7674737329858134196246) (lf 4630683653)) (node (lf 130303739076749) (lf 7379517368183718068248) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 9371846805035894243374) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1130534359494672422) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 774708756574732316) (lf 1071984262045827104) (lf 112710479093893)) (node (lf 134702859493557) (lf 900805695703154716) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159329734856) (lf 7896161332227578953792) (lf 123159329734856) (lf 123159329734856)) (node (lf 1103514964915290292) (lf 140754334302278) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10256777027746147745798) (lf 112163272884264) (lf 891809494383247398) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 116561118134336) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 1130494775464869902) (lf 1827037) (lf 1827037)) (node (lf 17249067233) (lf 8781713105571002810380) (lf 17249067233) (lf 17249067233))) (node (node (lf 1466531) (lf 963886881576763476) (lf 8560172056890246201400) (lf 1466531)) (node (lf 1441187619047702584) (lf 954875276826345512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 140754333909014) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 8781388850795878055956) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3277175) (lf 1062939679260966944) (lf 2617434119)) (node (lf 105015240155303) (lf 918817895189413912) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388921869) (lf 8265006135112823734324) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307833233612) (lf 129754184122395) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1712269) (lf 1144000075715338268) (lf 8707610890496253411364) (lf 1712269)) (node (lf 31339772698647) (lf 12885426216) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 9371900862525073948744) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 140754334580840) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870386017198214) (lf 918828892922937388) (lf 8560226090190170095654) (lf 963870386017198214)) (node (lf 1548443) (lf 117661971955796) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1107970730014720014) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 6125057700878335901710) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 6641530511643681980440) (lf 9076861034940148318264) (lf 1368103)) (node (lf 565315) (lf 7084360466799689891884) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 127553751547936) (lf 7047258181) (lf 7047258181)) (node (lf 3440961) (lf 8560172037099036901396) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1253509) (lf 3441023) (lf 129754184122400) (lf 1253509)) (node (lf 11879702701) (lf 123155772080156) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 8265105214304626065460) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017663206) (lf 936849887965347896) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46731190509587) (lf 13087801408) (lf 8781478931584518651940) (lf 46731190509587)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839052823) (lf 9371954912317672259668) (lf 5839052823) (lf 5839052823)) (node (lf 140753999134952) (lf 96766418747404) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12416393367) (lf 1144013272338382900) (lf 936856486444400708) (lf 12416393367)) (node (lf 4362575901) (lf 963864884028997672) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1130512368053829652) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 1107982274886811662) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241189) (lf 112160387203096) (lf 1153051260133146692) (lf 57727112241189)) (node (lf 117111747322053) (lf 8265006130714777223212) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 1130511269615927332) (lf 16443547813) (lf 16443547813)) (node (lf 3342663) (lf 1062931982679539734) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1071953478404653078) (lf 1597575)) (node (lf 11068532865973856059404) (lf 8264916047727113371672) (lf 1153051260938453072) (lf 11068532865973856059404)) (node (lf 1035945575395639430) (lf 1008900882853265452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1130504672680280102) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988683) (lf 954852741401444376) (lf 936857579513495584) (lf 11610988683)) (node (lf 64325255864341) (lf 7379517370382741323804) (lf 64325255864341) (lf 64325255864341)) (node (lf 663629) (lf 9371909859828724056118) (lf 663629) (lf 663629)) (node (lf 68727329415221) (lf 140754334285892) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516339626117) (lf 17047249022) (lf 1153035864822644772) (lf 99516339626117)) (node (lf 35737953443865) (lf 12080611380) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510157849) (lf 1130531059214909452) (lf 6510157849) (lf 6510157849)) (node (lf 14093884496544902398014) (lf 1044931879969292300) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 53328528777241) (lf 954875276826345539) (lf 1099005864239333480) (lf 53328528777241)) (node (lf 8523341879) (lf 918839882200645672) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668560) (lf 891797948437413910) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309863) (lf 1062930883167911956) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3285391) (lf 9076734915458884042774) (lf 1351813)) (node (lf 8707709976289488486540) (lf 7822284261949826400280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012103) (lf 963865986091106350) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023324234301610) (lf 1130538757541249062) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154239495) (lf 900805692213452828) (lf 1099008059235991584) (lf 3154239495)) (node (lf 103915996881045) (lf 918820094212669468) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 8265105220901695832128) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 1130533262801600592) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777044238822162438) (lf 117658683621416) (lf 1071953479478394918) (lf 10256777044238822162438)) (node (lf 499763) (lf 139650862661696) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 1130504671069667342) (lf 1810587) (lf 1810587)) (node (lf 141304291655872) (lf 6051207674188580175886) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 29139809902597) (lf 1144030864524427348) (lf 8560181064089500958776) (lf 29139809902597)) (node (lf 1441187618913452064) (lf 963886874261880872) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990887) (lf 137999849668640) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 828759098391986196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3187075) (lf 96768163627040) (lf 1237127)) (node (lf 131403519221903) (lf 9371900836136794882072) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 7822320306140008218676) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 130853696135278) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 11544059948) (lf 882802294994272292) (lf 1204243)) (node (lf 65424633258023) (lf 14362001448) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 1008916276016054344) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310192311) (lf 140754334613612) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31337759301653) (lf 1008900885470511148) (lf 1153051258119880742) (lf 31337759301653)) (node (lf 1564827) (lf 123159664394326) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 85222083526676) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 7305649321597894688782) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952419553314) (lf 7822122132363240767512) (lf 7674737355146901635140) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 7896017206044386557996) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 138004682096672) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 8560226080294565445652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109961364422788) (lf 734172511369134104) (lf 882806686598234144) (lf 109961364422788)) (node (lf 1466419) (lf 864776894657396764) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 7527136373262611120182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017630382) (lf 1130533261190987832) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 29139004465157) (lf 13690830915) (lf 8560172045895129923620) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 100067235512366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1130481581190922252) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999036600) (lf 1062926485121400844) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1286299) (lf 918839888039215168) (lf 140750643134532) (lf 1286299)) (node (lf 8389107765) (lf 1008901980485435432) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 1130533258775068692) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 8781532962685419290638) (lf 3391773) (lf 3391773))) (node (node (lf 1400875) (lf 10201563160) (lf 8781587036667273412678) (lf 1400875)) (node (lf 125907571875973) (lf 7822320301741961707564) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 936838892849070116) (lf 7986815079) (lf 7986815079)) (node (lf 3490125) (lf 792723704437309462) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p40501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a78ecf1f1e3a1a1479046618ad6166232ec6610b6a19729d1c56d09094e8643587ad908e1eb23d7c7df0f5d4e7e300862aa73b447c371911aa7371b8c88f53998dc613929cbc21717b9136626c8552a72b0ea417f539381ca054292dc5f108f219828e5d1c723961a048e4424f849e1c1c92d53918be24a7a0e1c1a90062085c0e1538f81ca04b29c6c66b235d4e2e8c891930d02463a9a9c34f26a6218a9c4c10f26f94e1e39e859e88df0e9423753858e7e1bda2d0c3df0ad615b4205459f8b4214dc2cf538390fa1f3e1a787df0f9d4e06173937f90ee1efe42e87bea6fb15cc1df419982fe06629bdc4bf0d354de63f7884990c221229bbc2ad024d1c963928676a6eb06d4104802aa6e70b640f15371874a0f2a9b7c2450cf54db600e85cea6d70f6402d8410a6d31e4c425c83f10954d9e141836ea6cb0d5c1b48238a6c7012c0945361836618742e7535f8c3a01840f7535d80ba03729adc67f10654d661038268a6af3a1414d8d82a4ab1c1492a53558082102234cc5cf0e161a642a9535390e61f229a8c1a9255e071a9a7c399076d4d361bc8710a697156c38743f187ae0fc29a4c85f0fd94d1e826907503ee417a9a2c53f0aa211f29a1c2d917294d060d481c28e231c14388470f8e0a1c3a99fc70506fe1c4299ec3d70bae10c41f8533b82d6134452e53398536176401a81c4a66f175c219862aa66b0c843cc885f0f854cce072812888cf112c2ac8466a66315c41fb847ca65f1c242c486df0e614c2e1cc930aa65b0e0c3278714a65716441dd9327904a209c3ed452d8b0e4c9a237c20704ea09ba234c4690a5a11ba994c5650c924952993c7090e760e9c399532582fa134c0c64131894a19ac910412b8256004c09853238016000c22f809887ab06c401f85f7057607521e9c3d506a20f4a3a3c04b08091d1600687470e894c7e036931ea6431644390924f10414bb613a928a8ef721743bd400980120004976531f87c213fc30f841ea63b0eb439a531b8bda18c298cc5d9038520de0d98836a62f06cc31181ee906f0bc40f847c787561cba26dc4d709b6154a3a5c1b30c2e07ba3a1c7c30f8e1d0c3a58851106e4c5636285a50c554c4e2b88480a6231acc37e530f87c210ec30a841ca61b0a0c180530b86f20eea984c7910f894c1e0108150a60b217c419480f8e96203c292476b800e00043b58320a5d305fc974530381ca055239ac7090e694c0641f87c6a5ff06cc0f552fd87be06c4026802aa5f712f42a9476b820a1dac3e244778be211dc20552f9a5f218aa953c00700024a9a3b5c8610ed51d3e3a7884c9aa735546a98552a5f31e4441a52f78bf2013420352f5903e1fa2953c105254e14923c8c8610f214bce21d92f18c2a4b923cbc0e706dd1d463a88796a5df204c081876f8ea21dba12bc1830119094e12b825306dd4bb629292a907e54bae41f880ea5d3154c1ac819aa5cf0f8420c52e587c2106a971c61b0c4609aa96fc3e125bd0ac615885f70d2e1ada92ec021029d201e92e8806a5c318dc33b52df8c46106a96ec62103e14b6e075814ea5b303940a752d78d02461a96ac4af0b314b4e1c88196a5a30484087802aa59f042c08d802a832f15cc0cb52cd8ae2138a965c3e1083d4b2695a8590a58f0f84311841ea56705fc95941f38366188c0f952c587160f42961c56d095e11f2960c7e50ec321543b052b182fe4ac2401c87310054afe3f3876d907e1db241ec85510794af62b6847ca54f4a9c3b552bb90c21f8a95cc62303e14ade3bf88228f53219c3d452b5a4a2208a959c57525630e2c0cc52af8fd2207c3ca52ad87124a12955c52525531f8c953c86110151e162ba8784a48f16c492387e08e5f1c2439752a5801200042eb83f10c564a8e3f1886110694a860dd90e4a53f18dc32c487190e21a3294ec7b710ba21a294dc6190ced4a66103826aa52f16fc2e28676a52b16cc2da8676a5271d5c4364865811e1904942475390ca192c3a988430d214a46335928d0d1e21c6438887310810496092840109d52116939864b10d61a343aac755108949ce1c09272a51f493c431528d8e0e160c335871aa5170e241e552898666492219fc33f05cd4a1e0da81b706dd4a16103823ea48b1c1c3359244a5071e6442f87e0a4c31c149305281a4d20ee293fc7d50eff219c3bf47a5a4d20eda102c7430f4a081293ec37906ea30123dac8670f6949ee1f183e50aa5494e9298690a4f303c434e84e4a4ef0f8430d806d083549d6325821ea4e715a43258714a4e30a0c936526f86f20ddc55b526d840e0e341b7526b82fa15a40c65269a4a21f52933ca6f13ea2c54932c38f022a0efa931c199032a0e3c09652618ad21c4a92fc5f5081119fe42f87988cfb19f42de867e8fbb21f41db87598eb21f72415c743105616c292dd25b0e4149764238878a4b721e43d9c8470f651ec643987b0a4b303940155257897a139292ac68d0e2a494e421925190ce2192927c87310e14936047823ea4970d4c180475b90e221e43ad875510c6201c38a852d092d49261c383caa48f217c41552458736160c39092438776490643888730fa51e160bf80b9072206623abc7570f0948fe252923d8af616420cbc17f022e065a1dfc17f032d0ef61df833d077948ee0be855d06ee06840c652398cde1a3a91bc44d08f548d618a83970779) (ReplayFast.packedGroup 6 0x4fac3f6885f101214942699452a737162498e415fa20e4e7486a815f09d643cc0fc842d1f624e6c88d82cd053e01f45c2539b89d610b40fc941b273644729ced10709d643cc2168fb10c020f640d98061273a401407084f7278a104488e87f30c4250329cec061220e057c275842d1f624b7488e84f527d61fb442f88090a4a132426984d1223643f42fa83df008201f4204415fa1e63ec4275860128be43540fc939d200a13dc0af539d89d610b4879945f21aa07e4a0d911d287e217c419944d273950fe0d584eb0c020f643cc87ed03c650fc208545f89d610b47d8860107b206cc030945f223a1884a32900509ee10443f9940d907e1dcca06813aa8cb3ec4a2f911d28c7018496e5461806e4cdc95193caa8bf13ac21684f527d61fbc3f6886110be1d7c40485250992134c268911b21fa17d41ef80410816115482990e301aa033c7858f61005e061c0418098a64315f4990545d83f24dcc9add35b0c554b760d982fd25b94f161ec93c4a8b704f43ba87d10cd6216c361545183660bcc31081eca7f706cc9fd53cb87ae175c9e54e0389ea2eba1dad27f07691dae1ec945089b7380c6ff84c90ed60a7c26d911a846308c492d44dd80de4b1a26cc4dd09b14c562ff9314a8b30f5c1f954578356078aa0ec1ab0c065072a2ac6030356078c3d087d1262b20ec42d9314a89f06cca275453a2361bc488f545189ee1042a27c2f1257151362ea939ea7f718849fd47258c6e1c9209dc0e102c204eaa21c179288513fe1f0806d09fe1072a25c05702bd4f562b884e4a22b1854a2444eba7aa445430a84eb084251261f080630835511e3088630a7ab441c2758421222a109487e85eb21c6033c7b086310c224f52a22c5eb0c611d9642f8764a88700f403f53f5841a09a23e4c8730f920d3a275c4eb00c64fd2a1ec0e102c2134401b8104a7eb445427593f52879510609a8410a87b441c1ec804f21e6017c030900521aa0b5c3078167287950fe27682d302a54ff62f393fca877171433d53c589f60b6c9e2543987ae4f22275d11509d64ffe1f08615087e106a9f4c1b325714f9e36c8304932b05cc03f44eba22a4fd488389950c5a4f9c86a93e921e5139e273853909d54f9e0d981ef27ce438a9e4c4d1006e1494405881110c2207c3f1885907e616943624995a20e4f244ca90f32876435403f803d1f6205b4a1c86e527fe4472a0dc05b283550ee88381b30c2e07c403f82fd008200f488e90fd1f6213d4268816d1496293425e84e30a6e14024cad0f3132a43549f4d3e927ff183c02d84f505b24ffc9f5499587b206cc30b81f103de0b4c17e81410292447430584f527fe104402a8f6100fa265403b80c300554ffe3fa881f10b21b1434993fea79343cc88383d9200a01640b384f72792435430782d728754f26a1f9107200a4f2427b90f302ce18b40d981f1286a27eaa1fc07d279150de07084d1027614943ba87d110254f2680290f327924014883943721aa43cc16b860f00b20f64a1ec4f7287710443f9883f0ee604f2a1ccfb121e6446c166829f145d50de30b81b303e2441ca1a900509ee2d12a1ac6d90a0d50ce7d8943182d6414aa17c16520a54f4e27684f527a60552081c03301c213440c38102801701541ec84f7082204dc3f8800b10aa1d9c060542d87be1022a15c16f20a550a69ee8410a84f15cc0ca54258b6a19eaa11c5490a861402a10c36304d1507e1aa82688ee300dc26880e107e604ec2d3c7e110be1dc22d1c5a70b46507616b81e2a81f0f7c023940ea80b1fd4a0286c4855b0ad4156836ea8374fac9ee937383564dca9fbc2d905ae4fdc88e54198fc61344430880b0a51491e31a9246a82f1fa4a0286c2a82b09643a554138b82170c015541187b20b849e093f127bb4f743fa540f88f2101aa06c2d303e1502e36485cea81310dc318540789da107aa02c81f10b1500e0d981f08e9f1d3c3f4485190be2142a00c6d9083d4ffe88d86ef223d4dce3069372a7fb18dc32d53fb85e607c29fcc6370cf54c0e0ba9302a7ef13fc80253f58dea447a363c20f06dd1b0e36385a90d854fce0d5860d05c2078a9f3d3e704b244642488f60a7e306ac30781e2a7df185c41b53ed848a031a9f4d3e922394fae1ec860b09ea10429f4c6e9223d4f9e12d874aa7cb438c12d81eea7c70b84375911ca66b4cd49dd53e1a5761fba9efc2bd02594f7640f879ea7b7150c23d53d98ba618aa9ebd34910654f562489118a7a70bd488e53d18356180c2d8535587ae178426783f28a130f8421c93548a0f141c2a08508a79f01bc96f53cd897a141234ac6950bea173a9e5c4d107e54f169e093c502754f260b19052a4bf0f7c92f53c785c24eea09bc3d9082204dc9e2d3af0fe54f0e27b8a4ca783182c27d8410a77f017c03f43078c3e018c20e4305860a0d6c18353bd80a204da99cc1a926714eee0d593b2a7731c64122867ca76f004c007814ea76b003c0a853b38c06015c0f1441787c2105a0afc1ab01c2057c16b81e302764ec63ce93af907e1dca168c06908350b36168835305994eb62b593ab8b0a166295cc06f25714ea608b857309c94e9e257866097af4e9462c838317ad4e961bc837306ea2f8a0abc53d0a6e0eac398415382ae006c0a947c78da61f1a7c4c1b1008a073a790cf211f2a059c7c44f2182da05847f74f1f81ca)) (q (ReplayFast.packedGroup 6 0xeac99741f380de07ca12cc3df25ed07c61ef842d27e2078c3d085d10fa2102440984c90a51015602a805b1ead057e23a8406811b0d8c1ae830080170234883800b00aa20ba046c08d03e2057ca2793d882bf438c0af80cf1ec1057e0f890d504b210e487e8421011a056c02f805328623ec40af82d325b1096604681f100be50ac87994432865023604681f100be4b7c04682590cca43ca12cc1f1011a017c27590d50c0607e420f874321aa02341f081f100be10649fb84eb03f209640f881731f6202341f0805f0832050c20d85b30b8613f40208509080e00ac22784da8e87435404683e103e2017c20c93f709d607e420d85b309da4c7c88e937328aa1e843cc84330fa2217c87e881310b61f0c28486c30646132438c83b10a46447c2c5873e8ccb07c40bb805f1bfe13ac03f9443008200ec7d890fd1e1613448298433030e292ca1389da883f01fc020803d21fa3ec41f9c43328c1096687e84330ee502361f990d50c4619940f8805f07c200f40d980e500564c7c20f84fd04b237fc3a181ef21c6083498e80d504f2023429d85990e7e447a3a1c1b303e2017c9f2466587e6435431184eb087243f421083e103e2017c7d884d1222e1f8c430880b26090fce27586030cca10e487e85d7084207c43b9931f223a20ec01e80e502be401427680090992133c096911b05220af487981f90e860c820afc1f1263e44743b984eb0c0606ac2eb945d21e6438c06780d51ec23c2c019900509da0fcc3f4881f0f3e21640f286c3048a092438c815e87e707c4072803d09d6175c1eb83f2a00b07c402f9392907713ac30181ab0cca10e487e84211f62445c3f4881f0f3e20ec0f28053105d20ee1f081f100be199421c90fd08420f5c98f911d09d6180c7d893c909da107c30d9119049220be41d8f6083c7180c0d5935b03c51996169866527d24352332c421087243f43b986651f620b4c0f886bd80be4b62332c1f1263e4474210843921fa13ac2eb83d707c2017c26891170fd21f8c40f8861105e202c29284ed0d7a107c9e8861b0cca446241dc0cf21c51dce275860303e205cc0bb8fb121e607e4a3041f1a00a20ec0f84259a1c6090e03081b304b207ba0f8c773279607c211ec23d06aa090a3b9d0050ee620ee0288f6103e206cc0308059220e188c41d81ee8ee74014a17900503e237f488e84f90366002c95c82d300c2188c0f78245278a3d8487180d51e16020c09e80c10ee620fc3b453c583e220ee12c90e28eeb10e497241f1a00a50bc9e2900521aa015c2758603035620ec88e84f9027a1dcc3ba883f0fa21e7442d81e503e21b0a9e2d00521aa0b8488e883ba78a20ea9d9d355255214a21f9c3f326aa13249ef911aa763018c965413b80ae06ac09d93b127654eee30f92e49077401486a8057001613ac879883b03f20b5c21093bb0f3a20fc3b98167027a0f849e9483ba00a002c1f084eb21e6059c9e590d50356180c0fc82d727661e843e8881310764cdc31590fd0ba210e428484c90a4a4f4e27684f9060e44729e5d0e30366002c311806303de096c88c92b905a6401487981672796447427c945aa79706cc005862300c64ae41f09400a60b501c2925117806e4f2a3f8c0630ecf186c97245d38bfe4d6c9e341eb8c6e195a005c00b28664f8c80284eb0016056c6ff803d01ca07ac2e885d50ba6175c88d911721fa137c1ef8129081611dc23c926283d74f8c80280e500be438c2759107085a07ac005815b0c020f6407181f921e6035406793d31e163d8420880830fea1fc440f885510b21d9c060911f03b207c437586c32239038e30080e3260a4e7a9f1d42f001549c62f8940e8fdb06ac30083d9273e20cc42f87990fda51040f14e01875249c20f5d0d5001638047d893e300c2056ca1781eb20094f8e00593d9a85643ca9dec61d0ced4b76148812c9c0350c40054dfd80c24fea506c7d10f4107c612287190ce2057e33e91188017057c27591070c020f64216800b02f205cc879900509ee10443fa881f0f3e07c486a823183f250720f8c061036613ac883860107b210b40af800b02e6401427b84110fe620fc3b982310c4207c4169813c846313ac883842d02be002c0b9900509ee18041ec84110fe620fc3b9817921e6447416d813c8017002c2759107085a18041ec8231141a401427b84110fe620fc3b9813d27c6447a506c23109d6441c216815f007a18041ec805f01ca4f4c20887ed10be202429284c9025a0cac96c448f8a721402118c00b09d6441c216860107b243cc0fc8231200a13dca14941c846343cc88384eb085a002c0fc815f007a18046ff805f01ca438c071885f10664cdca2693d921fa446c88b83df0462137c23b92632665038e0d583d90f321fb40f1841105a613b40aa400ba1aa01842759107085a057c7008dfd00160c2c9fd911d09ea4fac3f687f310be20fc40487730a4a149c2ab81eb200a141c50690e303fa033c3d18f6120a6211c2c693bd1032038c247853483d70bc496c400b80c206cc2759107085a057c30083d925ba401427b84110fe620fc3b990e3019e3d840058245027a0b4c0f552dd80c200f427586271bfe0394871807f25ba112437e80d507be17d426f9333081615d4931543f889e1202a06c2e906dd4e760c3809882bf441c0af8fb1273a44749e2c6eb223d4e76275842d09ea) (q (ReplayFast.packedGroup 6 0x448e24692cb0c36448a9adc5d703c54cf695d8835266d4ce624692cb0c36440a997c11101dd4cb62ea862aa1e700cc87953298916002a802c5e128b11db65a281351649040e994876d1e7e40140818f4524c23d7c0b293c31e7d4ca60819261200a1db4005848b200641440b289f4a633068c5a3530580824bb62f58406a57f122c86951098c06183c88452b985060b2266cc38b077d040e93081031ebe1db479f84f7257240140058f450b1e33642cf88671e194ae6930900502b61db400581031e7e4bb47b1500b89ea402a665c41117631fcc975852682074984081800b01aa122c8704ab5851203ba54ac6f309c9215654a90dc82072ad43b6800b10aa040c7778f5d1e7e4ae47af805909ee2ec47b1800b10aa3d74777845f19963d14982858f0bce4e8c66c4bb18066180487993e108212186271854908f9040e0058103223e2ad442a848b20a2443443088670b3d1d962a18598834f01845254103a4c2002c55a815b0eda4c64081803d0916014487d91091e1241449318bb1006643cc04187e10fca1d943b0878b0182026c0d3824504260ec413e90e08207002c3b68ab524c24c6424590fb22123c248288faf006643cc95f8102a64b13dc27c9110a633122c80152f785ae07e45ca50fd8bae20c2430c58f168d2156430806310aa43f255ac76d156a401400592f71ec617ac982d11f1ebe002ca238f0ca5ef3cfc0ad92b925db3d7c02c84f70c0210443f992eb0a4e163c7a252b99e7e018c18388571ed23d5c17084f9191e0cc41824ab5956a17ac005911f288e4432939c407080a17d42724ab5a4c24014005927302f22ad47b0848b14de49d67849051030e3eba55ac00b200a01042458f0924c62ad45d881950aea333255acf0920a2498c7d78187156949ce005926124e6018406e8a4b221949ce020876d02f6497c0059261200a122c801910921e2434c887805105ae07e42ea81e2a4c7163c828510d891a122c886525f89be497a930c06325cd447e0318854a23b185c318511b8916442288cc44f04ad1e7e6fc8dfb0aa51d363a6879ea22f117c1f851078bce18c287fc05f02a11db63b6801300be054403b876ca1fb10d421790fe8edb017c973876d001601fc0bb8f5b091643c2871d24b07991db6005876d21c543ce22f933ca1c7017c9738f4521ab122c8284bb188aa117c23090fb221617c4203485d87520c023b6c05f25ce1db442e48678c2218c439b929490bb4354005476d80be4b9c03f817310ba002c06a876d1762167c7b086ef0e6e219c7868f05a52a511a433c30b059a3ebc7848867221d2ec65d88f0d0916511c79e85eb0bd2163c7ae84e709a2334a5d8cf5f1f5e3c24246858f030e443455a94470f4217a466984d3221d1db6973800b0eda292c782476d80162ec43b6848b1eae3d8c7778f3d03f2061c871476d97621db43d081950aea10142458f571ec63cf47ae860f03f20fca5d8d0d322123ebc78481f90b1e061c5d890e39ec22a0242ec00b10ba21842f594471e094356870848b1eb1414e04e802aa00b128c0054fb38e7a0f4a7d8c56f071e06627d4c7370b3d3d862b781949e0b3c14786c48b09123d92785c85d00153c167af848d221937fe2a084e4952b43940fc90d09497096c439c61d03dd219e0c3829f15292186217842921f51db62c7885d17622ad43b681f91f66061c786476d9f52061c782400d8eda003242fc6ef07a5217621a84292211215e311841c90ab185420e41f180b607c23b8c1610ee1211e2ae93248eb71c143ad484582c250da09bc059026d20fe3829328907705fc93148378e0a2112418c60328b9040e0b58102905f0e0c93a415f87be057a416c42d2899168e02b85a28d2b0f7c34a482780b65042412c3d92781207e0739376903b06a498c481b8e0a4cb2233c49d08cd04962b88124831b05f40c647178e0a1c5a0e0c1a90381071e0d481c6838b06a40e2418f82fa063a0c8c17d0321062e0be818a87db0f5c1f643ef87ae0fba1fac3d707e907960d581e488230f6420841e1835607820efc1ab03bd1c76383871c8e471c1c391471f8e0e1c7a38dc7070e35206638292728e271c1438947158e0a1c52390c7070e411f7e21991168f0f1f7c3c347cd904e1f3240bc82710491ffe41387fe8e9b207c3a64811903e20423fac81f0fe91ff642387fc8f47211c3d147b790ba1eda3e5c8670f951d2643387488ff7219c3fd47e390e61f8a3dec8730f79205641f88568f1b20fc3c6478b90aa1e2a3afc8610ebd1d0642f87408b6320c42d84813905a16c229ac81d0a691fa640c85348fc7205429a47cd903614d23e5c8170a690d3e3e6834e8e931f2c1a7400d8e9200323a0c74100191d363a6800c8fa3171432c47a182fe509a3ccc05b27e10c1e1f0830685a30f84168477383664d7a2efc70b26f5070e2ef81c28e8f07ec99c474387be1d1a399c3a525d911de1ef84768e6301ac41b472d8c2e4c6a077c18101dd1a6e385869a8ccb1c24396463f8e121cc227fc7090e6507be0d981ee83db06cc0f6445387c6114a0c9c17f032506560bf8194833705fc0cd41d5836207520e8c1b103a1074e0d881d2880b0f7c202440b87be102a275c70d0c7d10761f0841c851f06dc14741cf8362073a26dc38524c1101e1ef840688070f7c201441f8c3e13fa20dc06b27dd106603394148813) (ReplayFast.packedGroup 6 0x4f66276815890e7019c43953d38c0618aa9e8c7c90f4e087a9b7d36f03c14f2e2df943aa79301140e953c58bee07429e1c5eb28114c962fc9324a61301249844f0d8bca3c329e0c1ef1c02500a9d1c0490bee0b140ea5383808e101227ec4fd25954dee2fc804d08154ce607282b902594ca615d81d4a64b0134a165323a6921da292fc04b24bd057e023815e886f17ac21b53098bda4c0e15c81d4a5df0a7497752f980da4bc297bc5e507e110ee30a843aa5df178c0e251178bca445a96ec44d09d54b061418302a57f4c2419052758c120782931c30505ae2e5221dc43b05a148b630a86309f0b01ac7c24437886e101a913c22306dd48762108630a41b018403f51f5806e0a6c0e251d780ae0b5ca2b51a98bee0752884c039084e44240e2515d85060ea4181512d8a6e1412894c5b325c9448e1c69284a23702cc23f5111828603ba887c05f02ee01fa886c03f00c23e120d2c1a5235144263c88835273d43ee2a08598a1ef00e42f290c105361fae3f587510389430626894589fd70a6c3a3930906493ebe27b842908213e1630b85ed1ecf500c0f781d51c02074a7b2c5f903a93ce61c483cb108b0d7411f478da7061c72242c5f903a5069606d80cf1f0a48747b38f651fd6033c7c280db01aa48748608f3902d6061c2c7848b241a121442287630f1a0692422cf651fd6035479c802f019e3e1404190c1030e036c90e8faf108a02648fa84550082096498284052252489c3d081f71501436611581d2a1ab13dc09b50d382c241163b484f7101f203c3f9500b807e073a801c7470bb24be27d7d0031f5d402601b83d701c20034a1e5003884210d42149227222a48327b2c0cf1f0a00f47b2904502e6400c90680db09164872801c05f01b6121403f50018f220712242d21d019e3e142108439087e489c2428f669ecb3d947d7c0db24393d967b29227019e3e14245920d1ed3018c9ff4f65819e3e1421a8f65091648327b2c499019e3e147b28f67a2ba069c246922c9ecb018c7b2843909093d960eb81332886475c18292f69ec704547afc38f1ebb15d41df4485a43a47d424291a90bae180c3158835257643cc06a8f389e1b00e4a2c81c509924b72242c1f703f246a489491d7007e43049d18feb0572035406781cf1e723e1410980330106117c87992c1013511fe23f853b090921ce13288728ed713dc805476980b21daa060c69326aa1b1440a87e680ab03043b48f5f00aa002c78681a71eb10cb619683ca9eb713dc8004f578d0a43a279fc283058d3cf631081ee9e1f083c2e74f0981de00aa060d32901813bbe26f840a999716f432b4bb18dd2167a3c5d3252005030602a80610182002c02a8061149644343b4c4dd00a9030696390e080ab030402a8f5881834ca406041038c224fe2060c05500164384031848d2596186c87440558206030421f87691eae3d7c02a860f0f15203626881610a491e2e081843f1ebe10840058f450f163cfc27b8bb10f1210423c5c00b02063d142c784451eba10fc7af842100be332c06a8eef0066117c406805f1e1213443c54f098a524aa41f74ccb82b605cc79e803709a214a4405880925764d249aa93eb1ece1b947b447698206030421f87692652434a3b4d3290ed12ec62c781650a4d211601b808308be4e723b4c0530356040c0608445087e108400590fb00f201f403980d520a2498c78480830066117c3b4939320060594665884526aa2ec4379910e999700cc1eb87e10fca1f9c3a0876125d614a406f9323099206140944bb1a1e2400c8888305147121169aa86e5221d1da678480331f5e49d4268809925820fba079c3ab06dd030607980c11eae3d8c7af910900aa040c210800b1e8a163c3b48f3f02ca13dc6654789a5d61fca3b4c05f00163d142c7810308421da47ad817701aa3bbc3c4880d82d61e2e9c98f3c8f131e247b493eb09ea2ec23c4c2f5260605543738f3d01be3d9c017818709a64bba3b4c05f00163d142c7810303f205bc03e80d5141e3bbc9c98f3d1ec2061c4e945a7a52e1b82060c0f300164afc08180f30892002c422911b0b4e014c08184210016122c886905124c61e24801816501aa3c24041878b0ed20304122880d264a27ea406c6190d0e4fe4885478b82ca4bac29393250dd6167c4fe47898082017c06a939309163c24041926320a249d47d7816b005e06943c4878b0ebe203404c852908aa1184264840b0be217d47da84d3224d2116079800b223603cc2d3800b21aa163c245910d21e207e40b78a0f0b3e1cdc33e92950d0e09dc94f910a8b4f01f408140f38016018c07990d91ead03ce031800b01e63d8c34291031ec908c602b823081e743dc08180630842002c99c884501aa03cc8918053091a4b2c30f861b201241648968f0f02ca0b8427c90f30b4e04f2079c063272603ca7dbc2bd09c103ce03180d507ae014c0d5848d22464b2c30d8fb71e1e00dc3ef80830fc21f943a08761264603cc252937aa747163c0b5937a908b040c0318421001605dc0bc8053091a4b2c30f861b1f6e402489682e109f22112977d2ef0a514ce6081843900c64ce4005537ba8321f7a881c61b259543f617084f9027543de081843900c610840058053091a448c965861f0c3644b488190fd21ed4dde2b584e29473059c16d84f914714d7e2b6847aa1b31234965861b21b1)))) (q (q (ReplayFast.packedGroup 6 0x2ccca3f95010616192c1c1832f06722c9456c89f5050206ec9be82a30f721edc3d6886929da08829bec0f101f203f45378b4307164df2a81c1bb04360d341525501866a2c52a76c7151032023c2ad8a6f282a2d1aa3fcb490f762bbc325838320922ccca3f83d329da0f2c1ca83a5074e2d2ca80887524a21c5440c950514dd5406581866d0e4215f4a8054eda0922ccc5a487bb15de0e0c1c5838714de2c5440c8863249e53b45a58ad90376540ca42550f90325436431924f2a130e7ca5654eda0922ccca3f873907a551fe8248b3328fe2d2c1d38ad916921eec577864b0706542443587ad29da0f3c1c38b150376086c1008279160553b68248b3328fe53b2a85c38b079d54261d3864b07061c5440c855b14de2d1c1c5873b079d51fe56c8b490f762bbc325838320922ccc13c8b0328fe19b4a838715103229bc1c59504aa0f0804431886b0f621eb43aa824b043607dc34555058aaa15940cc80b11681540e1a494acaa031cf45a352b381624acaa7fc279251153ee100821ea90f193c2b28716a4cf161c39b859a9037159440d5049a9f62d1c0d08a6f2092056c3dd8aef06ea2b64a7f8b430ae6045c93381950376023c0588b491682521c2ad881b27420882a7fcaef168e2b64537815b06ea155c5a4864b0e2a21a443787b70eb253fc58a9267022a0e3c2ba81931682197406b80d509564642a7fc375063206ec35083b7068e0a92a7ec6eb0a0d11ae225846aa9f71eec57794fb0ada2d042b78a6f012e2d24327855506ea206c435886f0f5a1d543ac882f15b208841a483b703f6127c34854fb8f762bbca7d94fd093212cc5a0864d263253faa7ed4fb20921eec57794fd29ff1cdc5a554fd8736056c1ba94ad10ea49442cc85411692192c40c871114de499c34e86a127522d0aa7dc7bb15de167c24c84b31682193498c8b4b29ef161c2cd5049a0922d22a7ac39b29f152262888b42a6330e6c335858310e141261d8948913ea068c5a387bb15de41245a5839b06ea192c98c871529d353dc4315319873615945a080b128220e3c58a831b076e1f4c92794e8a09315bc39b858706ea167424c84b329ea2d023ddc7bb07624124a4489f529564c62a7cc3b70fa653de92794aca9df079c9ca526f87361c7a824c7bb11fa23e48248b47034253ba824d04916961eec2c387370b36167c2b6856f09322d049378b4929eb20fc331866f09fe0eb4581504991fa23e482494ef94de539e1c880af03260454a7350498f760e6c1bb81a1168e52b443a9251169215a48248714a95b160ca5654e9896615b42cc85772959412632094e1290d1eee599838929d229bca778b4b0f762d1c0cf855d0afa27d413d832d164a0e7c19c873316062d24336838529ea1c82196c3a306591eee5a494ef169653a45378b33071215a413d873d290253cca2d83d307a22c944fa830b066a0d7458a82810f762d0c2b5944102a61db433e866b209153d643a92510e2a1904a4380b31e7153ce19c8fb2a9df2ccca47c3a7071209eca4754e9966653bc2b78573168e2d0ca74851b13e953c61bf86a10e2553be1c4942aa9d323e447e94e929cd53b639c8b4aa9d719b441f54e9871204540578192a9cf0e440578193020e044ca15853b00e200ac9ba94a9019e095aa72c4b30ada1662a6fc0ab29bd538e18c83b6a9c312cc2b680b32935537e04f802aa9bb150c24054db88fa53662f8942ca9af1f3443654d58f4a1c4aa69c281297d534632494cf876e53369348714a99719ac43854c98a921202a63c6490896531638a94c38ffe1192a60c44b08c952fe3509472a97b047427254bb8c921192a39c37f28e61c4aa5cc5f5080d52de30e81eca96b15bc1df54ab872252aaa59c5870b3152c626080eea95f079c0628268a95b19ac39054ab8ade50aaa54c0af032608fc11c81132949529e11c94a58be60752929c3a70e725292387d2530e1d52961c48339079d528e1c285692943190438a545b871209d4a2d549f897a140aa4ec69d05950b960ec82e4892f112c24b549b8eca1202a4cc11d0595525e3368870a92b0ce41e9475b8eb61c82a49c05d018d1f063d987c0a9230e9ca47c73907a1523603692d890e321c439045a78c32169aa45c3a3065e0f2aa44ca6f166606744fa54878c922d02a42c64b1032520e9d0821a869f0a040ec834f0f66092aa40c3a3065e0f3aa3fc3a1160551f64038492a8f7160c2259470a8f306e411c47bb86fe1a8408082a70f761edc3ab886903221c5c0478641047d51de3388720a8eb03e40c65473a53a0a9aa38c721100e125aa37c363047551b625e84e0a8d70d7411d5469811e0642a33c3a70e760f42a2fc73d28bd519694784daa8c3048c1df545f866a0f4aa2ec27928b70e941e854558d7e1c7aa29c73d287551362a084e0a88316142cd543d86f6157c04b8101032150ee2b5859aa86f185c0f654338c3e51223ffc7ff10d950c62298552a85f21ac3fe846aa85702bc0cc54298416195a924c3a3064e4922a13c049039d50761978fb2a83317b40e854158ade4ac2a08c56f0331503e03692e6a81305cc9c952ab82da134401b92ab28b1501e2f69401807e074a9fbd11f087e052403f511f887e447a95fd2ef053a4afa9f8c03925de4abc9aa525980ca49629f7c60f03c14f96073828ea7c7161c31f53df80d21d9a802c4d52009) (q (ReplayFast.packedGroup 6 0x1e403e802b2b3f05fcaced59d117a21fc0d188ceab3b23ccabec19d110155deabb957d11ed4c5e0379316ab37086caccc7ad0fb1565e246848b1d5956569fd85049a8f15442a3853f0a9a351c6a984891a85557600e801f0c225572006c00d0209564e3688500ab231ee4ac7d5910866563aac8ce8b085a3a4aac7c4251d4956362dc85bb0055398e2f880410886398a68acd151cde372c0c382b91ae1562e21287b8ab13122c7525563807e558aac2c617220d560603e8630aaff0cc40a486d9060555f60ce8884aaf737442448ddcaaef05fc459556f8302060c1ef8041005534c62458d30aadb06c401f802a91bb23740154b6d853a2db2ab0c6ed0a0955762f383650a9a18dc2e786f30dda1a6a9e1c6152785555e71a8e25092234d2993d327247d4fb6268880e9ccf184433b4d0f899e24f2392c6190e4933260258f1e926b18dc9b047ed8c024cda0efc9351ca6077c7218d0f2abe0da41ab8cc90fda06c40d982391bda386401885d903f6180c9f6892f0c56248441a8833012e4aecaae83f11c9610e472347ed83be399c72187ed1b81399e49a8e532abe5584664c4332ade56123f6c16f0302060c03e888500f200aa2e9c4d11195077e49a8e531a1e557c0c0817f0306077c3f695850ba6399c0bb8d95199237046fe81791c3235ac0c393ed00560f8446684f71c954fb60bf81b1116a4c560fb8dec999324d472981df2abe1fb4ac281770302151c2a681832aae140c0158dc103620d5c1b482390b9216ecaaf87b9087210f466445d39ca606040bf85470a9a060c35c85d302ea35ac6e081870662056428083e1005606c40d98ded1c3207dc45a45d39ca606040c18d95262a00ac0d881b31bda38642ec81f70ba54c560ad83df07c2391c7258059101e05e42688d6a8fdb077c49a8e530a8e1534abf8e1927f61fb42829315084210b442b8e4aa62b01ecab047ed8302151c2a682f102b2513c28041df926a394caaf81810fda05440a782d305e20bd470c8e6703be5604ab695772af655d20efc54d0a8e14041f08e670c0613b40c081832b0a00ac0d88ded0bb207dc0f1931500a6283469c93ed03bd1fb60c081831b2a55f4ac383df0fda00ac0d98e18ab0f060429f854d0306391c7db8d6b09c613440b088a1113e00aa7dbc18102fe14fc2a681291f6e049a3f6cd9500ae24d4729955f2afa56140c0818307be4bf40158ded0bb207dc47c888708721fb47255585884210cc21a8e471c9e560e2f88e62aafb24d4729957d1c3255feabf9581886655baabfd56d0c0655dc315957baaf620d2ab6c1f72ad955f6abe8e4b0c46151c2a693fb0a0a4b2aabecd951ca6180421687690fde55ee95d8041007a391c3ef8d6aaaf316f432d55778bae1764723804d1bd955d62ff862aaae7072411c4e6388e6101a664c5510a7e398a49ad55f0aa2060429f8183199224d401583df2ae611f42e385e70cad55ce66494132abe179caad521d89ea26da731c47d0cb524d666494132abe179c49a8e4b087e18c249accc92826557c2f3921d1a1e06c46f68031036638641ab836904723324aaf85e72aba1f8449a81f51c8655cc72393550de6398aab9c53f0a9a1114379942d2886139249ac55102fe14fc49088b5125e025c222844708fa24d2aaec1b31c32016c30781b11bda060433f93490ed24fac2088d951cce13b40ac82f505a6390c0fa8798a82706040c194128d931b24aae869aaae3124469c4cc98082557c723803d1ad6343c29f854d09a2138cab88e4f268a117c2178079199155c62f385470a9a111c31886150c26392c7338501084a13d46684b8185b22e02ab0c7b91b81557eaaf95612adf010472355619a1e3964aaf9561042e55b601f8decaac314fc2a883e70906343c72c835706d208fcab0556ba6a20fc2ab4c0830135559e35682caaacb0bc49db556188c62bc2aafc35706d208fc2a881810a7e060c72c8d0f2aca37b410b95612abe120aab0cded042e06040c1956108c2118c7278e4707be00ac2dd8443080d55961ab8369047e558e0c0818303a606c42dc802aaac306040c1895712b200aaaafc3df11be00aaaaec6ef0c7d556e2238630901f13d440793eaaab3025c0c7555787ca0f8428155558ab64a0438a42e3872e0b8c1dc87bf0fad554e386863d0aa555460da81b304d1553e2ae9474aa9b15f4383817d0aba1f2aaa5c20d04dd55261ef83e308f5551e2ac846a844315242a18504843b08841a0821ca9af1c14a6b5545822a0b3294ec37529f50aa694e82a8aa870eb4138c6d10b1218fa136c27106ba09b2aa0c1170f4154661c79518aa7f12ec3f154d7a9ae1c52a8ec6df2a3954f608b84e2aa77192c98c55398c9a4c62a9bc64d2a6b127c98c55338b0e1cdc1d684fea4cb15bc9325531876e4906920871eaa5f02c40ca552d8c4207b2a95c1072a531314077550b8672542aa93c73d0b3554961c38333079d548e100864d012e087aa90c2012a3f0764125551d82920c0a3adc66b0eb5546e1d282790795546608a819290e312ac43855178be6074aa8ac5690c96541c38a549d81e25272a7fc3a529fd521e1c0943d0d421e1c4379486aa27159438a53d184024f42a88c7c90f4e086aa82c335079d540603592fea9db43bc8d5947f8be607429bec1bb04025212824c6d30c7d1eee2b594408f731eec5778b492092) (ReplayFast.packedGroup 6 0x558488f4c9f881204dc1f08e31005a345470c8d1d193e01f406d87b9085e10cc75c4d1d881200b40bb81790a8e14fc2a685f1008210e4284941309ca10743738504993f39647104137881204dc613c0c9019e077a09bc409005a04dc03e80772826441a09bc409005a05dc0bc815b184e108403d8c9f1cc604dc7048d0703bd04de2a885470a7e153468e8d8d1c0a1e7c6b18de901c213dc30181369a3b153429f84e30a8e140c68e8e2d1b2238946b3860101c2435268ecdf91af607dc72c8da709a213dc5ab4c9f8302060c22492fd1a61309e0168d1502ee151c2a68503081206040c18c270f72563c73192fd00aa37e42148eca881300b40bb807500ba018403184091a2a327c3dc4d159b82402468b8db8993f00b40bb807500ba01840318409001e05e429f854d2b4a563c69894d907aa1392613cdbd1c5a389421687b88813151c2a6850306d20d7c1b2955d0dda09cc18484092aae327c6a18eb31d5a092417084f9184d327e1af85470e6a327c77082e109f62caa64fc4911aae13dc1708c270ce2327a204cd2b1a3a367a016c02d0812345402f8d949a2b1024016818103be00ec03f941301ae341c68a84451f6e352c0a8814f05ea34126a5c54d0a7e138c2a385991b12368c6cd8d5b0b1e4cea68ace190e623652683c2372ac5102601681811a2e352c2048d8d00be05440a782f501aa13b41698e131a0e345470280db001636b431b8db50c3610d43dc84390cee37d438c941721e536d62a3854d0a0136b67068e050d0a002a204c409005a0174030806300be34ac6c88d9f03ee369caae8d1d892236b2204cd4b005a151c2a68d151b6a37546f082f508121402685c42100f24d749b2865b04f655dcad04409805a352c68a8db51baa378417882f501aa345c2048d0b00fe1ee406d80411d9610bc72c4d0b83ee34742a885470a7e10f421c847d0b323b2c72c845f0b1e2d42204c2d309da342c7168e3d006217fc75e8421082610e47498e211c6a030431b86771c721bc42044ebd8f72036c21a8e289d2710f43428e289bc3151c2a68da703ee56546c84dd58302151c2a6814f1b4e07dc6c893fb27d2142a6dac18102a2369c0fb8d91258e06ccab78d9b034e36b46cf84270f7237541218db49bab01e4a094db5892234aa68ac1810dda34540a886f51b69352e68b802d0302362402f8151029e0bd41788db91a2a402268bc03f1c1134562a3854d1a0a34d42804d058a8e153421f8500805b3454007802d008200fc01d803d03be345c2e285b50b7a352c1098e931a0a36e46e585e501b6375422f8de1038e1e5497a92f721e610843188dd69bc3357c29f854d05220a846f084e30d6d3a4e007804100f21ee431892e52b1d352e6a58d149a2f345468b8d4b8aa2010429f803b001e077c06d8d4a9a9f151c29f85989a6b179c9164a5b8a8e153409985030a7e138c6e88dcb14b6357a68bcd15001e00ec0ef80410aa214fc06d807904f609dc23e8d170b66195a68bcd15007a00fc020800f02660d5c1af836503de441c32b85ef059e0cec18486d9060e3a4c6a74d158266154429f8d151a2e3af40678ec700fe0354a09935d1a6a4c5423e865726cb06040c1958ca62b151c29f854d088a55bc21c85030b3206cc02a959f201134d609985470a9a09e413d81ef262a19749a284390a0601549fc8ecb2b2e34d29aec1810306171c2e4802aa62b154429f84451a9711f432e4d319a623b2c69a848b1bf2389269acd4b03ee34d2698c5470aa214fc2a6800b1a621e7a763c06300c23af40678d171a2a15442a3853f0a9a01cc763931500161e7c6dc8e0508561ee298acecb20121ee4ad1958903ee10ac71250099b7a07dc6eb4ecb9c5207dc75c4ec78a8e14fcaae86f50b323b1cabd81650b1e27f275ecd171a2a3b2cac38d171a2a3b2c03f956f03663af2765c05d00c2018c70c955d1c9e565c69c4ebd888a386672993151c31345e68a85f31c12345c0e94ea98a7e1534272937a9aeb186433d4d17846e4d740ef4d159cc6035c06d81df00e601840318d170be6075415c8d149a2f4d9468b85e70c6235c62de86589a2f37043dc8e531c3239642138df89a2b035c06d81df00c6018403980d11cc60c2c29f854d0be60f540ea84e903be013c09985470a9a140c6a781ab052234546a18e8b1aea345c04190089a2b34546b8958b1abd345627b817f02c2296c68a89e09d27153429f84e30a8e04cc2818d7b1cb2296c6fccea503ee37e272ccdf503ee3a4a6bdcd7b03ee358a704c22d2a2d353e2a6853f09c6151c09985031c4a38846b38a5b89ee13440b08a5a9a43348475e80db1cb134867658d4f2b5e3aa47048d21008e10e403195aa9db306040c181b300de00aa754cea9093214fc2a8847b1c1234841b4835702fe060c01d80d5047602ea765ce0901923482754ce091a4203247048d21030601140c08ea9036200ac1f08ed89d53018c754805d1d953b66ad78d4e9d97122c6a74e099c12353c047805d019e557a718c181030655b2704c181030656b4718848d09163b6475483e10c36018c972843f1d9601e401581b11c1207dc46d55ad811e0184aaf81a72b5956be2458ea8ab5b123476c5329a652075415c84e4ab57504c97255a9801e031aad3c569070a1c52ad2ce6300c6563aad1cd4b0856350a6a3d5971a8d56860c081830f72))) (q (ReplayFast.packedGroup 6 0x3c3e9438f0f06dd4b261cb8b2ca58f019ca0152afa4fe0ef2916ce77059d489e1c682ab244d47d60ec9144a22f19248615109a1aa417a86cd3b10891435603092fea1830aac1b750098c9641da802c5610c961c527dbc12303353ebe1c685750172066c786c2b904793bbe9288ee186f23a8276cc6750b9d3b3e10592dc9d970e5c9404ec78eb20ee275ec4db01e21a742734eb98cc61a32759c7ad25393ab602290d89beb0e3c6fa4ea58a9211ea750c6492a253a4e08e84e69d1f0fdc2734e8b863e0ef2740c5cf1ce607a41804e7b8c96430a73bc363048139ce36686d70b9d39be1d094969cbf0e14a424e598e0e4c82082c0350209393e223911c9a63183c6984e4b86f25552723c5e5221134f62198d3c9c7b0e84a3b4c278bc6309a71cc3ab2a3938d625e953c9c631274aa34e2d833e553a714c37d28e9389602c8fae9c4300c488b4e1d806e4302102c1ad040937561c08dd49b4f0e7c6d34d5f870a357a70cc03925ed384e02d93ee9c1b1584a784e09806e401227ec61b09f9381602f94089bf30e44a154df58ae65182412c059104937c63d2933e9bd30e2c0cb4d478bea351a242c04d09093786222930490af01bc42b4ddd8ab2375e25585909bab159caac4dd18ace0ed4aac4dc58afa1294a654dbd84b249c411c4db98242066a6dac3850ad21dfc928818d293a136a6d6c56101f60e140c64da78b0251526d1c587075618fa6cfc6b309c9366e05795189b2302c4aa04d8d8da60c0a299d24f0e421c7429982df0f9136261c78196801b020c017800c9af70e7c59245358896157c29a4d758a6e15046b3c6b32979358e1c6946f0591357e2b4818e9ab715d40cc4d578d9e502a3f4c5ef12690d161a283430fd1041626982a10209352e95d87911e19351e0258eee9a8700e42f294589a7b07e49ad4d3980be03940b981549a631da49ee91d69a5718dc685c61b0ced309e15081c491bb0b5c0f146c980ca031a1afcc271a42237468580631a560f9cac7835f0d9134ae69088dd1a16018c6958e631c8d34ae7278d21085210d46a18ea506be12347564d0b8842342c0ef941301ae49c49728d2b1d4210bc7454d2b884a10a47474d1d9b9610946e848dd805a347468581810306236c46e4d1d80e62b62364c0630d9134162f28d048fd7179401c87ea9a2b02cc32b4d0b801e00ec0ef4d05807234123f5d00505421faa683c60f00b619fc9b746c99c96397c02e957086cb007c9b6435f803a007c2f386370c22173c33b854706be0d942a686c89a0b0fc4957934088831104ac14c9f8342274252dc5e523e918162eb83f088e74b2438a440988e6096209bc04514b504be0268e08805b348409781370f7200b4ac281b300c255bc96f958e805b04bc09b87b90c0a102468b802d193e345469a8d051c4a10a42128e291cc63882682c5470812345c302802d193e345409b8d35025e1ee42a8853f0a9a07d43cf8429084a002c7318df4826f18142048d17025e00b42a3853f026e327c68a8447088a16642a8853f01aa01f4039847d1a1504de2048061084204bc68285470a7e036c09b4d05805a341a302c409025e00b430281a71d02341468e87b91a5639cc06d84891ced34ae1f080791db1347673d8061036655bc2198e6e9a0f01841ab951b00f2504c0f74d05834e179c30b84190c6234f4223843f2b2e39da302c02d0c0a34f4613c05d184d181601684091a2e327c73d85e7025e151c29f80db1a0a511c302842100e609ec09b4d059cee1234740460581aa036c2f3944727fa11149a244098c0a01c4302806300c201740168d1d081234e47218e4b092238d40fc8ece88131814031805d1a3a00b42048d3d1ce6124474044098a8e102430280630a9a341422391070c26142c0978d070f71347631b812f06be181402e836900c209a403184090a8e153433d8d750c22142c68e80730f7134763028d051cc6018c0168d071cf639cc2138e6e9a0f18140318061081204bc7258d1d081e058c4fd4d0586be181402e836900c209a4031800f01ba296c70c8e4f0206351a52dc5f3046e074a302c12f06be00b41ab83cb0a8e14fc0ef803b0c0a01fc21080d7026f166409b95a08c0b077c01d93652826341c0c081830c0a00ac0d995811c3118160ef812f06be00b41ab83cb07c2035c03e87b91c96103c29f813727562432204c12f0302060c02f81df0076341c2048e190366518cab7802b07c218141f0805f0302151c2a6850102a1181603e95908813017c0ef803b030210240a8814f00fe1b64682440980be077c01d93652826560209bc17f11ee22cc0d08912825f3704204812f00be060409b81b328c6185c0d3956f1bca500c8838ddd1b9618141698421087e34146e88151281213d40ad94391abd04be2048dc114b600b40978137826e36f2097cd17007a06041ab817f06be14fc1b2854d0366018430b956f28060c0c37282c909c204ba52dc02d0812362409b8dbd0366018430b956f220e10fc0bd8a5a826f00b46e281f5026d34766c881f51b2a345c6c64d159c0a07d47164c9f993e07ec0fc8de8993f37c40fb8e1c881300b46e28dd703f604de6dc8d171b8100b62a3854d005a056c0bc8177081204dc0d993fb2ade141464f807d10ae563c3dc8d891ba2357c6e58de500b24fb264fc6170662500a09bc02d02ee151c2a68137193e) (q (ReplayFast.packedGroup 6 0x4d3ab48c6270dfd5a3e359949884a30c3c0ec8251296e4532b46d5af10314b7e1c892de9b7315cc1c880b51b7104e61cf8138ad170e24a40566381f2598a3e7c1bb20b908561bd8215053a0a4c3e75689837641321e6c3a307990d3e3368201069d0a9e1b982a6ad0f06e415140b7816e0652b42c7d32d07493cb0f568186f21c5234cc61f0d3159fe07882a6852f1ea43a48297043559f694a81eaacf74cec675864d183d4cee324933aac670c6c9578e28a4d758cc9355679847218dcb3bc5f30cad59d683b90790d0241d2b39c6d1279959c6369873485cf0c44173566f8c8208f2b36c0f109d159ae36f93ccacd30ea494c554f8736553a263c4c70d354e061cf81390d7e04d49c042e385020b8ab33c4e309ca1abc20342e3861a0b8aafbc5c30b9219daa39c6a10ac203f4a39413d86220a8a09cc5812bed001e09e80070271593e93584db01e2593ab32c3732489598e07e8ac2acc30dfc750565fac624a4c7064ec7870a3b1ab2ec31b076a38a2763c87510fa58dc763565bac6e1f521e6c32f07995966335866f1889595e09a964aacab0a24181565387120f423a6c3d90e9955c61d59570aca318542e74e1386a60c0a3a6c05b0e9a384ab27c69d24ad438e1d187390da6438ab26c30d165958de1c29636ac970e7c35f93811b4d1f3e3e7886f0e21592611c96478be658fab22c1e704d1590e2f681d4ac830a2c35585deac7f00fc0ea42518cda476a126c25106920932b1ec6d902924f9c98b8506ac7717b411e5639ac0e152499856378efe4944935829f09b558d635786ab1db158ce15084daac630df42b18101031952fe2b48101297d58be3ea962d872e0ee2432c3850ad21dfc9288864ac5751fc8b548659abe219438a5629809a3d923c0c7810f6e0a8ab13d627189e0c646425627861e0c4c62b5625874a09d41e6562390da1d5c71455c58d5e173aad9c569070a56cc6af5085ab8a4212b10c54308f91aa61f283df09c11a960228043058d169635485a50d49587e1cd94acac3b0dd410d4ed98ce63b6210fc375043d586e0078128ac3315c4241854909d1585e1c793c8ac2b19ac85e5613abf600fc16353c9822a4f24a8c5583ab06321452183171749584618b8feeac1f218c26d40a5841a029488c560d8bda17a4166560b826a2d7ab04c4bd2c0f0fdc9665605881e4602b01c5ef0cb1073608f81cd0599553eaa78720ac0306d40d9826aabff4e8438855fd8b121cd278bd16b21ba085c78b55fb858e579c0e955f98be61962afbc6bf0e4557d614186b10d5a3a02363c70d0d8d57ce25e857107ee1382af8c57124ad57be13782692bdb1874a0152fb8ae24beaaf5c4c50aa557a61ba83ba934b26944d3802a82471acc2b98122a793579c9e482c6aaaf1a74aab504987564122af3c2c70bee0b2aaf2c2c906de06e40ff821a8247048c92b55e3807a04a2af0d417043d14ae2958714a93b0e843d8949cabbf0e6c1dd421984020862aeec8752959576e93483baabb349a426d55d78ae211ea295c52b0e4157560fd913aab671e1cad955d387422d9aae8d5b51e7a0c0aae7c54b0a7a138aae3c5632b8d51c62c19470ab9b133c89a55cb89124202ae4c56306ee571e07d818cab8b07dc83055c380ba018413454ef828a53baad8d46b07990aae1c682ab2b615706205937b008e08e2adfc5c10b8e19daadec61d0cf156ee1c2926aab73130c36586ad268941ae0ec906aab6f19ac86454f1870a53c2adac28305fd569604795a4ab6721bc38b55b1844e0dbaad7c863249e369a7a4d05f1e92092483c42d580be053a123c2d5048d56b60ec8317226556ae1b182388f1b3a2476b81fb1c2d0abe157836e848f0e7416c82470f19412e0fd904aab4b1d5c6af55a385061b4c18055a18c9232c20aac05f02a9567ea5b952d0e5d565e0308f3cab2b09bc134861d2b230184a01558f89a61c4aac6c4cf23793ede2b98fb6ab171f4c927947683e754b40f992ff00d6141aab6c28303963804385956cab130e5c18a83b8ab0f0ddc92252dd81e24b72ac1d583063e0c545cd558394760c4c507557b850a0394163557786f21c4aab8c6df0e6955be2c08e3caadb0a0c70083a90e1a3a02ab1c6b32ac30474166555f8c321b8273bc38d1cee0b1aaaec6752639556630885ceaaaf06e41645555811e0902a3bc58328ed553e763887caa8f4fa4283553d8a721524241551d836e4bf2a50d2512941545e23191b4aa274a4c6af54f1a4a21dfc2b48d5f0e2a023c3209122a9bb14dca6e54cb86f24912a5ec70d04160dba0e5c38d03961ac4164549d8a66092a96fc0b925bd5216a05926aa8eb072c35882cca8df12f49d454618ad21c52a2ad2510e2950e60c0828524d950ae2b48385031a4a4c26d54178f5a1e0aa09c10d023e00aaa05d27f077550261fb847ea7f70b3424284e6a7df0e6458553ed871a0d8c1578238a53b023c94e53b18b6650929cdc61d26df01ac0f7536d83b20c4c899536586c60d541b48f0ea6bb0d8c1aa82c8a6b704240155345850e1a6a9a0c62f25ed4cfe16482cb0092074a4b0c95f12c2173a99dc64b18194c862b2856915794c56368939aa60b3a845a852fd850a00aa97bc6b10df93a962b883f71d4a138296fc57503354b7634e82cea0c704747474f5184d64b1c1374f47a156002c0fb90629e8b3d1c7a281f71ea1) (ReplayFast.packedGroup 6 0x3cea128c6e90dda17b42f386130dca174431785eb064a09442da8be90c962f42835c03903ea41ac8b08795099e455697a83f4a0d7071c0fa829d22c12ffe889915503ea47125e8c4552ec62ddc1e9952504f22f9c5e88c1517c22f54350867b0cde48ca5e8c3d304f22f44256976518212f465e88bff0a1a30025f3c57109c21524aeb80d909052f465e886d903e62f9c3dc906a97d3192cbb18b7717d2300c50b85150a363004bab8bfe97d32fa450f85130a322874bab8a1aa2bf15c42704be98a3e147428b8c152eae3062524c039099e0a745f44251864a17ac2f385ed0c5e1bb437286e914921924325825122be0f4cbac827b18122ff428e8a18a2bf192c324915f16e22ff428f8a18a2bf4cec5b8c27b16e10946325864922be0942608c00b23de488c5e98039099e2fa69a883f497a7002c911829d239d0946325864907a6549413d82792cf62ff45ed8bd30a26302c36c86d117d20944608515fa9e609ec5784a498dd21bb431785e70bd6292437486ed0bda179c8af8324aed301840f7515f80e20f4c13c8f3d1e77476489581f522bd2926bb283d301aa487c79d91d923ee430c22f842f02de2922bb3c16f21595d9606d83d2aec3215cb0dc6d927d14ece26793b2ab63018413c8f3c864b17ac2f385ed0c5e1bb437286e915c65d841928b7789665d6a5bac01b2c352dc61c495b0864b1ba437286ed0c5e17b42f385eb15c65d841d883250c965d945b8851915b12dc61d883250c965d94bb18b7116ea144c2b8946d16ed5d965bc9763816609ec11e576195b619241d88325a462476489591f7053a00e49f8842525de483c3c9841f2602411c0b38324aebf133c8fb43cf870e5c441e75525ae225492bacc56b2eb12dee3268b7aaebb4da42d2575b8ada4f6c2cb575989c215042cd57578ae251b2889d113084a44126f8c3730c9637c2baac56b24ad595e1409656a9330a0c1949498aea70de432594cd2bd15d4618683b6ae9f06ec005574d8c5a1122b84c37d0319019e033874a83a3073c0e8800f0b66500aad1c759077951de19595a2a6430ddcb844e2d8ab64c82613c3a128ed13f601a8c26898f0df4716428d851a131a1b4c06d09f90d5e1b4835f0c820d5c11f40e380b6038a299c39f0a65535e1bc94d6aa070deca8154a9872252a2ba5c06527251dc61eb87709ba30e046e844738ab611caba4c50d16995cb61bb972cae8f22cc0cf8884ae8b29ecba1c19f14015ba64f4819f14c50ff635983fd2dd21392ba0ccab0a3e2912b9fc9f1033e29aab9ec2c92e77497c163573987061c4ab9bc55b0aba23520c7c381031d5cd60a49434ae6715f4572570987025c22b98cb231b4e2cfab72d6e511e55cbeb978cdb0a1a3352b97c5130a3233c2a2ac37928a9558e19b9562ae5b0ed40c7511182124442b95c57d0af22d8ab94d293103549366da8d5f06c64932b93c8230b215c9631185ceae4732ec2868cc0ae4314345ad571f8a1a2cdab8ec047080d5c6ea318500a45b48b420257198e2a49441cd87d5076d5c5e1bb932aae2b152429d84e4ae270e040c6571186b60d44164570f8afa0e6c9954efd88c63bf2b86c0e902515c0e0d89702ae170e6c72c5371870e4dc2b84c38517f104460098285022257ea7dbc38f1f6d4cbe260932eae0f13040ac5705a64a08ac23f5703836a08eab80c41f0df9577e1bc95deadff17cc32f56fd8c820d7a888c4c522215bee12c84030e8617d416656f98bd217b416456f78bd650b2b7ac37515f129065208a3f0a2a32da520c51b0a1a2902b79c39b2bb55bc69bd82c8a45b013491656ef95da375453640ad815a00aa997c285265d5bb62f99400a2230a1488856eb84b25baa55fc55b0aba156455f5085a10a413ab75c4e3058a1382b74c11100555b9e56b81a114c55b960d088ae958b156c2ae855715895b8e1a88734aa2f545c8e456e186b603bab6fc77f1ba95b7659a81a114e1327e64f89f3033e29b264fc1a3193d5b6e2f88402a6b700f49ad807eaaf7118c5fe4a8f86ee0dd41bc8a8ea18355ec07742b385664302079c709050603ca916c38d008e012c91656d986c60d5416756d780ca019cada56d583ea4132b69c55b0ab22d4ab68c37506f2258ab67c55b0ab232cab66c38f02fe4bf694392fd06dd5b2e93483bcabb70de4aed95769ab702c46ad56c9980a147c51056c795a20c4c57f42e5873a0b92b62c55b0ab2155c67356c38ae637e2ae2c6ab2b895b066ea927f2bd15afe1cd8b669fa3061c1514f299e52061c7e8434f873e0dec383834ead7b08fc02494a4ad7706ec7d555158cda0e04a8a56b9890a51fc7c4847ead6f06ec877566f8c9a025c10e5461870a1dfc9288d5f28c2023cb3756b59c7a5ace9478ea0ac4715a4b118818acff1a74b3f530596762c741b983bd0faa49449828b64ad6306ec7ff56af828a079c18256ada03a51fc7ff56ab9f12509c0c956a9963a5a9e57b81bb15c10be617c82528df3179c2f786f8ac17582c59656a58bce4a7a71ac5731c695a8e2b98198ad430b5c81155a1ab423312b05d60b13f9589eb138b9b171a0c345d2569f816a044e0898192aca70e9cb2954258c2250927ddc0fb18e13eb67dd8fd103ee3eb2b4ec3af06dd5a6e0dd8ba4ad3305f453b558bab160edab4bc5ef0d6d02de2ba8113016d53b60dd94ecad2b1f746d35693a4d2))))) (q (q (q (ReplayFast.packedGroup 6 0x158c325864904a206fc2f585ed0c5e174437686e50c261ba421784251822165c36c959117fe41ac86d841f00c6035c21d87670b5a3c447b5900d00ae44bc01982d7049218241fa928303c9165e21285d1223e549452492108ac706fc2f585e70bda1bb430986e923ee3cec21280612806483c36c911e84a306fc37486ed0bd646f4212862f0c2648ca0dec5630bd6179c0de825101aa11fa128c0db0ac506f60de856304a232cc06d81bf095206f42b1859704a217ac2f385ed0c5e184c374800b03ea169413b80d50b3e3314ba0921f00e207bc7898463229d16965fc864d243d165e0df82510bd6179c37680db01aa165c23f8cb28b2f12a48e491b508c6035479345638dda1ba48b981bd037e09442f585e70bda1bb437286e90ac62fe46b18c59061e321c36c8cc10a1e144c65d97591989158e2f685eb037e09440de856318b206ec18790df190e109436c911f21c1158e37686e50bda5c449ae82cd037a06fc12885eb0bce18bc01e856300fe558c65d85970a3232ccbaf8cc48b2f19341f4917a8ac70174031805f00c209a4ada8c31190e076489b8425226906f60df85ed0dda1ba40de85630b2e45cc18c8313063e2f8c5f68a212ac61b6460b850f1835165e2b181bf0bd6179c2f686e9047a035c8bf842f2331158e06d86e90dca1bb431785ed0bce17ac0df81bd0ac6174488d80d50b4a167c2cb83190626194463c8cd7194119462568f3523de118c60845978b2e33ac25491b508c63c9a2cbc4ad239d071e01c81c68ac7036c2b18c170a32167c60f45638b2e307c2568bd32d92558c5f141bd837e17ac2f385ed0dca1ba42b18651037a169432682170d46199c25680db01aa3cd2351cb772eb2339a333ccf517ce33aa2d2c0db01aa167c23f9231243d06f60df85eb0bce174437686e50dd206f48bd916b084a07d48c2913d2c36447a0dec1bd0376193410b86670b4a10bc8bf45a5a32a45dc1fa874f0b49199e33380d71e31199e1fa87e71096169406b8f228ca343bc882842f0b6b036c00545ada20a133c8984563837e17ac2f386e50dd216d42b191b1099e45fa2b1c21301b603542cf847f0a3259ea0edd16f099e458a0dfc2510c5e076c65581db0c5e2ecc37486e50dda18bc2f685eb03b6158c18c958d0dd21b94376862f0bda17ac0ed8563063243e437486e50dda18bc2f685eb03b6158c18c81bf0376076c2f585e70bda174437686e50dd247748de91d922e651643f287e7107a212c35185ad0ca2118c22e8bd301b23cb22b1c5d118c6199c5d983130ac6324a333d1dd237a43e4ac680390b4a1d3ca2c45638d721b64369828319b6158c67081cb0b020c7c1cd927d2a61158e1668283149e336c67080f103965514ab18581151e2adc66a926f0ac621d43bf87b90319076e12885eb0bce17b431785d10dda1b9430986e90c4e285c5998a4d03b62e1455883131891076e52686e90dca1bb431785ed0bce17ac1288b3306f2174435c8a510632076c8de91dd23b243e41cd83d70d3e192432181a929c638643e987e1249e20ac333871c94a32e5418691bd23b243e4324864b1a09076e52686e90c261b94376862f0bda179c2f582511666174418c9173237a47748ec90f907ae1a7c3248643035238643f0882b150245340ed8a5109da3232540d2c727d254b47be91c504b612448ed4a518c1e447c8e24a4d8c5e1b4c36c825116661ae45a587b924822d1250bc5d1142e293463e8b9d26ba0a445588317147a558c65285b50c92192c6518bef071a02cc1204a4d973a1b641418ca703960b245f791bb0c96483c79d84f728c6411a50bc2910ba21ae454f8ab1180e2a0418f8a370db21b4c1418a4d14a2072c164839b0b02285c1c7871f0c96276c43a92512b4d2a0635c8a07172a1b643698283175e2ed41649241071e06745404c0786260c545034ab1a37a476487c86490c9600e4ab54a9f859a03c4b8895452ac62a7c1cb8ab10f720de4a424ab3a4760684a054ab195022ac4189958c953f2acc6038c8b0c96334c5458a9f19af0a0c0e54cd38ab648ec0d08c958efe3246411923e991b323436c86d319b9323664786d11929322e2ad83790e2a16d44368ab10eae48ea603cc9119a60a0c2da81cb0c96300a559c6b915661b643688c8d192a16d43248c8b2eb612649484ab3980e323c55986d3050615a466e81cb0f720e6cba98c00980f301c3698587153e13fc3318cd70f7256ea66bc3790f061e1c3aa886f0d1e3a8424c975b1915301e2db86b90dc20a0c0e587b92482301c66b864b0b6949061cd85812482577abb6c56d28815dae2b69266aebf17ac2f386e916ed5636ac691dcaeaf109491955b18ae2120aa92c5eb0bda447c8895351a51e49ba919d449238946ee1a88353083e215c17f43cf892246ea192c56b09c1094637486e50dda18bc2f685e70bd60c9412883cea44703c427343cfa4460f3a5b8c1bb063a43721e7d7650b3e337c1e9976516e2301406a847f079e333c63184ab2e9d48c625684a919d5488ebb2859f16e20f4c1e780d508fe48c4256800b243e488c5e98be2a463307c63c8ceb037612a400552238c9a06ec6368b7717ce31e428c8c72a4370e2cb5151618a9214ec2704be98b0a527a2cbc56b09c215042cb4bd1a436133c8f545b5aebe48c2128c6e90dda0f4c37486ed0bda179c19282512b62) (ReplayFast.packedGroup 6 0x329a822c545081a152c280853d09c234bc16e86fd0f8a13d488247c581b639a209fc54b0c0214f42708d2f05ba1da43f98815027e133c822413f9d3a388c34982e10f89000e300854b0a7a138469782dd000604fc3b487f3102a411426784d31d3a35cc34987c505a60b6cac88e710b663c8a822c4f70a8a10342a5850105ba334482286fc827f1514206854b0a7a138400185011a5e0b741b58361027e34b46d98d9d09ea133c882ccd1208b1bdc06d9044801313d4004880ea08b00fc38484b501ae1cfc19a8f129a5b018417880d101b657bc86a413f800634bc37e40038c020b74310946300061da46cb81a7048634b2001c6212b220b4c6fe82dd0fde1fcc95d93af21f201648228d6326aa000c09f4d639ac63a5a822c6010d0241142678e99034e3922822d04520d605946e350f9a8c6436c6cb8681034e36ba09fc4f7027d436e6cb8bf91b5541ae0b39044a08f0b4c2768d389bcf1ee46f3500d97662eb43508b849f031ee46c54f7d8f72371a7b5c7b91bbd3cee7118e711063016c4184f358e1a1c24796c25b2b793c8e0249302938b19ac4e24d2f8bda0b74223944701a21ee46ef84911a5d3c66a038be786d60d645f34f118c5a173a71bc70d0cad33d62a7853d08fa04dc23d4be781ae10ae06d823e85bb33d402e8be708420b7471b8f111a1610ac2f694471e32108c6a484911d813c666a084911d31342e70c8258885710ac6854f1185ba2f9c78885ed0bf210ac7534f1197ce38dc68b8eab05ba3a8c01f84210a9e14f40e9822b090209642158ea7288e1a0c7574e3797ce33d416e836106d6017403082690e1219f471b8ea31a8a12347574e3786c20dac13487090cfa38dc6a48d558912355271bc7090cfa12442458ec085bb2f9c1b5835901ae036c72682dd084e39242428e63047d0b765f38cf500ba018402f8f1101ae036c726836b003e0d6416e8da9280e08fc73184251b390b76726870d0e1606c416e8e2f1a6e17b42e786110a17124471b42dd9a761c3438581b105ba092472a8e610bda556216ece4d06c20dac13489ed1caa370c0b1870906c21514587870d0e160d9c2a581b10bda173c30983090a162bfc584849105ba4e02788c07119e934b66d784911a5933d65f3842119ea0f7c2dc85c1156218c475384251d29342e74a84231d7533d61b5854f19ea342c746c0d701a2095a67ac03f084201fc0ad8be706d60d641b083670a9606c401580df1e22342c06b80d11e260a449ad80ef02ee0504b0995ef047e43547318cf48e9b06ac3a64cf59e32389c68c8d451d1a35dc0d5805307ae33d278cc4251c91342e210803f00fe2f9c29e854b1a1658a46b393249e232f9c210854f0a7a345c06d80d509020964685cd0b085e10947514d0b9d1a10a47484be78842153c29e8d0b1dc63c4468b80db01aa120412c8be69e23108401f806300fe0f841b5854f03623c4406b80d104ae00ac789911124c13c4e1b58359039e07542f9823e9e2310846858ee317ce10846858ee31492186c5264ee399c23a5412c8e5501b638662a7853d025e16942404d6397f23922685c4331a1516c60d5869305c216c450681e49a171084031912919c21084031803f07c206c466d81d51c5e342c698c42f1d75342e0d5829100fe056c1eb836b0a9e034406b8d4d1a3e095c029802b26b6037c6be8cf589a20032670c1b10bda328266dc70d0e160f84b924cd78e1219da669ced50dc63b5a65dc70d0e124ef2659c6851cc132ae38587090c420bf43704ca780924ce2322c64507d9329695193d299431c3438583e12ca132363dc8dcc9917097c33e4c879dc61a040d24c378cd630da624c7092b7d30c63408bf91cfd305e60386811d05304623183f097f31c345fc4c078e1a2ffe3848d0a97f308b4afc4bed885a39d25f3c433086a3a425e9cc9f13fa2e5659d819d14ed2dde36a8500956f10b46e9442b956e10ac2188e8c956f3a8c2138e90956310b42198e8c953f05cc96c4a819cea016c70f4a519c56016c7514a4f8f7236fa526ce610d0a3942524c70d0e1606c41ef85f90b9d285e73f8e631cf126562eb85d51d3521262fa9754908f12ac3248472907b0e2c0c9480b899e178435347c589ea182c36247c38cda39622cbc3830c9611ca0dfc1bf0b2d1e563ea874f8efe494442384da8e3b07d469845a9a08a13dc2d485250d4e212440546a3871a49b4a5e867a8b47017c01e89948ac70b5c19087c30ac619fc2d145638f8a1f0c424867f0ac5199e21081bd0b2d194622684808c1307d495f45ad83ea45121fac3f5037a11142cb45a5845612122cbc6130c610fd61fa86e90dca1bb4ac691bd23ba06f430991730b2e556c8e745978b2e13b488f91c50916033c7be45978b4a165c29045a58bc2202c95d83ed26aa117422f803923b23cb409b90f88b2f163c847443b8c1e4daa1fac6ed0dd246f430984212ead06f621d81bd037e17ac374859701b60fd22cbc42f0852479a1fad1ef084a480a0dec1bf0bd6179c374843b037a47dc212920e837b10ec0de81bf0bd617b42e886ed0dca1ba4889917f084a00e48e2921125de0fd426787950c9245522b1c6a70b52475a21dc6130c5e51221fac039099e0a74bae92ee84a34da40e241bd84a217ac2f686130dd206f488281f522fe454420c81a72b223e048fc86d9223e12448f341bd837a)) (q (ReplayFast.packedGroup 6 0x19f430e82688fdb032468846e5891635321f8c489000604fc67a83f11da239842f684f31db611742ee82dd1d5a349401987df0fca1d842f68ead1a4a153c2a2853d0a96501c10980cf2ad2354a1f8c489000633d427986871db50fae38685f3045a197a09fc0031d22122c6a080cf1c910036001800d19ea1c3409f96771d2d04fe001800d1d2204fc3438e94827f17b4001800d1d221c3438581b10d063a643088c490b9d00360018cf505ba1c3438581b1027e0fac2f6800d08ba20c45d5400d87d617b409f800d01e2000c67a82dd03620fc4ae7870b0d6e1b9437982911d8a39e4268850a87e303c4386870b0a7a152c2748ec3105a1354418864917850fae09f800d01e2000c67a853d0a960fac2fb84e907e21a1c76184d510190fc675d8ed308ba13545db43eb827e17740068037000633d41ec82dd0e1a1c2c38481b107d63aec22e8bbb126e24cc5de83f10c86173c3f086830bfa19fc768882b26c218647178ed50d761e621f5c13f0d0e04fc2ee800305ba19147568d1b07d61f7a322c0031ca104fe0018cf50e1a04fc2d4d6771d7d04fe00680f10006103416e870d0e1606c4ae785a90bee13445d6893d027d16a600680f12b9e000c20682dd0b52189c22484d1175916a600680f12b9e000c67a840d05ba16a449c84d5175a112427986448b5303c41ac853d011e117c0cd8bb71506135408080fb1da62e1c50483370b510fae95d88350fd9003629e854b001a4e8c27083ea92733b7409b8d26906324dc788482d899e2eb21f5c3eb001a000c67a84f31d7e4e8c76184cf101b2f0c3248bb68fbf00cc60844f38e1a59da1f5c00d2746000c67a870d09e611741f585ed0cae19162f6870d0e1606c476e8d0f0b9e18441f6c4891db50fae22f845d05ba0fb43ef8bad07d60b742d187b90c8a04dc6ed46459a26347c3228d028fbf000c20684488c8b016446e84890c8a34344398d248f8b122c6a84645891633fa1f6d3a30006103416e8f23057217cc1f68edc8b533a1449b870d0e160d841b381b10bda173c30b8613060238ec77382d9172d13ce0018cf5126e0b745d5840d0e1a1c2c0d884490bda3c42006c00319ea35e427995cf001a2edc26783d51b0513ce22e845f1afe04dc680400d8006103416e835906ce06c4ae7800d0bee17b4af38d8307db1124806400d881a1c3438585450a9600342808d8509ea25045d7813fae9a173a006cd790e1a1c24244929b1b01000e16e870b000604fc300800d0bee4e8cae786b705760fb42eb83f31ade13cc6c286e31b0d13ce206870d0e161514384854b0d7213d4418850112822f2c6b493610cd636021f6c00d0bee1c2c9d195cf0d6e0aec1b3835905ba584c646870d0962195c5f3400d827e180400182dd0a7a152c2708995001a3a6c315883326921da46ce83ed09a616a46b943ed9d36152c29e84e106b20d9c2d48d7307da1f7c73843ed82ee282c06d816b1b85003609f860100060b741f6800d09e620b441a83f325764d5401980d71a0113ce300864487db04fc001854b0a7a138430082dd07da133c2688d830b524cdc6d8932310650fb609f89950a9614f4270860100060b741ac836712722f0c01f83ed0b520b2c0ea8b890be613cc322c3f31b0513ce30083d9105a1a7c41a883307e620ac95d86451afd0fb63848bc51786180420687030a8a152c2818bbf09ea13dc27984ef1b6233f4996883525760fb42b2844b0f9621d4946413f800634bc20685450a7a152c74a87c509c23b4c267813f101a16a42818da909ee2efa406ce7d1da60d641b38d7d0fbf0b2c14f8b888f8b34bc16e870b0bee4e8cae786b705220aec40640039a5e0b7401f800327460f548d48291101a1f7c3e28d6f03f235a46b68bf9034e26de6bf86811b011f7e16e8d2f007e000c9d183d523520a444068e711ac607e47118e49034e1a0474c47c585ba34bc01f8003274617dc1ea91a905222034ae787df09a21f849a487c5136e1b8c74449b7881a1c3438585450e12152c2808e8709ea4fac4db8cf315024d843358e828f8b0b74697803f00064e8c1ea91a90522203430087df0fc24d243b484d10a161f140fc90f90dc63902406ce951afa39f42688cd30a1705b427a92a7101d000e01f8d2f05ba0d6429e83670a9613840018e951da604fc2858da90b520b2c0ea81cf0be62f9a2d4c03f06b214f40b9933301ae0662285ce7d099e178420683590a8a0d842a5813309ee41ac0b385030c1e181c2d48e2f1da20c640d383cb196d04fe2f082dd001a35f470e87e10fce4d24975813f1b5213dc406413f807e0b741b5835906c214f402f8d2d02ee38bc03f80d701b610ec25a81991e2637642768153064e2f4a001c00301b63992006cf23057217cc5f394268007000c09f800d0a161bac06d8e6c8a170b74300854b081a151409985030e160d84384836705fe1b8430c850b03f23a0c6188e448a17387c71184cf20d5003609f80030a9614f42708f3b001a142c06d8e1a8a1707e406d8e44801b1c34384800d21b61a0494d8dae801b00fc1b583610e12017c17a8177194e034406b80db1e2609a40a782910cfa037c006850b1a6d00361ec81ab00b634ec6b68dc31a2205ac0064f3b899e134c6ce8e231ae607e40b98ca71ce104fe00189950a9614f427082dd027e411426784d31d3a36746b98f3b02ee) (q (ReplayFast.packedGroup 6 0x446c4b04a8592720f7c5428bab88c2425a542c3df1df12a063bf92511d7a56ea504ca0909c124e622f845d127129f694995a694a31dfc92895bb09aa136a524c3df07ca15ac1928a0989c6280e34e80f128550c961ef83e5064914d63c38534932b1c242c3927a92830f8c1ef954908fa190449ec08f1273544cad34937899e1344a15493387be4272418c3e307be0f942b884e12bae11f434e8641011e56ca416c2ed281918ee31b863b04dd203e2d995788fdb185ca2242518bc600e4128880a8dcb03f407c8a848c3f2e2453e80fb1405142e030944288570e0c325855b0e2910260b6832087fb06744f443f187e23fc427c90a687e313dc27a8ffa87db122c7aa42dd89825b8215dc2bb215610b484f42bb886a10a4850422badce2b820afd07503f641b209fd18f03f6459a097c03928b1000e001813f02be04bc26483f0825f057c09f82bb1cf2000c52485fd2c520a4416e854506c20d9c2a5812f1d76338430986171d463b14280830120d6142c6d28d391af104be0af813f057639e40018a4905ba08ac9d18d7902da04bc760861b0c3a18647518a51101e3b12097c13f02be394409f815f000604bc3408ebe8457057c09f8003149258a414882dd1d8617541f68ec10d0208ac75f42bb827e057c00196290bf214f42a582bb1e4613941f8d37b1c3239421f6c61b0c3a18647518a5107fa3b121f5c6210df9057e001844300060d642fc848506d610240af842a845704bc72841ab8d023b7a09fc1ab000604fc52486190c3e0fc4115812f196508ae1f68eaa827f04fc11581ab0c4e0fac0014699870a4a04ad3413f827e08aa322c43924c117761959310845706ac24c80030bf20f7c386870b26f638641159361196516a62cc873e8b4b393427a8e6884571264001937b1c3206ac65980030bf2292430c849926f638640d58627045616a46b693a31e461bf2115c0030bf21424524861909324dec70c81ab2c520a4416e822b0b4916a600185f90a1212649bd8e1903560b742698e6504570f547268e451c3608ac73445a59cca17547268e1b1cd213ce02d83fd8d264fac9bc86a68357000c0d5844507e23b340978e54835713cc24c80032c5201349928d0b035639342d2811d00fe017440683fc8b4b0d641b386b3059506ae001932504b217e42a583d5035513ce00183e708723b8a1f8c003090a19041b5835907e208fc27980c9101913ce00184850c820dac1ac83f1047e13cc06483fc89e7000c242864106d60d641f8823f09e6169475744f38006121421c84f28b4b0fc43208003090a0dac1ac823f0006169421c848d019235122d2c003090a13ce059825887fb122c6aa43f18006126470c937b0b4a342cb1483df06d6153c29e854b0362033c039825707f90fae9889628845707e4a0d41ab9e464f5209fc0030bf2013429e854b265101be75384891da100363408eae8007000c0378ce11c9a01bc0018ce1001a126467a870d0e120fac7558683027d01be006800300de3a9c1f886871d5501be03781ab04560fc43868bff1db50fc6006849919ea13ca115c685001906ae037800d093233d476683eb1ca901be1f0800d093233d4386870b0a7a152c0d8806f03563a54768845d0c36173c2fb8ed309c2133c24c85450a7a37642cc858f19c906ae343800c80df1a0c006c003001a06ac320822b1e3201bc753422b845600341f8800301b639321f8c2dd087a1fc47b5425b8f72374a115c00d0d0206ae001806f1d562fe4726413f9cce3aba037c0db00dd032e99e935480df0b7421e80458f72370a006c70d19ea16a40018ea319c23aec41680451cf2000c7518ce11d76003474885d705ba1c34384861b019619e4728822b04b6346c7158ca50fbd01160018ea319c23aec0228e2b00de1a047608a4b1ca101160018ea3008a3b0c748813f19c23aec38486810bb904fe6708ebb0c0606ac2eb83d707c20b74386854f0e160db42a2853d03621a6479185cf1d8a35e430d86931c12491c760404580063a8c6708ebb07c21c3438581b10bee173c30d882c801b33d409f8d1b008a3afc00686e51d85032e0fc8e51034e38aa022c70d2dfd00367488463001a1a74748853d0a9613842678ce6801b3a44231869d0a7a152c27084cf0c963022001c00319ea0fc441887ed001a346c02281d31ca21c240658d490922177694a8ec0827f0354728400d800633d4006813f07e2177475d864510621fb475f870d0e1224cca1382b91cf207e47158e510d023cb4760493388c63b0c29e854b1af213a426a8c090c96339a418c3eb1ca120b63408ec08fdb0fc400187ed1a3608ac72847ed87e2000c75f8213027e177475d85d705ba0dac1ac808f0066118c3ef823f0fca1d8406795691a91191638687091ca20fac75f86811d823cb471581f90c891b962fb94008c8b0f5473c45dd800633d42f68e370bda0fc409f8003081a0b74386870b03623afc3728ec10c8a173c30986171d8a29442ee8d1b019212446a445dd8bba1f7c3e2c7e126924faa322c3f100063afc3728ec1027e17b467a87090c8a3ab468d84630cd626ca322c3f10c891b96386861119ad0fc6386870907e2399c1f887c51caa1c2464586e48f8b1fb40018cf509e61a1c06787c48fdb000c67a84f307e20dac1ac8709101a1fb4047823f007e4a540e9480d8e1a0dac1b087090cee) (ReplayFast.packedGroup 6 0x11f21f2c3e50cad344689981f722d1264e0678054912f264c28d88969a1f1dfc686c8232479342e1cf8e589787117c22e8efe87c70f8c1ef8bc29a0725648614cff8b8e16e432c495992b2259432689ac99fb0f8c1ef95b099eb09ec1c4946699e7424c77e90ac9967000c11d48b3996622ca48fc57d123d24662e385c1123219da4cac27513292f0e2ba8bc299cf0e2c1e54919864a2304489490180fa12da476c90d123223b42e5837f1166211c480890d07c60f7c0588575090611f4320849908e5243644281a311ed23064dc88c11219338603e87b899af0a0cafd4ca7874e329a669c66f106d32ce2e58918994f1ce4a85490d910a14544864ca583760152645c40f092531260478e3098635b7c4114c118ab615644d64c0987560cbc3698e1307992ffe2b884e897f3127c225942e97cf000c7b34bcb8d663a4a5e2c6a11f452ef6014801707222ef25e1c0b108f92ef605796c3025a064a5dbcf0d1e7111ae24f846a975b02c47db4a85833a58ca540c2011cbd29f62ba952e94930a0c1d58d8c94130de4a6a49c986fe1e9470649c5a4fe06324d0c3792b11227644e80fb012e222a44ec9a101f622724dcc07d134d26ce18c83bc934b0c944894983875651da499c7db102e232e2528590918b15f493746a98a8e166a192c3251f5212d44d3442784ea4ab2192c973064a109c25a8998884f25cc1928427096a1ee2192c919134e167c2e385c10cee16e4192856f0d52232c32b83e1118a26cc90c920b09163e0a465c5c70b7224cc1f2c7850cb10c962e385b907c60f7c1f28325126611f40598658918b19ac48f43258b8e170433b85b90cae24043248325134a2362192c3e50b3216144dc859f1202159432485770e0a05f4ad388630dde2434192844b176e1f8a1f2c427134e167c4dc85c70b7214dc2b5856d0cae01f439e86e90dde23141f28983033a22721f2c649093e0f841ef91fd17a20f92462c3df118a232c324849f17a1269624f89a49387161428049b987c20f7c4d384b5089126ce324890092b319243258958934f25cc47e49a3a30a438410b8f1a933b0ccc9b84995874a4d624b9c99d12e6036c4ca842d133a0f7c4d19178932b26741f083df132a036c8ba4995933a25ce2108973132926764ce842f0866109421083e112e6036c8fd499d886610941f089a3230526561f083df132a478421a91de932b10b421491e8919b5d1c48948c18b122a021f2c3e107ca140490e81a4914f268428d889c884f172c2e385b91182109c2b6856f0cae2314324849f2159109e46085cb0b3e109c453899d132a269c2e385c107c20f7c2cc84490cee161437489b3119a122486349b38b8e170433b83e1214a12347a686a90cd62362466c48b09123d4c35484f51199269e2e385c107c20f7c84f8599089219dc2c290af0dd242c427a89c48d530f7c1f084490052005c03e80c910761bbc354499d884e23f2499c56d2a91230625a84270b96229c460856f132a26742e385c11266269c33b95b6926712d421385cb114e23042b78995133a171c2e086770cd6377a453c17f118212d46a7442787c20f7c45384271a3a24ca213c3e11ba6109c4d18dd8926724cc4d383e113460aea4d3c3e307ca164c2ca85529267229c1f084252151229e49983e107be229a2e5c5cb07c20f7c4d189a7212210b484a49a78b9610942e583e1134610cc85049a3884225ce2e085b90c61229e2149090914329f4add41afae5237520d6c1ad035e1d22418c5692986569a2e5c9a7134620c42e589371371172e41881850052005c47e83e107be12d403e81290892269c2e589371142167c7cd816d0dea420a418ca49134620c4453857112e52696335921892e7005c0148025003e26944e485c70b7256fc32b86492c29250613c92489063268c453853710622a044e148a787be0f94504483187be268c47e83850ad200a400f8017004a20c425889a51d4221b43ab95bb01e2139c35989731c5201f44534831934626cc26485cb070a15a40be87050b8e16e41f089411062112c32b8ea10c92218c8fe84ef0fc526ce4d185771492160c4e489b315030f841f29592936715fc4e149a38b9615a491e89b3134623f41ef88230efe49446af95a7011e1904528c4b108fd26ce4d389b310461dfc9288d5f08c6569a4d9c5cb0ad248f24d1c5cb0ad226cc2c88577134526ce4d383df1046294454089a093470f841f285910af215f44d195931365269e54285cb126623f42b483df134e2a04411923d1759269e5e18bbd0b9624cc4d389b8978723f42588a84977b172c2b48bbd0af616444118bbf8efe4944add84d309b5269e4d389a0977b2a142e58933175a23f25dbc4bb120d269e1c28569108e3a843248531298524ce4d3893307be164c2ca8dcd1b9649ea5d6c3850ad200a400f8017004a12c4a6389a4950b172c4d3c3df2125172e2e588fc92c30e1c1e84941937220c44d3493987360ee22e5c4a509320f7c1f0844900fa172c49c856d128124e62e385b90cae06140148017149204a41c283df12721e1c4378ea11342227407d89371f2d24e66af808f127236b4542889c92732a144d045cb89320e142e385b90052007c00b83df004a229c2e58657134a24e4750864910da47dc3ab86f52b7605b48dc45cb8b8e17042dc85cb07be20c44dc8dad0f0e21bcad388190c82)))) (q (q (ReplayFast.packedGroup 6 0x4ee00b80e31dae010c75b85e90006385c386870b0c2224bc5d986f30b9e3ba42e885eb1d3e1fac6c3813b0fde10ec47b413b80724aec3c8812f0d420712071c0431d6e1514384854b085a04ec77280e31dda140427a866b19b9038e2f480031c2e038c0fb81aa81c704ec77280431d6e17a421686010006385c2ec86e70c563ba441a88330f224d2427e87690922361c6db8d5902ea039403280e3035737f4720413b80863adc2f4813b1c8237f400b870b0e1a010c75b813b1c824d8430e81b3085a189c2a2854b1dda140427a86f72b8a17d46688e9f09a2361c3f68bae827710b40018e170bb207dc02d813b1dda55d49eb93ea8277016c0018e1703ee10b430085d927a6078c41982d32692184a021c0031c2e010c09d8ed703ee243209dc0430fda361ca198eed0bd2000c70b83590a7a0d9c2a586150de63ba416782a102763a7c27484d518e625bc65085e71dbe1a4c2f1880b109e1d4432581c68277005c6c380031c2e3ba4150836706b20b3c386870b0a7a152c2f585cf09ca134c4b74043a8663bb42a2836106ce152c09d8e9f008636dc28284f910ae390418482e1191e10cc88f8ed6808704eca198eed00864be476b40438006385c74f85e5007217a438585ff0866032c1f993371dd2361c41a82bd01ca05d495d8d4b025e010c264969711d904eea1981ab0c46185448c8eed1dae39046db84f905c204ec47e86f6835750cc77680031c2e15142a583651dae17640d59575106619fc48c8db70a0a4f1c42b8e40923317a4489c041221d06ae1b28ed7086a3b2403181aa86cb1c3438585eb06ca4b92486d3cf1c8123f692f8d868bd317a473648d9a79e3adc6f3878d802e06cc386870b085a109476b8e9f0c2e17ac2e746138c321c2c38486e109da104421686671dad06ae3b38e6303563b922f4c0db1d12000c47e85e90f1a3b5c37f8ec90c2639040d386851dc9184e0018e170bb2180c315883510661e4433f87470462361c6db80e500be107c0b980e31d6d17a600b88fd1d12000c70b870d0e160d6429e83670a96236472081f5125e243477686130b9e17a4b7c85eb1dd21384806490d86c20d9c35c83012685236606a958511b123f676488fd085e3a7a47ecec911fa153c29e8de108523adc69a890781aa120247ec4351dad1fb60018e1711fa3a243c681f51c8239b4ac280d50fda036c46c8e9f085e3b2247ece6d2886018c06d805d1d6e3b242458d5891ef142c72048ed9d3e3b7c0018e1706d6153c1ac853d1a52090424182172af5236676f8ec90006385c1b5854f06b214f42408d290482118410b8bfc8d4b005c1d4820705063804a1c818306ae1a9401596d72c8923561b18355058d0136026848522463d9244bc89715ed23360dd821c815b005c05080ac9197005c05490529183005c01e86e580560274093461f8dca187a453ca41114d22e600b85f3126922ce00993b4914f32e465f851114852276b6e8b50912f29940d08aec911729940cf89ea910b0ca48ae47c386e6538a00bc9b9002d171e4368817247d16e69278c2687c7081c13b826e87c30dcc18d83b8802f25cc00b89a4864b161c3324017864a005c47b4325864a23f445983e11182005c48f858b0b8e16e41f186570f8623b4057827722451f0e2e385b90cbe005c39f8d0287c323041f088211052493c3ac87c32c3e25a23e1cc272616273a1f0c8c1002e15ec2c587c307c65cdc2c8873f07c11f0e60888ca864b005c192890d12250f8e25883e28ba70ddc49c40cd891242c200bc7c30ba6005c1928913119a2214b6180cc8f87174c4b98ce08cb70e140c845d39166005c2e9827b0b8e16e405792b30cae0ce479c45d3802e09ec1c485c70b7222cc05792b30cae211400b827b0b8e16e405792b319ce2ef441e86571e19172e7a790af0922427a2e0c32726190f7e2be8e3c831f0e843e14025a0d2431c1248f54803f02bc11c4017803e255419289132e8e256424c83251226005c012855d0b8e16e432c85cb12ca343c6ea818f135a023c67e4025803e0c94489802511822362012c3251226007c45c8959093215f42cb88d4802f0c94489895512b2005c258802480530e04ae3402592e6225a00bc01f12aa0c9448988a7002e009405d85c70b72196c014812907be17044458f9f0ba6425a445c5c70b72196c2e08f9f1dfe227404b895c8b83170428d864d12b91706326888a803f4acc00f40cd8a36241a00fc927064a256425b85c119fe25544ac8029003e005c01280cd107a04b419a9371018d17061c5948b064a244c4608cff12aa256424c89190b8216e4014801f002e111c06b883d03a6500c096826d066a21544914cff92b215cc06b92b090ab21544d3cd1103ea57524a5cefb20a2085c85149478c9639ba493c0db12b1248e49189471296249c32589998afa39ba397c3a70e5d255603e895909320c94489897312aa26642bd87b90b2d25664d3807d12b233fc192891325665d1a1f0c91907c242a424490c899ff0c9448984a512b233fc48c83e1213e42bc24880c91e9d33fe1ef8cff08fd25664d383df07c211242e385b90cb6347421083e107be501c00589591a4a47f48f586f50dde1ba42f291c917a20694bb380089a4b171c2dc865b1a4934be3268e6e9a4b256490f4d1d864a12944894d1b800637dc2678e1099670dac6594d138166) (q (ReplayFast.packedGroup 6 0x71c2fa8455285a13243718dbb1c2a0b640f8879d0ec61e64a2b879f000200140298d3327be383c3408e0b24e24e7468441f183f24c04975832307621cfc2c581f10a461e7c20fc4ed281d078630181f900060b5c02b8d3d1bee497c6b2944b0dc613e470a403180de0114001854f0a8a14f42a584e9006237cc6f581f903c210242d18d8f05ae015c69e88dd1bee10d4216800b0f3e301c7318e0f0d02382a0f0c0031be637ac0fc81e11b1e059c16b933483c3000c708836706b20b24313854f0a8a14f42a585a309ca35942698c5f085a1bf420f879e8063011403786270862168c20481e10dfa107c0188e3b09a635a20f0c53d0a960d9c2d184e50812000c1ac82c90c4e317cb808482806301bc301804508621104274800306ce0d6416487030e12120c9e98c6518c620d441987910cfe07140e080310706192c00081e103c653ec100866d0a661e9a241c00306ce0d64164836b0a7a152c5588435085a01047518eb1277e398c0b98eab09ca071c6bb847509a63464120939688630114037843100c6189c9dd86fc88630114218806e888307ec0fb8e1e886310c43dc8dd31b8e36fc38e8d8a886315142a5850306c20d9c17f800306b20b245f68ab703f610c4216816f1d62389c6d0856305ae143c6264431885a142a037c045008615142a5806f08621bbc37484410812168c282911f0906142c2ea87b90852036c27e45d59b8e0a746f1450b9d620a7473a4483800636ec6fd87b9085216d2220c06f0862010c2a7853d0906378422080db120d11062a2853d0bd6010438687090cb211042cc827b0e7d120e1b3806f008610c43748361008a1bbc241830100060d64164870d0a8a14f4384854b09c2142c62f8b8918ea312c1cf85d50c82179c69a86590a0217a46378c530d7e0c4c74345e98e7a31c4256857d292e09d461145d58a9614f4270800306ce0d64164854f0bd21752285c36706c20c0400183590592346c30984cf1d0a38ec2858ee68c270d9c1b083011ce2388c2858e9c8bd331cc3248c6701b611ea2eac54b0a7a1384001836706b20b2473f8e971dba382c71984cf03ea2e22241c00306ce0d64164836b0a9e15141b0853d0a96185c06a95912b0a18c412083030bd6168c270848308124ba42d28e971a4616a42678edc8b532f7454b809718cd16962d2864b0c922f6a2d2cc6d0c9a2f8a285c1f5170113f673c829d1d8510c603780450086000c1ac836708621bbc16444318086011403784310dde0d6429e854b09fa17ac0208de1285a13940b98d5b1e3d13f61b0835907961ba4377850b0e121cfc2c580031c8a37bc7328e691b8639240b78693007209449d981f5084a13f470d44318086011428586e90a961514282836706c20c0c7228d97086239a2285c6ef000639146f7829d1cc910c616d84f91899102600184091be6384414f8d6488134d5c14e82a11add0d9630b959082eb0b6c71f41558006385414d8d8480df3954022817506ca01bc0018e071cfa38bc0fa93bf002600f40208d7d1d2a0a6c52d878f0f2619fc9a49301086205542858ed505b21022285c4ed083e3a9c212843a886339f40018e071c5e07d41b0836705a60c043cc841f1d4d0d960ba80031c0e011473e804306b20d9c6d4836505220b24163925f007a3a5490685e5007238bc0fa8057038a1e3c33f93730dc63b521b2cda902ea000c70380451cfa153c1b0853d06ce0d9414e829b1da635f492f803d1d2a483417f8e2f05ae036c06a8ebb1a3e11f422f8b2686cb05d4022836500df069c06d93cf00dd0d966d48e7d06c20d9c17f8e2f05ae28ac0b18dd882eb011406d8ebb0006381c73e83590a8a14f41b38dd902ea05cc1638d7d077e166414d858f1536061c06a8d1e82eb37642a287b9008a036c75d80031c0e39f41ac853d06ce34c474a859902f6163c92f82c91da60a7458e404586ca036c02281751ca906ae4458af6808b0d9402185a90862386c02281772aca443a022c50b03560112285c0170a1601840d9836b0a9e0d841b3854b008234b47468f0889fb4f3c726443189fa07dc30184310baa18ac41985e926921c346038e4d1a0e10ec30c85a48bd317540eb836b06c21c24730826b01c5175621684331c9a39246038e631cc21a0472d45a981b60d920d5c1ab156113f600180db1bdd10c637884e886cb010c0ba843106ca3954728843506ca39540018def0bb2386c0fb86030de21bac3158e651cd220d441987910cfe13f49e38d6d0b46365a274c0030bb21754708443182ea13a479a8e55002e3944385870d26c21a1c72d85f11c9210c402244e982ea13a45268e5489d3010c1b2c5450a7a1c241e485a8838f14f42a59272835715142a58dfd0a0a215a037c06f1d7505d637a8042818300e4060413b8cde19ac62040e38cde30da021c0031c2e17a40218eb701c63b5c09d87ed1b0e06ac74f85e5084a38743f0934911b239040ba843a8357038c76b85eb02761fb42f4853d0a96010454a942c8277038c76b80431d6e17a42a2854b02761bb40ba8501035610944898e9e835736dc776836106ce1e34720830905c22e6209dc0e31dae010c75b85e9027605d637684f51dd904ee0718ed700863adc2f48baf02763b9430381750fee28340d58e4100b607843848671176906ae2a2854b0836140a0bac43b0822390402c841b1b6d) (ReplayFast.packedGroup 6 0x19ac251921492d3262448cc73d11f30ce448c441d922a23a42e185bb0366007446d831912d223bc198891f12e601f447c841d0c6218a48df80db0852471a4b9c5c30b7606cc0d8958110a925a618c8379072e538c4e487d31206493c2b592672a12246a4b2c56b24cd2576a30962e85cf1afc17349598736246a4aac3ad0cf524d6706926907c1249e45780f911d1248e45788e92cbe245243fc88d1152597c43f478b81f603f445d476b8ed61e2a48fc14927cd21ee43d94ac92335d949c3491386fa0674b2e490d8b1259ca483c90706220c344484907911a0c544b648fd802a009c0db81b105920b1c359812891ef12bc2cf41e38bb24f4c0f1883500024002476c64b12e9237632588a891b341dc45cc2172099215e0d981b12daa417a173c28105cd21461d4820704de05fc1c8836f05120a2c3ef80a3016a00aa24bc49f092d177e36f85890bbe102498e482584de0c84134480b90aa248212dc2830d4a1c2c0018cb304b60b223f6cbcb04b2558a3f5c40d0972140238dc7370e05121e383848709121f2c43a871a8fd30de4a6683ba8fbf081c3ef47e1840e0f8c13b87df84d24a1445c82388f4f161c39d83a70c7d1e7e1bb89c50ba51e663bf92512c9d1e4e078877f2b751e3e2728cc909c11e362dc87d28eeb0fa4232476387361d460ce83730ad259723a3c77f24a256ec93c87128e0715bca7b46e58836513c224469585e24352113c227046a0dba309d2ef0d261e3c42886c485b7161c33e42d785b60b5c8a145ffa0420b64807407b893e20fa03ac07b00ea00aa2f4c03328b107c62de832b050616fc2d981f08bab1214b76847e8ba31b4c6d145cf840e4a641a8823a8b3b01a497345638ada12cc2ce454b9bfe50ea299c141028a02b227dc82509f6501200bc01724b1142e00b951c89fb005c97e44e9802e5b32241c01726b5110600b94128863005cae2441f802e57d2204c0171db10fce00b963487d7005c7874367802e4d921b0c0172ad90c8e00b8d568643005c49a425b802e1fa20f8c0171d01078600b8e72838f005c96741c5802e4b420e1c01729bd070600b94e682ab005c9ba412f802e4d82037c0170b9d00ae00b802a809f16243688664808b018c3ba400d80821012002c017001a04bc00281b300de189c022870d0e16055437e86212ec2173c0e085f10386013c74186811cfd070e384929482ab005c0d9870d0e1617d466d936102aa07060018e7503f637ea0aac04f1d06391406784911a7d013e00181fb1c1e37bc06784911a65003600293cf002e04bc0e38005036601bc02280030e1a153c38585450a7a152c006879f0c0205540e081c30c42173c34a85d108124e7c41993490ed210446c7804f05fa2a7a0e1c54b0a9e000c2a2853d0f3e05542808bae83830014006854b0a9e000c2a2853d0f3e0554022806f025e071c313835906ce070435c850118c25cec37e41c1800a00340018045025e071c0d9870d06b20d9c70a86210d2a0b245c24155800613b427a84f71c2a32ac6c7400d808a04bc0e3800306b20d9c006925f058e2e1400b8045000a071c385870d036604bc00685f50b9e497c2a585450c4214040aa8e031cea0a6c6bb415582aa3a1a006c01700de0114002812f0366189c386870b001a17c41f585ce801b011403785d9000a071c313800d1cfe3aac76e8601273e0a7441a88330f224d2437e81c50ed200046d5841109da32aa006c00306ce0d6402282c900de1764002812f038e003428584090c024e7c025883510661e449a481c30ed23df400b81b3053a349c6d8806b01ca05cc372400d80060d9c1ac8045059201bc2ec8005038e07840e08bd90f2232cc41a8f35273e00320f0c1c70c96318a097c1c700de01140f081f1191a3df412d81fb21ee4fc42ec86011c8e4e7c148883510664aec9a4812f0ed21324191832101aa35b2191c2311f010c863858d831a021adc3ef85ef1afd08c60728173007a352a0f8c0030f7236ea0f0d3cf0009071e002806f038e01bc002842d086a4f3c7518e631d56003479a8e4c838f4f3c55841758afa218c436924f102e1c843428590808721b43ab84c680630c34b164007a866140a002c06f008a010c3848031000a176422080070b461b8c0ba8e3f1c3e35a42ff874702da0fcc3c987911fd6388c9758835076201042fa862b0e7e50b4216858b0992389c20f852282eb001c2d180050882180c0ba81e11b8e1ee421a8bed182e285a0bac36706c2001c2d1800306b20b1c3718301000a11040ba81c703e208c421a842d1af235dc7318c07136d08c63dc8d6083e3180c385853d0a9635cc27184331a7a4a9435b8c930bde19246bf41c785b21b8c6c241758c0617643a3816d05360fcc3c98791260220d419093d305b210d421686e31d6a3b1474e8e63180e321a003c0050882001c70f8d9302ce05d46b4925f1c4610cc52741758e8e0a6c3c9930106421b8c0ba4007800a11040038d99038e35bc37190fd1d0d07866b783f31ce1071e92f8e7108663df2003c007038e357492f8d9d08663e020e3c74702da0a6c3c9930106421b8c16c8db2800f17642a2854b02ce0b5c02b82311a7a23743cd879d085a1e449d787470dc61414003925f24c235da003ce9d09f2001a002c0031bd6180c6f981f90a9e151429e87090a9607846c785a31aca05b41f98df70082))) (q (ReplayFast.packedGroup 6 0x167a3c9c35107621f7439b8587002a009c0db81b111fa1e4c37382cf287604a23c9c7370b0e199238fc5692de6577c34e87d50f260b3217fc2ff123517362b497530b9a1e9217fc8af05fe245418583b10fba0ddc1cd885d0e3e233c43a485d915e0bfc42e8914919f15a40db81b10efe494438995a70d3a190416682c901e20e340c8808f1212233c7508956921312cc4bf485d86160ec43ee81b3036e06c4484858112a20c0442e971111ca1a74a328e3c92a323bc18988da8e3f1ae438f858112111e960db81b10592280c16342ff922a22bc17f83b10fba0cdc1bb891b0736254446f87a5103125462b481b703620e34164869d141117361c6896685ff0ec43ee85c30366007401385cd036e2544370832b11fa0d440a882fe92a322bcabe89508f3f0e6c3cf495f836e06c407880fb059e1acc4df495187621f744a888af06ee24244ac891b07721f4c9278da711dd1e7e1bb81b7036215a445b92dd0f3d25460d9832b135a0c124a7d327077925362ad923e9287408c17091b2926b19842b5944c92534514b50917291b31dfc26348b991b23bfc45c8ef691db22040d1890e91d324d41a39472918f0a04a3948bb8ab655da45bd5d907710ed61bb83b52b9122d612490e8914b0e5c477488d8afa1c8242fcfab1de2085c7e345ff8706211a14fc29f074622341a881b703620cd416485ff10be06cc16b86e307a517fe19a81b3003a009c0d8814f114a525216bc8b505ae17fc80a42d785c20b5c89948b5a2e20b5c810485f853e22341d1892b06a206cc0db81b1066a0b2442f88548b5b06cc0d890ef0b5a45ca452c6ef12a1223614f83a511ca237c47483a311de236c0d981b103b206ec868480b9eda3ddc1708f408f1708049a94359aa1a10aa14fc29f06b20f443c5829f0dea153446d478b853e0d641e5454d836606c472a8def03ee386a23dc8cf12c619244ab43c5866a0f2a14fc1b303620a7c40588df08f60e1c1c583c50a9a1e2c379841d111a22d23c5c1b30362107445a878b111b22349a3478b803a005403f88b7114a11147c988dd11da139c3c588c68a9b202c23d83c5292911ee46f880b053e19042dd8015036a00740db802306de0f442a6853f02fe15440ef80bb01ae11ec19a88b70de222ec03e93d5285922ee6e0817f116e0074013832f029e23746b5815d1b2922de00a802702f2049a405c29f07960dc41c3838b1176258c4a6880b07a622dc2e185bb036606dc0d8873d0e721ba44af89670602253c1cf89292b0225ba494c57d0ad225cc43a8823124f1c843418590901706cc0d8880a92330c3c86e48cf8c9619344d448bb853e192c48a48b5804e005409388b51252221c4a180f91f2622d40cf8886853f0d7c943892707160e1c14f83c5114b1074a4a888d914a223445d48a592de009c00a8127036224644528943119e03e4b5d491992e2067c48c88b492e306c4b5b888692df22dc4af819f111125ae2e485bb0c5219648cd4955836243ba446c971033e223214fc29f0b9216ec32c916a853f06cc0d8829f12a3215446d429f87a617242e185bb0cb21bbcac08015004e049c4a881b102d2223414d829f224d25460d8895102de2232493c5c90b76249a4a8cfd31fd20a747da49278cb241da491c9c70c96257a483c1b5036e0e24b8196fd06dd240eb72890e883b1f7420e8015003a227c03f48d1880e138a44fc4b5270d21feb818d1504711f7620e8015004e25dc3ee896d112221fc2b59267131a57dc335889f2956049c45e80f9120d227e4c485c90b76254432c864b217921fe448898912da16ec00a80270b9a1adc096895513091f7643f889f11a225dc20e85c90b7652ac32c87dd134a22223eec56f24ce0de432590c30fba42fc38886f110de421c3ac831b2bbe22aa3eec64b0362415c1bc829d0fb9227e43f856f11a20de44bb9267113d21fe4688977083a16ec00a80270b9a049c49386b710fe240c491896e9207240c07e88c781f2231a481cfa30d42240a493c027083a00540938907083a249c44049078ad6499cafb89771f4e3e8448389751f39241e4bb81b11f1e15ac20e81b30dea1bbc3748f9524ae3e8c48389ad053a0c144b549ad803a009c0a849758b9216ec34286811f363e7c259865691a325dc20e8015004e22a44ba89ad024e234407c89b90ad6499c4e595f70cd63e824dcc977124626ea4d6c56f24ce26b24bbc977137226944e249cf90d621bc3d68759043e0d241db49a591d215bc933831b06e61f764d289590fb927164dc856f0b9216ec0d8896d131252ac4a886590c96499c4c695f70cd644940dd892c937325dc457819d11e525de20e888092ab03f45e2489f92da49144bb487f883a21fc44f46658b92170c31f89550cc924662e485bb0cb206c445d8919116e06ec89549b787365a14a7149ad92ea59944e549a592b252b448d497f8ada526a4bed55b0e0125ce3bf92512c6e49ac827495d861a257242ec1b3036e21724b4c9150c96237a48cc8d10c9622da20ec969083a24644964969883a25a44d2833912da17242e185bb036201f4318897d0c5225cc39b85870e06167ca1d8563117a036c06b898512fe195ca43823d12a125ce2e485bb131a25cc25995f712fe195c3358649244925ce4b9897c934b170c2dd81b3036201f4318885501b6167c9c3873712fa18a44b9c98d2bee) (q (ReplayFast.packedGroup 6 0x3002022c0450f3642e2022c045088642c42fc90a70c47122c7aa80cf20f517e69e18439217201162fc830b0c4e011492f86fc8bf34234022944300ba018c7aa90a720f6036c4ac45d98bf23c8a0d4c06312b901164b9905b008a429c3cd90b90c02188c2ec907b1f4a06a484687450fea20e431581f720d2069c86386850d0242c473181a48e8b1e6c85c8601008241ec3b48ffb221e110c06783ed216106a60fd9002808b25cc82d8fa50f3642e483d80410c4610e40d4908d03f6400c2fe80448353018c06a8f03019e3d54041807f0bb200d40d4910f1ff60384028874503ee24c69e790688e8b24c4198874527d220d49e990688c471e6c85c842d086a429c8588e630fe2188c0d2497581b642c24b9d07b1a2e06943cd8971a172259c4b7c6872161259e06d907a92c74f3c853495f8922429a4aed0a712b3122c858479ba786429c22285eb0f36511c863479b8912124485880d11ea908c6307805b04621e6c3f79457208e10ea311c681218d090e313824301b61122121c43d2162090c83481f720b6345c34381a48487069c31190c7048612347aa46678df6199c3804957895e575a174c2f105d203ba428c3832d961c523b1ca791c1a29ca31dc18103860d5a12dc3a904ee5544103826903ce1f844ab895906ae0dbc1c48ad70c760ea413b9551040e09a40f387e112ae25641ab836f06e221441f1825b14c609dc1038ad307525544571826903ce1f841f1866312ba2b941cd87631d8e27a4390957f0b022b7a4aec27715a60ea4aa88ae32cbe2b742b483e30ba20fcc570923f094a15ec2398823108e19043bf946115b656ecb1485712a7a59b231dc3a904ee5544103826903ce1f844ab895906ae0dbc1c4885107c607a411583fd00ee257411e863b0ba219da4aecbe70ba24a524adc3e9106125661d482772aa2081c13481e70fc2255c0e1818106de0dc4059808f15c62b6c2b2864917f21c521feca6307fa2b5a4abc3a904ee081c1348cbb07c504fe09f800a8fc30ea41a982890516070c3f0425b871a096a49fc589127d25561d09514883f0cac20f49519b3652a2113c003044d252e39c8c0892930c44b2b493f829259aa49dc0031f09247e198891e925f0e24b12492d833a57222e0c3a30b8124ae1958a4886cf0d741b34929800644322e8c7370ba117b62f6963e920f194c76747f1887a1fc247ec0031c150a5e0018dee84930dec14b4215842e0852123c249048d23be383949c8eb7160c3ad441f8752107a467d6db245922f6116970485c70dcc17142ab80060aaa455c003244d0d8619583608567000c15948a9866e5a3a1b5c32f21c50d9e1b58366914b0a2c34d4271874e1ce413848a38982138a44cd563090a2f2a443c28902824e523d2c38910fd17361d6836e85bf0ddc4ae401f8722007a128c57d108d078e39f841d03c602ec45e898911321e920f1c41d052206c482c81b320ce16ec00a856f077e49946fa81e306161bd437586f10656173486390c51292221c49d892b05be0b8434982512c96147484c893f125e102c25793aa83c70a440d890590366419c0db9089059207d437786e3216e431c16c81e3084210cc92f909890ff17242dd81b5036221fa44cc92d0dea1732449c89311e51f760d98955228a07dc8d1479fab3a4d1a38fc907053d0a9e1868281054d1aa61bb8ab28ccb1dfc31fc8231bb9174e4559535113117360d981b120ce41640fb90b685ff0cc4b1e42c386ee159c0c642b58b9216ec3c2865681770ad417f80bb115e0ec43ee88fd06a20b0c0ce85cd06ee174c39b863e8ba709c431f45cd915e02ec15a82ff07621f7447e8351071a0b0c0ce85d307621f7439b89590b99174e1d887dd0b0a06c4138871f0ac6174a161c2ff11010ad617f80bb115e0ec416186b90fba0cac33288a9111e0e5cabe83b10fba0cac1858377002a009c45188b702521a7415a466585861ae417f80bb115e24540ce83b10fba0cac1858015004e228c09482b50d3a0adc378942b0f3e19944af42c385fe22bcabe86a905fe02ec45782c3122919962c2866485870ec43ee832b06160ddc00a8027114604a415a869d056e1bc445b8eeb1dda0e5494342b587621f740db81b1059e0d4416183b10fba0cac15a48a387621f742c2801d0ad612f4359925725b21412354c2ff017622bc1bb83b10fba0cac36886e711460ad431f45d3935e06bc4b342b58ad20c2c0da81b10d520ad44bd8793072e259c3f4972d071a1904aaa42b586160e6c3cf85d3076a0e3415a87d52eaa494440c895a8d5315a444788ab072e1e7c1c686a891470bfc449d57d115d1e4eb6588188c7f49144e545cd83621c7c2e642ff915e0ddc1d882ff0fba0cdc4ac891b122a233caee42ff8176161439b86d10cc90b0e39b82708177245417f8587115e0ec400a8027036e06c43ee873720921e4c31f82c32afa02ec373943b02520b3c1c688a50ad25d4c46f40bb915e009c00e82ff0e6e161c8248159058655f41d887dd0b9216ec47e838d0cb202ea354d753111102ee2e18015003a009c0d880232876158c2cf8129017612d479092cb1126228c444840f12950b0e17f87370b0e1e4c013801d2092056438486a907621f7419b85c30b76167c0bd82c312f91aa6943853f0d511e4e1d887dd004e007439b8587209205640d98793066e23bc494885d81b6) (ReplayFast.packedGroup 6 0x4374899917100fe111421f81db0842458c1e18d4300b61f1215ec0bb0366236c0d888550dd2009a082c0bb0366236c0d8810510aa170c2dd9580820b0cdc08282b5804e236c05d82bd0dea1532082c0270dea0ad44b680270de205e405d81b3036204140bb82fb05421bac19890d11ffe43b4170897885f7236c05d81b3036243ac8a081f7233d0af601380bb07821c7a15ac0270dea10740d888db017606cc9a383b1120601f415a896912d61ee2082c8db017606cc0d88fab1f7207dc7e240278176009c060c7a5053d00d600a81b5003a008c38483ad09d1009e1e380c1006a236c05d85c30b76005401382bd0fba04143798631088a049c096857328d90af61e3803506620af217bc8db05f60bdc4bc40c1878e030420e8105006903061e385c3003a4b2c01a88db017606cc0d880c102f20382060c0350176170c2dd81b303621bcc376863121de451415e918d236246cc210860f088a0b4c27a80c122fd0f1e46d80bb0b590f0e46d80bb036606c4870913703ea459217bc31711210af608281790675041615e82910616236c05d81b3003a06c487791450fba0fd48d885e32886111421f91b3084245fc8c684cf09e503861689346806b236c05d8015003a06c47e690ef0fba16b401a86f30dda46c48d982a109a6178c34986a7109e21343b792f505ee01fc887815b2046038408242f7884211149aa917e849f0e8412742d191da23ca121c38f1ab502ee12185c90b8602ec13c867b04f616ec06d80cf0cb20b4490f922f091a3e1a168c0bb04f625a2121c5c90b8602ec13c867b04f616ec1e483c707860bdc32c847b01b603541218419250d090e2dd85c90cb206cc2a7824305a111ee4a28921124a192c3378d211db64a1a20cc551005a090e240847a817702ec47941e38c96174a05dc24303c602ec48a890f06f2156c20c84428bcb171c21544198832245413b857b094a165c46f4443a64e0eea121c2430886240c0f182b52da225a448a85e90bde198c2f245ef875a06cc0da8273819e09ca2f4c8e50cde179648785d3894a156c92a42439102068c48781e301771c6c05d41e392361794479839b0bde0ad40f18889048617a446e8dc484870ad4444841d11ba0e3c6ad85d283c723cc2f281e30bde005401381a30bd210742b78df501aa20ea0f1c91b0cd617bc479891b2bee090c20e838f03c64322121c39b248a0de44e38dc50c82090cb6845ef8bca23cc05d959d1236561c45745e591e6179445783770886246c48192448bcb110c2f285e9856a246cafb866b0b9216ec32c873f124648ba2f2c91b07360ad44b48dc4856b0ad41214443883a499405d443b97863be2121c1b5036202bc121442399e62f0c5d5441987322392206c3831036193ca4143ed8c96495217dc313063e223a17bc53d0a7e4a1a168c8fd1c6607d473f424387220902118c55b0fd1032e21880ca819b121402484e6819715cc0e2925680a74fa4b8d40458392142a01bc2fb05ee0dba012c0372172011484d843320f600dc85c80531a2e416c06690c7034e41a401b90b90c06011484d8039004a08c406590ca846318dc022909b004a17bc94f86570426115468240cd806e42e43428974804b41ec0128045006e090c85c4025804a03348534025804a24c210bc2892a5106a601e85a3005603a42824053834a036c4b74025804a416c02981a51a2e41ea029c03712e1009601b90b903ee009441a81a8804b0334853907b008a426c01c8037217207dc95d87910c0a207422a8213042e20cc33f8231034a203c01290b121e60354781402583ae1fc41688f5500a60092118c037217207dc022909b00721e4440e92bb0c9a181210bc037217206a6022909b0bae4f4a066d07b0c4625d201bd07b07da3e9401b80cf1eaa0334a2180db0351033683d80cf1eaa111c21f895c806f0fb47d280cd20b6085c01b9069008a426c84681f5081a10fc853871d04623fea206c0cd20b600dc834908d03ea0fb47d282170b46498c7fd43ed806e41a4066905b042e011484d85f9211a07d487b40cd9ed2429ca0381b1042e00dc8348045213603347d2930927460fb486584ed0a0e1784267843b00be03943f781c325761032066c443083218448638f69214e085c022909b09a200dc834860f21a63fec066908d00be03c4a0385ed071a432c16585e1050a0a0c9ec92aa819b3da4853803f221e111c06644199ed2429c98d84470c4642c2206c5e91e050fb6846803720d23da4853860f042e011484d93a32196133c8358e051ff5085e022909b0842109488a90a6804b41a4863802524e900de022909b07da3e9401b8de51252416c2068f0308323d5404189672162117c83d81a7218e108c04d8217034a561421f895e88471d843f286831c4206942109584881b035c0648f5500c242c4315840d27fe429a206cffb00a2011484d8de51252416c2f286172b220b4c1f68fa5081a108c1f887708c5700ec30b959100c24fdc853907b0922069c86343ed87da13b488f8e0507e10fb61f685f98dea433a221c6ef219d0fb60d98061007a1d2c22185a301ca111c21f802b018642c41f690a6888701843a586172b220ea48ae83030886111c21f90b1214e122c7aa8419883241ea221c03d0366018430b9591051200ac3a58de51252416c022909b01861f844b1840d084a141c5d78c610376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119c23688ff0ab615f424e83448e070dfc128446d92161454058846d2a82220a232c55b068b19241eb83dd07b611943fe886b068a1c52236c90b0a1a2412233c4670ab61c0c9699541011e02c4236470388ce1c0c482471f861a13ca381c5190e06444447d9519011e3d8c2ad846d014601d2381c57d0ab61c141ee83db11d63834431924f0fc60d2ca5645e3a2225464038829e8b8712842c844679106147c28d89050ae615f42ad870507ba0f6c233833d06960e6c3f188630e261a7447d88f52be64ac42f188fe88cf15cc38192b1011e37d447588fb06fe156c1eb94ad10ea1fec92884670e26170c47f47038afa156c38283dd07b61c0c3e987d50fb61f8c928881706861c4c34e88fb11ea57cc0d18dd711fd1c0e6fa88eb11ea068c1f046a5834623d2311c4ab0e8917e6b49881a8bdf05040a2829e88db0f5c1ed88e108da23fa2f1c08f0bf116ee48884718e3e11c4352850f11f511c623885bb0bc6263c4b2898688e3178c238891d0b0e514a238c5e3138226f4382862311921cec2c3817d08e226d49c384990b3615b44cf857f0bdd188e2f186228ccf1cec38146238e7a1c0c48e45e38bc61c7c33386a511f624144588de90c451c7e238890a8ccf11c42f186670aee1604a2989b48ccf1c7c2f183390e7a1c1c352817d07ba0f6c47d89170cce15a434e879a8e3f11c4352890b11f6188e28b888288e311c42f1c5bb11e911c61eb86a50bc611c422a873d213a1eec00644718e7a178c2c286a507ae42742cd87bb0b3e11c42018743133e17d47d384d32199178e2c285e30ade166c39e85850bc615bc2cc84990f4a16ec4c094ab12a619344c583d707b61594a61881a8bc716ec47a87a50bc609c44d888d7139a1a9438f899a8bc71e942f186230d4a1f12311c17d0696188c46147c58cd6160c38383d907b61534402849309461ee22f1c5e311a6159c4d547a58b0a16ec47a856d2a4d1e6e3f1960e8c570414015840109c516ee3cd86a50fea16ec2b794ab24ca499c3e293a50fc218ac011c0b7004516ee3d285ba8c5718ac4d845bb8d4a24742dd862b117d16ee0be839b101e15a42dd47f58fea2074419856d096652cc48e48338f361a944c889b10b0e1cdca1d851d133d2076352862b11f5203e31589968feb1e6c44d84b30ada1a9444a94b30fe918ae251862a8feb128c31588ac8fc31ee4922899a8fbb1584325945510e91f163cd8499096618ac4d847a58f36161c39b856311fd1e7e2b087e88c57160c1ec83db0c551d161eb83db0e89188e1ec83db093e160c31194ac8f371a941eb83db11f612a43a289168b771c1c1ee83db0b0616ea38fc64907ae0f6c25488308d4b1a9433f891d122e0de438f88ff0f233a843b8d68310c51c7e48b867f123a1c1c35283dd07b617a42bb961f10ea1c7c458817d0ad21f2a38fc6a50cfe2474b0f887524a217a42a184b5122e52ac05888e12662192c38f96808edf0de424f87698cde20fa3b1c19d07691d161bc85650c925312397c283065238e2295c3f70a561a7475291610c8224f4998471f8ac2241238ec49f28e11a9644f88f488db206c327886b0ffa11b233fc4b51f5118ee34e87150c823a92315d61f0c4719aca3e46058ade1662301c5650c921fa22fcc70507ae0f741ed85650fc61fe4324846c8bdf0f5c1ee83db0aca1f8c3fc94ba8bd315b496a45e38ad2159446145df8c92569a2e4c6491061170e34e95f28b771f3443d45ad870e4d9a2a8c1b12581153e3b18a688a9b0f6c1ee87ca8a670e14239452b8ae250ac26d80f110da569443044f386f23b2cabb443bae2256d2211c423087513a6083829e890707d49b9447b80c610fca21444180b610949f593e11a8510c61ba83b684e715f45ae426b84e609aa20fc3ab2bfa22ca20ec4f909ea409220cc20d04ad10260158127025a028cb5143f3872206621e3c561061e534a1e1c4f521490f063ed88170fa6493c1cd857d0ab6249c11843618e721cba191c73706490bee4208843249e494429540cb8cd648ba00ac015019506a600a81a885ef005431d42d1802a177a03ac01500e90af600a853283e300540f842b5802a1a9214fc0151195078600a88c0815b00540564017802a005a0edc0150905071e00a8440838b005421841c3802a107a0e0c015081106de00a83f2836b00541b041b3802a0c8a0d8c01503c1041600a81c681c300540e240c1802a070a05dc015038101be00a806e805700540154035844e074a013c05727e5008e2b685990a863644058801da9b6242200ac015004e1bd40604015803a0054060832b0839007646d81b1036602ec06082b5020a038200ac0270182236c08282b50362005437a8035036e06cc05d83af0e6e038200ac0bb11b6009c0608105056a1bd42a6833b036600540da801d0362008c27481da836f06cc05d826d2c020d4406082b5020a236c05d81b303624d1c16888930192504201ac1b72bee009c06088db020a0ad437a833b017606cc0d8803503b7224c9a341b7803a041446d80150176009c06082b50dea153419d85c90b8606cc0da81b1004619e439b872909d21e7a060c2bd020a02ec0d981b7053e0c040ed80c105ed0a7e05d81b311b606c442a80270dde0414b88841d03b60a7c1688856853f02ec1a8887f053d076e05d81b311b606c442a80270dde0af40828015003a) (ReplayFast.packedGroup 6 0x233e55981a313ee27b446789fe96ef0dd49a745f986f217e255bc383107d2ace64f89f3167a2c04337851b166e5b0c0f18aec9563309c1c296b2955f15ec46546b1ab721ac40374985951e26145eb4a9f8dd6508a54bd0832b96422254ac6eb0a09232692888c894b70bfc0f94a4fa62e51441788506939b27340054a4d8082102a464d4a3119125f62ac897c949312940c74a41895a063a05ad4bd051202d2515c2591b7a08ea4c7d2df0172263a50bc1550471282631b86110cf1280e7ac8f7303ee3db24e6d13903ee463a4e5cb4b1af652b24e3c2b3047127162f3963a938314dc9ed49bf86c603bc0aa463da7f218f24dec1f9227126ee2c495709373082412b49b5808200f4271463d8c7a19ea36dc05f00c6527a261c4c30db526c611f898d0cad085e0a582168db71b6c45249afa28a468c0fb90ee935b14e429b8b76935742144d581f9209526ae82a81f520c926a600589a903f607d48ab49a9a38e07dc8a449a5a5f214024cfc275040e0e24a538426933b16cc665499b865e1bac4cac7312a8d2346a9e85008f2f06043cb446f8d5e2342147c55b0ab2295a097c3a5071211bc4ca828f252e4a54363812e816b082c015845101690a3e1d282072bde11bc00d828e882b105402f8506932f146c58349918a7224f4a468500931f08e4791898d847e17cc11c498b83ce05349f3433d93125b4c19e498996aa2da459089878af6222219ec57d1cb2342c19e8b27108e2cba05ac02b016a095a381cb0f161a2bf43818b0491fb082447e498586fe0df45574981807a3c7a3a7c3850e9d25f6255818e92f70e1441f474f8e9e21d24bccc8118fe0fa463e4977870a0f6203ad11100e925d69db9332919f19bc1ed4403880617d4467406d897a140403693cc92e70e6c1cb8b308c17171c70644fb8c1613ea4b8d5f3140658224b7c7410eb925b659b8b132c6229b24b5c55d0aae2aa24b4c5050a02051c3b34967a42e1a0490f4963830257aa4afc6250ca5247648e80a70055257699294d90481256621290928c7b082c11f45cd8e12081c2e644538c925a02045c63d0116114a4a9c14d029600aa3edc7db102e37724a2d735279e247a498c9311c6924f629c912c926352e4a37492985060c22329c6550ca601ba48ec91d0055249e1cd83e0924b1b8c37582ca855f000c157492382aa095a316c62d0c5e01ba490d553120d24760aa91189237008426294308147028c482414982922212018c373006124160a38904816b028c05a49178a362d6a48ac51b166d24463508b4c921f12f42b88d66921714643dc4905828600aa481c239047a179ca1448ffad660f7a419c3a1106523f605182570a760fca463c311118d23ee00d800f025923d61448308816b02d401546238982188a479c32b22b923be337849691db1884370428fa52e0a3a3e8c5b70fa106fe0df870091d709d41038389084e08e42f98f232c52139a473c6412a792396336820111de218a470c281297d237e33581e291bb0e44b4f48db86721cca417d3a1105d235e9478e0c91a709d44ce48cb8ab6164495a881a91931dfc9264229844608a41b7484b8ac25a02409d24f11851a9e353884b1025230eb0f8b62918303bc01545b1a48a2d8a1a2c3450b611d061a2874090270d14409482b868a20aa45fc399161122c62a093d48847108c67948af81f203ec63748ad8706401244dd3830e863d82297c5691c51092692887052d024d34297824885c30de41ec41fd85c207f244ac823105258dcad148938cfa04ec864489185020b920f1c38303c5223e92894a291130dfc4234883872e2caa31dc63b0e25220639c945a90ff0e2ca4847df874e1ce4a82428b850636d2113d28504721f7c145822690f719ac2e9486185f61a2a42cc81924d210c242bd4e91031214618d884f873611b2426d6931d41210639c949490731a846f847ff8ffe38c241ac33519cd20ce338849d28f520760a98fec843f5b0432680971baa0d24a0b821e90230cdca3a480f8736490c71e47f5894618a491c47e18faa4c2a3e2c39b2ea51e961ba924487830f04985417585f605d4345479b87324caa3a2c3852e1d1b2e252866b2e151b0632583830d4b129423940cd839e4f140664623821e581a2ddc3c12bbd16be6188ddc8b5709d42c6c33526e10f6e1bc883e82270a7c08943d98af6211a1a2c917068a16ec2ae817d0e0a15ec1ed83d887bb1accaf943db8b1a0d142dd819f034215740be83dd07b623d448e888306721c1c2be954d0f9a21d44368e3d11ce1ccc4708819122d16361a285bb033e068447a88830e725254252891704f209ec4738cd311c1153613d949488e31b54365806e868b11c41a2891083370e44057819a8a4b12c4b1c446dad0a10c21a2c8b1068a245a1ecc54d094a5c9a1ebc3f70962458423e4345868a0f5c1ec88830a3624121ecc3d911061454485827112390f661ec86a51105119e325885087b3247423383d90a3e220a233c8830a2a242a1eccdf50992156c38285af0b5613b436880250d82216440885250af623ac47a923f07ba0f6c41088290fc61d641a583e087af0f5c1ec890508cb146467043d987ae119c2c7858d08c90f5e1a283d7123a329c47a43d78c46119c48285190ab615ec38283d707ba0f641ed88ff11f63d8c4758e0d10c61f8c6e784391b91119e6c888fe868b)) (q (ReplayFast.packedGroup 6 0x18fc4e8838b19ce0cd44f789e90baf5aac2eb463f8ffe27fa097c33d04f20d7c4ff8a01071216aca4589ef13e204bc1bf863e8d131fac24945d78376439a234c39b2bd102561d493668087010c2eb8043012a11a419e88290eb2236498a849d0ce6214c2bd868890a70e440578277250a214c32b48d990521d640d185591d161b2c57248538722081c057898c803f081c00f468983461a2418a89a12dea58b2344caeb11962cba021c09508d205fc021833d16461a243848589262a1b44339851b166e1f2e2b9890d00da246c0a74689967e146c59b96c315da19341cf8dc4812b1f2c04a85d783462e1204ac043067a11a44e58aed09561b64169817f0ab213b459e88d90c9221ac3fe87550cba069455b8719262a1b0c33188531c62530428d86892576147c04a85d728b12ade59e86490956162c39f921f01b646aa4e5c3a902fe0e4410380af04ee06d400f82270326000c02480c50f2e10223e5c559104620a492887591396068c22987ca9397208c928846902fe010c19e8b3d11b3206c7508aed06fe06d4589410f8242043c43dc0c3018a00aa113c3a902fe0e4410380af04ee089c1f146658722081c05782771b72007ca52928488d3010c64f84690cca2e142ac88230efe49442298a791baa2be2332c6652ddd11a60218469193e2e12234c33d04ee010c64f8559104620a4928875908d23a2c5ec4877aa122c8a3fcc32b056911a63bf8b3d14da53c45da4043867a0e9413c804307164b14673827129160cd437887bf08d230245e1851b16b62bcc1c1887a88d30e2ca458271097a15cc90d875b09c2023c1f384ab178611a43fc924f0a3e01cc4e54833aa122b523dfc279040e30023adc38b24364e2414f45af815e09d2021c27100860cf45b48a790afa067c2d78ddd0b56208c46c8b1e8b5f16bc57c404384e20cf413c858b0086067c53d84ab0c921d6c32e81ab1036218c0b5851f02ca05bc92787b90f7e542453547bf865e49247e9902900f23c7a3adc35f04e229ec1c485ab29162f14535812f0c7f0e7c05e875a808709c40218a7b0afa12ac4238597178a16ac532404384e206bc0218afb0afa12ac5e18532808709c42d5863f0afa2f8c0218b208c7f0e2413c88650c7d0cf617082710679078e33781e28d4727dc0cf8a70867f0e74a90433d867e1a8c19e8b048d470cfc5aa433d867a0cfc4fb433d867e0cf40cf8a7107be21d49288b5308562bc4b6186a2867f0cfc4f682e1067e0cf40cf8a67161a19243df8ae7085621ac28d87fd160e312490d47bf867a0cfc0cf8a672d86265a1f2ca4f0e410cfe19f8a01067e12ac1ef866d10f21d5434689eb07be21d4928833f18460cf417080af107a5b0c41989ff13f202f428c8e0d11fa1ee44f78073038d0cfe19f8c2305c212ac5b483e515f619bc55b43e5871609ec05796c3107a522c5988c09066a2edc9f681cb07ca16f40f695ad15c90cfe2be833d18460b8425583df0cda21dc43c87bf0eaa1a3428d816502de0cfc57c8af32d6a048c1bf8ae8867f0e841c5827b1bf202bcb61948b0a6e20f45ad8b2913225ad435c833e98470cf46118a0113a215f44ff83852d69308e0cf899994f629e425586491331305e0dd840c8fff206c32780970ffd30463fe8e30981f27444ff89ef290e27e2604cb6916ba2c844638b30980f375404b95e098030e2c057801f2d7a20f25eec61b00dd00a695b8028938f0e2413d948a867b271c19e82e104e22d524e3c33d160a5b4c5244989894a3962381d6ab268d0cf624e8989067a0b8413889ed0e06048c4cb4989867a2622332c57b0cc92626586897714cd0cf6170833d04f609c42ac818f16d2255c57d433d85c22f741c5948b04e215644e3833d0246063c5de433d867a19c44c44bdd85c209c42ac923d0ab2208c928818f17b92fe64f6851f16052fb619a88c897cf280428f8b4a97c72da4b308b20978b0e145e24bdd94f6177c5b44bd995c6177c5314bc586fe29a2510c6490c9a28825e1c6490c9a2be25dec51b16b92ece1d089ec945319ac3378a28938f271c4108b858af63772527c66b161d271e92789ed184e28024c7c37506f2303a474c4ad16811b5624f8b848be70e444c744158daa10521ebc57107ad044e0098112806b17cc01a4345863623a202bc05706890afe52781f2855f0afc15749578af61b022d6c3a30b59249e1fb895685cf0e7c17347df8346249a3ccc3870fbd07c61d481f084eb1ccc10383a504ea0d5c1c489c6890f160c2434707870a1e6210ac7050429091e3838246939f0dd44e748b786ee22da1a2c60d0689002621280088f2b0e143ca42e7826a0b9a2a5c56b0a95187e0ad861e856b0e3415a4b8987320e6c5874929862a2e22170c4a505c1233e18d83732a9d13360578fb685c3133446782e1160a5b4c5d98b528d47146c5a642e1899a233c35182e116191a8e26688cf0d460e642ac8231247e20a43ac87cb9d162b8a351c39913fe08c63248230899b233cb67857b166a0d0e59e87050896164441192510ff6192475085df111238c4a60934b068629b4589808f0f963edc2668b36823f05fc1d586df0b1255c4384828301e6047c08686a302aa18740a68928976b29b47148b12976715ec1bc879a97570e344644b99873257a25c4c3772c592e16337868c970300a46564ab381f6314a346c64d0d19) (q (ReplayFast.packedGroup 6 0x159c489445ba8420c2222bc45b08ae11648f541398272201c24d4c9386c60a1c4124c8f83762e6a4a8c277040e254250cc3291431295e52b8b50991b01c40604c8b837643a2643c39b2d29317e18994f4981f19b48d74a5794ae2cea52cd541022e17bc0bd4a578196295c3248b648df31be432b4a5796ca2b841bc8ea1093e21ac3aa86910c5201f45a34a5595c20c4c5964a538aca533a518c3ab2ce1036687380d900152886038802a94330a0cb0b49dd87564c34960939b0e69046608481190055223e9fc87c68f232fdc04b8aac8ccf223c43a40cb819627da183c0f128d1032e33389fd060e317c3c8858501960e9413c873d28a625844a48c0e8197197438c867d0e7a032a333c30718be09c4500430798be27f418386670f2309ec39e945b0e3219f49c64667860e317c4fe86670f21032e51080ca8ccf227c3dc89f70e7a227c32e8a210cce09e42ce89fb081e483a333ca210e3219f4065430798be27f41838cf514010c1e62f89fd0f22227c3dc8c8714aa296450c840f0b0e1e9c33387990cba295ca29830713ba28c4095864b14a604047ee4c879402161c333879928a6303a0e4c1c9005531ce3278c73103531fead7881a981f303c4f54c739d6621aa62fc9fd18be1e42637c5812d691c76225866b0e3931b62bf953e98bf27cc4ff89f706f23a84431924f18be3196b0f8a0098bf0de4750886b0ffa19242b285870e6e50ec4fc849f29820fa433f87b8989b160cb5a4c4baa6e27aa24dc57f0896126c645453582a6408a25dc17d287a12ec29a4c4988d61ff443595a693af274c18c89d6988315ac2724747870a1d1a2cec59d082d30de13b92848b3b16746114c31a3e613e48194c2993b228fc0808a2c9847186c9e7826c976b0e845da479193fa1e444ff8c230cba30a439e8e7b143130a63c88c230cba27fc39e911698471cf413d907c9813179c32b85bd220d1e464ff89fd13ee1e442e889f306f23a84437875913e258b418989e897db1cdcaa14be38da20c8a3c8ca0113fe27cc4fb83790f211f06a8685de867f1f0419f4bd9a64e58b25dbc64b08564e844664bb58cda541a54cc51515312e5e1c6828a95330ac40e68b4e931f309c614428b86560a2a4a4c38b28b9246e3e38983273624aa479c3872901235609a8b228ff348d459747db80921e5c015436d8af61f6a158c1cd056214540d1857b1bba20a43ac81a31d162b7a158c1cd05620db40e685150886147c28d87b916ae01cc3ad42b18b5e1fe4158433d8af617fa158c515067a0ac40e68b3885630ac41d384ab0e724b1406d90b2867b073428a833c915f22bc54c80fd15810cf62bd833c9127299440d8a788fff088c46a47f98f320ac23e5c38929210cf62ac8ddd10461dfc19e43cd82ae37e21a1c38904f61ce41e64095841a0252158c2b1068518fe92783de856318fc15847bf86e606ecb0e834d05451a8e9c7965502591a363cb812c8ccb0e2ca4545d7865e1cca158c2b1068707341a142b1856216be0e6836d8a2a2ce2158c2b10a2a07341c585af161209e4a8d836d066a2bd45e18adf0cba175c58d45af89560f7c33688790eaa1a3457a851b2d862d5a1b6c5af0f7d0c5e18b9014868714545b142b1839a5cac2ac82b1193e12941a142b18a2a0734221972b0ab20db40a9866504f237741588a748ccb224c33e813b1ff2059c84483c920f1110e0cf8a7486db07341b6832f0e662d8421bc95715e90db633e813b065e42240b681671f4238147fc433d94ea38a458d42eb929229aa168ce0506090ac6411877f1c52375457a838916c22fb458d42af86562eaa0e6c043039a27da0dac1b506da1fe20e6c91b03461ffc021833d05620abc98a898f0ce607345da82d12d8a110a168c6d10b121c240bf87ca839b068c0e6812116a62d341a28b1682431b4498a8589097a15cc48681b709ca140403684e102421d9c21b83fb0dfa0bac16842af80862d54021891b0562068c3d28af083e30e6c5aa41cd8db20ea40bf838f065607c414195b911e6262c363806f0296070caf381cd00560b2410682ae85630cf43ff82b1262a19cc42942b1867a1ffc48d86a30086081c057839104ee08fc320858b0e7e0ac45da8b9716a50ac610380af072209dc11f88530c6e007c001817f07521b64700836f25321994158882d0df52e5e0d18e4b063e0c545cb4bb5872e2c9a55bcc95098d1ffe48d833d00861a8c55b8a710b1622742ae8b530ffe2c9c99389a08fff162c44e8b530ffe255c57847ff8aba162c44e827716aa1c243fc8c950ffd2ade0218a711236162c02186a3113a1574365491b8d46010c59a46a38d460e2c19e83a5008609e4673833515b62d4c3df8b172d562bc432e88d98376192c87346a391b2010c35148d9808627dc021827116aa0cf413c83a50086236467383350f7e19745a9900915e1236655f833d04f2010c252923f0cd6208c685877f164e49243ffca711c522c5a3f5c1bb043518fe2ac81a30d9504bea848be48087010c09789f3067a18fc25293150cc60f6c4ff463f808604bc19e89f314020e6c2c589ff0c7e27ac327881b10c621ac437924f0eaa1d6446286b90e7e12ac218830b2d221a4231fc9f306f215f42ac8453108e218c64f924f015e0e446fc88c5032614dc35c89cb132104be138804309560cf413c83a513fe192409789eb0cba) (ReplayFast.packedGroup 6 0xd3412440ff9392034c028822b112e2f4c0dd8859158624fc06d899281a7034c1b9834915ee2b84b5389b30c96566a069c02d06e60eec3ea92511c1a03fc37c8319034e034c5e040ff86e60eec3ea92511c1a1ed43d48af715c25a9c5ac87930c960872028c373005a589c96483b713921f543ec92510eaa088c13b80510f0a03d6115808596162d6453b95a709b6190434e8cbf0fea2d1a028c2232c4e00b410992c906e60edc3ea87d308aa1e14928877f0f624b2438283732d3206b453b95a709b6357cadd86430c8e1a7c07f80f505321f24042809b0eba081441587410cd20774126805105c62cb2111c22315ed0a561b980b1032a03c4b5482a284474b241b99627076e1f543da87a913922b84b538b590c96216410ec21d0f7e29dc04780f10f41069e1158a872cb60eea05ac7052a220a5405a40d39b22283a05ad5ff043500b60168223016a09ec13c8b79179a2e345dc8b7f179e0dec62640b5805a02d46358c5718f6069ca9a40b5805a295c11180b504ee59ec5bc8bcd174a2ee45e786f906f6034a05aca57044602d2184c2490fa9088e0168223061209ec13c8c1f17c230345ea8c2107930dfc6264309805a295c37c830918f231ac62b8c7b06f215940d397188613295c37c8223005a0c2413b967b183e30346108bf706fe034a184c27d005a0c2452b86f916ca2d441bf85650e2a21bc3ac8cb316750c2652b86f92b420dcc65987d524a20c24706864919da3394b61849a8613295c37c94f519f5088e01682132cf60c2413c900b044631e46358c2518f60e0c5da881a844709e4109967b0cba06ec89583c9063a032c11186ef224e2d945a8840d0d42206c1008c3d10d637a43d6966f1521088e1118a5b02410f2689583c921e90c26109967b0cba295c39f86f9201644ac0dd8c7918d6315c63d8bd701a71594b8c402d805a09ec80580cf01b65aa4069415782ae088e11181fb03ea456a111d12103f2435a0abd1d121ea07dc8a540d384e20152016c0d5005902d63938a52805b02d452b802d16ca2d4432480d304ee5064b5486f921ea1bd4aa18121819e036c02a40d394ae0fcc5a88b650c922e5405a815b005a048452b86f91e56036c6f080d32391048637686f504fa0f3419d406580ca4c1c36440b594ae048437c827702b600b405a83f3172a0e44b61819311f62d945a8864914a6474479586290f72055c03c8f3d25fe0eac351415794ae1be48e88a53229607dc06d90f5239258a4069c45f237102d60908a5702b60cec1d586d3016a0fcc5ca83912d8637e40c9853711f6292c39a40b5816a034c0908a5702b60cec36983ab005a1c241f98b9507225b0c6fc88fd032614e429b815711f61cd4378830904461f6a184c8fb04820d8c10583090d364e3c9c9804b0a0217ec5ee43f394ae1be498241a78c9231e205ac12114ae056c19d8277019e069c98b8773146214dc1f98bd3016a172a0d3c12114ae056c19d86d30756069c5ca83912d86064c01e812d271e23d20d3c1a7005a1ca420487268e5358a42118b508e4f2f343248bb8834f036c0908a5702b60cec36983ab0e4e2e541c896c31bf2064c29b803d025a4e3c39a8289034e0c22393c02d016a42b227dc69309f5048652b967b005a048437c900b2d5243d2090c0db04fa0484210900b019e1c9c98a867528925aa47854727a0165aa402a412184fa295c0ad833b061600b4b3d87272016033c03c96a900aa415c0b2816b172a401c7da8121271d1c9e66f8c030f723334654856508cd1be658e831b167511069e593b10d6d013e00895a8805b013c32e827714ae26740ad833b005a4fe4518441f80f201cc015402d8cba2674027827714ae056c19d888f0dea1c2411782250c82294c016882d045a14dc0cc8bd301b610267a380b5893e2d42027c6410cba09dc117822d14ae26740ad8a531a06102488385e70cae18dc05a87c7009e582c0a9902b019e10fc20f40b584ee02d4030874a816b1ba452b827714a6340c0ad80b50992378421f96c317a6418483f904f2102110401240b58dd2295c13b8a531a0600b40ad80cf087e01e403980b503262f4c66840b582564e3c6fc80b5127a582c815841f9e86124481240b587560c1420f80b48813197413b899d0e4e102444781ec88131c9c32e8a570c8209dc5298d03045a056c112822f0e121ca406d89ab13522e546fc81930a6e23ec01e904908124e3c3cb8d050e5618dc37c4d05809e3412393c65d04ee08b44ce8a5702b6190452987272ed21ca2681c31d063e315a394d6c31a051c9e13b976902b608b4112822f0e12036c4d589a9172a2c740c983f3063a23ec01e85390a6e10249c7879707561ca439385051a0b582c8158685204d294e5e68ba5171a2ee45bf839906f20c6c5294d0397a626aa680c0e526c533fe0fb913e9997003c093449b8736126c67f819d19962a6c1b9958a99ff5994ac38a9a893730e4548849b184933460ad812b19a23e547dd8a9a99fb08f4391c07703a90b96140872326fe0b92679c5b3252a3d4266ec27b0659308e61192e499b7030caa54cd38512042ca584993a016264a25dc57f0975334609596631f29332e18d819d153533261c09522997f12c47524cbb841e4a6a659c3b7269e0e6c6224cab8f8608aa650d5f312d1201e1008b992b3258723bac315190d159e25487748937)))) (q (q (ReplayFast.packedGroup 6 0x2b6c0ec835b06ba136c52d88a903962d34ae095cc848f3d8c199890f048e09ec0598f3900fa19043dc824b0cde2b1441584a5070a4952125c51916b5091e7b187b104e219bc33e890f0666091c40883a1111a21d4928807d08561a9a123c17d0cde15ec5b48af916b60e844468201070212946e28879049e19043d987550a32092c34787b903ae189c258891f2396091c59747538ea610aa415c51914e51d3e138874f2da629245aa482180ee28823fccb6914822d223a7c5e3121e09c433e866f0e9e09ec83c474f958a1fe433788110742223443a92510f621d3cad3864b15e51ec63d88a649023078c57d47f994922da21a0c02f068218d23e6c0f105790d060e687cd04e20cd495987f90f925d141ef866d074221d443c92510f6610ac445827b0166271c79c86412dd21c54ad383412a3e29aa3fcc2710f9a29243fac1cd14022f9c28d83dd16b91f6e04787aa8f9b155c09182308f9327fc0cf8a788f83255c4ff402992ae48fc0148b5a8f63078c53c47ab840220bc215479588562b8a383cd8900fa5cba158c2b113f51aee0d08a748d4f2bcc28c8aee8d1327ac323c51b15e508c62ad855d14f1047ea4980dc805f00bc31a811f16722d3c1cc855904062d84324823108a606844358a750f5a366ca8c929d15e9080e54c89fa823f00bc31a8b390486102453a402f8c6a00bc08f81cd0bc6080c0d08531adba1dbc53c420387321a9a08fc11f048606842c5875d121e29cc19b84a52dce296c17f8a6b062607641019148823f047c2f185308bbb29942158a7885c727444f5881913fd047e08f857b05c612940c7879b06f22da2171c55d0aae37d4171411f81ee047c298c40905c5047e2ab8531071a3d7408f84a50aae0e642bd8591265620a41bc87590ff227fa298d3270a61155e2ad855716b514c65cc930b15f10a2e28d8a00805f00bc31a424d82320b3207bc5890da224341ee84bd057a01b428092d925e21772017c02f167a1c142ad80f7039a2cd42f1864914da569c0be886310da493c40183df167e1b442c484ab0af619bc22586890f99080e28c84b10f7103de2c5875d121e02fe2328b36805f191c5368b3d070a00bc0e68b3509561924423853110620f9c5e58937166d00be59e864714da11542ae88f10af612942cb85910cde2bb44108823071a1ec43bf828b15ae56ec6af8b2303b203c4017839d0496093415e8203017e2cdc04d80f712dd191e2f186468d5302cc11e46a788121a9a171c2e314f11a9e538823114f1191e12181cc8c6b2bf4279c64707ca2c3427986350f322c3c4e38aff1b36299c19b86a70f822c12353c27b01663ce4320950d2b4d18d644c8b070a321a9a279cb010342299c6c485e30f562c1a1f2c64709e618d4587857d161a1aa41c383371b36271c13d8a6715fe23241cf887507c91aa65868ae7161e15f437c86a780fa2c0a31ac79909e71aa43238b0d0e0e2c045c48379071a156c4718b0f0afa1e54583811d0d6622a4b8a881129320d8c1438aff2d8e392c27989392a9e190431a85db0fa6198c275924f00de23142fe86bb0d4d1e561bc8d9b14ce1e54286893916120bfcb6346a98c8e2c343838b0106f20e342ad86a9160e1acca4c8aff2d8e2f62354cb010d521eae2868b088d53178c3978a6715fe0e5cb6388b709a61aa2383c7ab1619191e57e864713da2a6438382430ee51c1e54c8b0d0ab64acc533851b160e15c491f851b160e208c38385151611191e4f687c9193e2a645808a67161a146c583857115a23a2c3ea87070c8d1f2654c8bad132d1eae4ab8ae68ee7067c533475d84862f4a3a0c4b10c751cae80588548e5318a434747279abe569c04788e68df312b42cb46c986561b4c4ee46a3874219a234fc671131118ae252862a8cd315f4336864d10e1191e32384b10d3e19a4512469f8a2a147c61a46478c8e289c512852b0cd3144c51146478a2a147c61f852b1869190e2ae8c948c570684b8b45cb896214aa10cc375043110261bb81a10811126e1049118881315741e643f38ab6157454e43cd8af60ece252879a869b1b34b2042e38ab64c9c98542bd8d6657c2154c5710e0d0a8e32e90e68533084ca7640a5816e29f46ad810706a653bc05242958b124c54368867500da0052149c589262a1b440db8ca0844715c4315421d857a334c056421587165aaa102c07702f223020eed00b21b9014670686a102020aa2016cb1d15c22d94028827b005a4acc13c8b0b14ee2bdc0d6c37d26f901460288b3a834f5094a2340ff8282595205ac3f7016a4cc2028c0511639034e2b4975280a301445b240b5889a11fcb0183d6810b08043258705016a0a4c10a93d080a30144b5f80d3034e0dcc13b8cb30fb21d543ea89c9005a1e14928808481a7034c07ac31915c1034e06980512d7e06b2069c05101a60dcc11589b716cd0146028827727de00b4028827706e6069c07f83b713921f543ec878524a21d5407a40ff81fe01420d3c373005a0c643c281a681ff00b413b878506e60eec3ea92511c1a1f643aa8085810a2b82028c02d01a601441b98349068e0ecc57b96a70c96086c3d587ad0f6e21ac151881901e229f453b405180a21b4c13e8373005a03fc18586f90632069c50780b10aea065405b96af020e029601580c3014903fe07f81ad95ee00b42ba8373076e1f543da864b052a) (q (ReplayFast.packedGroup 6 0x1fec3da87a909561934a6096e70632540c26a87be9333232403a85190b1e1ee44b7c4b112dd265e41188290efe1d64b1889b315b9264e4118977a4a217724b7c9170b16225cb5c974f2dcd24e63e196e6922f245c589493786625abc1d480ff0055245e0d08a688aa715c42a9844f0445243e08b85732752138c357971c9217406427b918091fb40fc27b920091eb046c20084e682eb068401840f78e7e4e3203ac07511ea073454c818d02ea162c5e98df501ed23d60ba80750b1606343ae412f825e2fea03ac0750f8b5464054809d022a0e3c19b87c491e312ac5a94075852201d40ba818d005e143444c88c880eb05d403a87b9031a226428c88c880eb01d40c68175066e226432388f51191052659181a114d501d60ba818d1132232403a814911e901d60ba818d113223244858175031a162c44b8899119223c4460807511eb143435d48f1905e5b743268dc52a6a0e7c591482f905e2cfa464ca7303422cda417c1a114f5201e59e81a114f11aee35d8b38831b0a440c682e3070e0cd4a8d45979182107a1f6ca990b2d0f9641795e4831b226414894ff005e13cc0c681e3119108661c183ec831b05d444c866882eb05d401496d31ec608c20bac291031a00bc1f288f102ea143447a8291031a00bc289817507ca23c410085790052047435995632e2a06e447e839906ea4cac403821909321904047846126265d4c5a948fd967a2ccc2068e8f166923d65ad8b3707325d4a0bac8f10522063401783e500521e6444c850d16ba2d6c353864b0cda0e841c1817491e30a440c6802f00522264464c50d15e508665cc9599043106360148899031922365328de915d91c1e5978b691b4e2d820c6c029031a178c44689570e0d2316411882924a21d64af4842b072e2cba446caf30feb143457a47c580e2142cb0947a58c5a1bf20c6cac50f4a2bcc57c8a65247e208c1c2877f24a2563c0c64675866e56e436893150cea19cc0e086b12c1a1bf23d2c02912ae2d6ca7f83370a1a146459e8b611692191c3d28b688e8b25cc1dd41498db20522323d5b90da2191c98a4689aa122bea323d3410381188626d973914c9170e9f486212805110e3a3882285630a0ca778119012b060c04a428fa04613e48d940298d1200a414884430bfe170c2e6828f094a15ec32342038562080a344c029052216ac22146478b22208c92889f308a727dc22989fe8bff00a414884431532170c2e6c709075a50e41c68277016617fc1ab85cc8bff0e341038277016623042d7823f131a223401545c38522110c01482770b1616ac39f907c8b2f231450095af13e10af64fd851313e903de4fc850d13f500a601482030af22a644fb89ff0bfe27aa014c7c1005237d407b89570d1103de0148df5122d00a63e080290af6165a014c029057a1fd407b89570c8d0af60148231057a170c53687c514c9170e0148231057a170c436842b15da12943a245c38eae205cadd87cd119100a61188a7915f2170c3fa80f70051170e15e8b3d04621b2a15ec7990f820af4b9585978b86165c28a8af48b2f165c37c84990a3614545ab8a750a562d122e1c51516c10af611887f50afa0af45328af90a362bcc35985712be612f43a38aef1046170a15ec57d11e20af407884a5046216442cb882314f21dfcb8948f1846200a44ab8a7891cf27cc4f587a51401238e57a87a516c52326562923e918b27dc4ff881b13d5080e0e6820291830834061844f0142095a447c4b1266122360628c928c4318842834871a46e19da3cac795159d1f063e089ea906720cc572482f80060b22415c64908d520461fb84b108911f6e29c94c88f675be499f47ab807a4cca3a7ca07146e0c4c51e46e18cd632f22d7c277040e0e34ab94341841a4462171c02f0c6a110c17185ae862f071c0c942e3862e1e64500956f10ea49441a089d105c627dc2ef89fe85c7274419a89ff05c6569c13d80b30c823ce22d7c3170682327a18bc5af0dc21e640cf8a7b066a13b4ab7887524a2177413d89c702a629acb748135062d1b862d792b3153116be0d1858b0eba16ba2dbc5b70b661b82221c635005e110c3a7879906820ac43b489ff140227444be818f13ee1264256852b13e90e061c08c068ed3156c2ae89e48e9f145401746a788562bca351c4b12811110e01786350a2a27cc1a0857913a208c44ff82b106ee4c2c3cd88470faa144c24c89f724a218ec4fa43419bea0ac628689f8849f110c4fd4247874e2582017c043005e18d41238b4f0562093c57a827b1b364a2453a83a716c60f7c43a92510bbe2d82127c24f14ea025c3d58b60849f54643ed8b60848f4acc53a824f033e27ec199824704f602cc79c807d251219045a283a7095a5cac7378b62848f091c57a424fa5662d841238af5070e29d413d8335119221d41ef879916c5091e0f18b60808700bc31a8247049e1154021833306820e1c13d83cb074e178c4cc84ab0d460e143b446a3870e11540218333068209ec1e5835b115219a61258ce08683115402185e304e20d043518669073a0e8417f8b308d472be45588afa8cd3025c33487ab16d11a3e3d68cc8849f00bc1238635049e09c44be8a7b12ee2da21a0ca650d4629ea127c24708aa178c0214247805e18d41a0874f048e0ccc1c3827116aa0f7c43a925116a610ac5788cdd04f6366c59383cb14e2) (ReplayFast.packedGroup 6 0x6b40cb80bf00ea09c439c900b140e417425381bb0a262b7a0d6c0bf032e09cc6f48075201601f4118834f06da5a2413c81ad0afa100437c8a6f12aa2c0a200c7f916190db6b998ae30df22b621a7cb21163e2c542be86f8832f0db40cb80bf0e72525413c834f15c6078c568434f80ea402c0dd858f0b69065e0cb80bf04f20d3c3ca8863249e10044008ade88030cf4419434f8b1e01d405f900b06da338419c85130c521d4c5b0833d0995065e05f82731bd20db40d6857d046201d4805858f080206ec005834f0f7212c44b58219032d0d3e289834e88032b8c4a38ad0869f18a43a98a79161a2d840be834f067a2cba0d6ca7b161e2da40d68ae486db02fc03a8b1f06da1ce4a4a8279130d0db603a8b1f0856218c9278b2100ea5424588833d00fa281a139c27315e609cc05f807515d22be4706850d10c62bd4927833d04e21a24575434b9ed2141a06cc0d9162909ce03e80bf0696329c959838b0672546c1b6827308020dec1398197169a2d74b5a8b06880301d42d28c6718ea18d42558e6e86db14643dc8b41169625f4581434b86da02fc1a58b5b0d4e218c9278271067a2d74a848b28869710041a544cb965e2b8c3fa8918894f1ee43e78ad888cb29cc28c843180fa29ba1b6c34b08022d5c289836c880314641b6c07d01b10d663d78a74869702fc03a8b190a1a2c6c138833d16422c441ac8b1e832f2d4c5b4857d032d0cf648f973500fa4f3a152c3392a35065e22a8b6911e234bc58640d994de2d245a187b92cbd02fe1528aed067a0a9405f84ab155e2cf205fc4010bca036402382a5017d0366152833d0c9a179432e840100ea0d2c59c857906da045c0cb87a106e23e24255884701b10db62bc82a5067a12ac46597228697100415280750696045c3d0808f1002330462a8bb71745036662c8ba7037603621a5c2a516720a94b8f433d854a179459a42a5854a2be4200807515d20dcc2f28af117863a8443587fd1c62023caa0857b15e601d457483731d4221bc3ac886b0ffa218c25587050ab2112ca6084cb0fc62b3c1a587c2854b0a942f280750862119419e8ae306da26ca232cb1f103621b440b86c0886301f403a84010bca10c423287b900e20a942538431080201d4327808f01520274274829f120a54a410b80c901aa035c805835b06c6002caca87f5037631cc568464f88020a942ac83752a8214645ad864f118a2b740dd8931a99e0d2420648c586322b7245dc319061a2b52232c07d0f72146458c8117097a243c3d042a58bca100403a8431054a011e08b8e350f42011c03e8930854b2d4c58b8b4d117621a43db8adb0d420dd40dd8319054a0d1c4e44431880211942f28075118a2d3c58d8b611222206c4418b2b10de0c343ac8430918b200420084650bca5b4c48888c5247d11962f2807508ca26644ee8b1b16c222ec437875913662b7a4eec49d0af2232cb904999ae922d3a232c80108ca2d5a4cbc3190f7d25de1cb975092df192c67749118662296245dc81b1176244458b47f5963e06ec571466986322b8a2f2c4010bca356c1aa8a7d020e02dc0588aed167a25bc43d81e31601179633484011ab60d441a98d9100ea155c2f28ae915f22bcc350871f15d655fc3fa45e5880236442ab86691ab60d541b88a7d020e02dc05889770bca0f34586497790f625ba334c4011ab60d441a98a7d01e2364403a866915d22be457986a11c1a21a428687b715ea0a9cabf8aea8cd310046c88d5b06aa29f408380b7016225bc33484011b2202dc53e810710f611944bb498783c618d24bbc1e3160d25be88c8a2091af235cb0f496b8cde293a49cc519166d232628986ba91270504669482f8efe58dcb188b5a9003144c67047af8a1a29ca360cb85162d135646086d300ee24da200c40115da1b0420084d51602224c57644d5880229b42ae8aed00ea2c4c26a96dd0c9a025c23596dd012e193440087af119a5b9a26ac58f09aa01d44b787b90a261aec1498945105e0524a84887524a210ac40346c18af61b0459e489383c6201a2a9c1830aa5110e3698936881348fc25e84428803224c20088c90aba24e42048ae6927325ac91f462b8aba18aa464ca6514ce25dc5cc4401912601d42008997119224e4578898715f124e610f89e491932afc4ee440189aa224c2004293897a0a4a200c939080226642ae88c9247d10062ae88c1080248fa503cb150a262c6a49cc23113b9224e50388932db9245e49c89169127162c44b81a100ea245c51189390faa49444494a238692201c60b96e6940f068403a8917140e299c511897792ee1f52511c3991271281e2c5889706ea163c03a891709aa25bc3dc85130d7612f44a28293029225cc417830d29f127964ab8b5292d7208c41492510eb210ac5cc8b0c919320a43ac882324a210ac3c1c9b315c510064148759104601d45748a6500621b2c5758afb24a21dfc2b886d315f224dc3a384010e4d135626a878300ea25ac64a896c8f0727944648075122e162c44b858f0a321ee44b796dd012e1934a1e8c110f05279626a8a6c932f2ba458b821f14d1135626a89968c572e242bd862a932f266456289dd132e48fa4eec993247d266603a87b195d2255c58f44d5958a23244cc96dd0a1a163c35d81a100ea245c2c5889709aa299c0d087b089ab1934a9c84d5105e210c75c931489ab))) (q (ReplayFast.packedGroup 6 0xc6449889fe849700bc1704233805e327a101c02f04e6080c12582a506da5b0c1c589490e7200bc13981cd04650db6017827304960a944fb89d106da27fc1c286491d4221ac39c87fd28b638c404b89ea86db00bc152827313a207344fd89f7140227fc1c286491d42218c435924f0f5a369c4f889c7249227ac4f796e9012e2332152c02f039a09cc2c589f713f62f4c4f985590af25b0c6fa89eb13de19341528a0113fe114c32e886f1cae1d642c789f108961b4ca6b84f103490a96b618c4a849700bc0e68273031e27dc4fd89ed0af2092c4ff966110d61eb4152837f2d6a274443f8a00854b0df4b5a8a010e72594c66489ea849700bc13989ed13ee063c2c58bd313e65b0c1cc837313d6193432e89ff1cae02142fc423393f6522c1f6418f85c627ba017c0bf009a09ec1c4833907960d740c780b3047e19041ca8841054a00bc2528233070a25ac2e9423396d22c342be9496832f05ec0388104831f063c05f804d04f621041c482a50cfa25ac03e858b079a12dc857418f809a02fc13d884107120a944b5867d06720f2c1ae807d0b160f343dc84b7145647b42198425242a3da48ff41758a9214ec2379714809b02fc0268277046605d40cb80bf009a09dc0c7417582ea10c2119c0bf009a09dc0178233094a2c0459a866f12f62cf2119c0bf009a09dc1d9404d846601f45998939046602fc1b6824b00fa2ccc59e802f0aba013443a851316720a4c4a28877167d01361c280b3040e1dfc92884db2b4e1a7432088f5047a01341ec424b86da08cc2bd84a5005e15740be858b166a112c59e87050c92177c431886b10061f8c3fe8e31011e146405e8497092a198c33584ef167e4c5459c423386da08cc201824b0af600bc0d080bf0aba12942c8882310ca0e342218bbf1631110e4148759104600bc0d0882f0779100e05f824b005e06842ae84a51a1a08d62b880b30efe494443294610e8e08d40268726849700bc0d080bf0aba1b2c91f8b69105217343ac8403163d08ce017836d049608cc1bb81a10aba15ec91f8823177e211c5a642338342157464881a1017e1dfc928886528c248ec26d8233046a03c434e804d09cd092e03e824a880700bc0d08782849700bc201824b1691100e0d0855d0d962da420186d10b124c5425e896888072d242898b6087b3139c8b080f10216064443d808f04ae28821b6c18f02ea0db40cbc1971272051c1ec436d831e05d42bd8b01005e162c59a8b3d0bbe1924431886b10061ff420188ee82eb15ec0178175094a0ddc0d0855d0f3505d605f83b3016600bc0d0855d0c6a12942c8882310521dfc3ac923b2c6205d40788b0715fe14941b6851316050ece2bd802f06ee06842ae83b30c6a2c144448b0c831f00bc2ae81850b1615ec21884a516022cfc33783a1031e1c8443c807d0eaa2ccc394822a886318ac01744039c6202f4047851887b3144c59c43cd893a23a21b6cb09127e2c1a1acc98f1969052619482b480871fb4201402f805e02fc021813184f6366c19c8ce706ba1692021c14900860a4405f802f04f621040988a7914f62f1447f414980860a4405f802f04f60ce4420813104f629e41188a7114f62f1405983df1e72528443a41318262299a021c0bf005e09ec1c4833907960d6c0988a69008622a41ac4131817e236c017c02f017602fa017ca6d046204c4017814906e60f34533414984620dcc1488a790d9629ec2bd923f108e208c4148a7124a21d64460854f2aee00c434e8a6b11ea110a017c13114d20524017836d008615e41cc823114f20de442395db0f3629c434e84ad06b2418c5374149817e29e41bc814907b229c20a4c5cd0b7629ea098c0bf017629b40a48a67026214c20a4c1312dba1194218814906e629d4255931514f2198c41f414994ea15642c58a690e5e08ac0a48a7906260e5c2ffc37929a110c6289843088cb11945364567a222323228cc90101b9119653d81312dba587c43a92511dc229e2098c0bf0f0a29b428c8131017e1e1440380b306f2299c33785d30c8211940a386bb0a261a8c53741478e12162425e890d0286051c2a9c55304451466098807d0f7202fc3c2851914e60a4c4644131817e1e14536858b017e1e14403873f14f60e6ca56887510fa49443ac85670cfa299c09880db181d159e1bc855b0e2a190405f8785016609dc891891685630ca4158455f8abe159a028c37d00a11796b748ae08b6b1584a6945af92a2272a2d2c27b1801163e1b98976808f36440234229800608a2279c19d125113a66cd8a18899702ac2d7404389da010a253c38919b9007e13b801e893718d4612440182b617fa171c29105c500be148802e814f029c24d436d852213ca139c15b1531094629b8990804712cc011419780fa2cca05fc0bf04a2065c1b684010cba2be457886490e72430a128c075032e02fc1398de906da10045748a6515f22bc457d837d04a1100603e836d0f7202fc0cb858b094a12dc200865d15e22f0c39c921e8803065c2bd836d017e09cc6f4807515d2299457c8af115f60df47508bc3089619ac431883110061094249436d832e0db405f82731bd22be42ae84a508022bd4138833d15f62bac335950910ea21e492887550c421a74af98aef0e522b3a200c1970a2601f4577436d832e02fc13983b111190d3e31492a0835b0344aca419780fa) (q (ReplayFast.packedGroup 6 0x92e014888b0522162c19785e5063a58ac5b8423384f202cc1c482072c920f02113c02904ea0dfc01489d104e60b8c3b98227049e013453d857d0ab638f443a92510a9e1c4c38a85dd0ae212f434e8641016609ec272915f2ec6176479c4227809a29ec2be82eb138e38f494785dc83c7078c101c3ed005207343c2829915da090c5898d5b06e2092c05f842b10c621a492787b70a2a2ce428d94ad0a3e05bc59b834705161ee205fc029017e00bc3e441e3846600a205fc3ed167900a605f802f005102fe0f181cd040602fc11382b10afa0af458f851b16320fcc2998499095a14ac58a43f38c82192c1e08ae8857b00bc10189ee844f080c0f182270aba1b2c58942b18406089a0f1c20303c629a2101c2b1086e080a158c203056215740e683f30ae2172c204802f05790fce10182b12cbe00bc0268a5f0afa15740e680bf094a255c36585331436110c51f42b18406157455b845284070fcc28f851b05620dfc2ad81cd03c602fc10184010afa109c25289570d9611cc5458443154910062ad81cd03c601342008ab884070ac41bf855b039a078c05f82030afa12944ab86cb08e62a3455484438c820f021f9c2b1009a078c01789e70afa0dfc2ad81cd017e0fcc21389db095a1be423989d50c820f0436589d8884f0dfc2ad81cd080312c42e3863a87e7156c01781e30c16277a1f0c0f91f990f0605984268563078c53c420383c60134563851b005e279a0f1c2b10782080c0f184010b762c7a1e0c3ed0406078c200827307820fb410181e30802146c62943c18a3e01d462842b18406078c2008227809a2c82101c20303c60f0402681e304e60ac40ad82268563078c158820307835a143ef42b183c601345de420387da080a145d6092cfe57ca101cb3d06fe0a2c0f1857d04e6147c05883c1040602d44ab8bee8407078c13980b1017e080c15843c1967a0dfc145857d0d4a19040f18b3d0a3609cc05f864b01622fcc158c391186d0a2e1f6824b809a2cfa118c04d1401080e32086a4817f00bc0e680bf13da080c533851b160e2fe42e58b0c8407013405f8b0f0afa00bc4f6863507da2c041b9831b2a9e01344b540bf840608c405f83a1009a25ac4c44203817e00bc17183ed04062c4c1e0802f05c62c7c101c28b040602fc2be824b07da073428f807516650a2e10180bf005e0b8c14583e10562131c31f877c87c3146c539428b840602fc01782e305160ac628d8b1885170fb42be851b166e092e33888ce840700bc05f82e313de0e84017820313a2157434f42038afa00bc1f6820313e502fe01781cd009a280405f8b5d16d2092c53d851516c625c45f3424b809a02fc5ae802f039a089e03a8be6817f00bc026828a80eb02c4113404d809a02fc03a858b005e1d740e640bf805e02fc12581a313dd01361f08075009a00a20e4c38d0652025415882831e7e53bc0e443e1805e02fc1f083f3049627bc91f88290eb23a2c56943e1817e07343c287b0849702fc03a8b12817f092c0ad80bf00ea162c5e9824b07c210de32184c687c30f8421b855b049602fc91f88290eb23a2c5314437817e29e21f0c075017e29b2125c0bf00ea162c125804d17a5092e1f080bf005e092c2ad89d1112a48fa125c3e1005e02fc3b4932704950f8603a8298817f113c1f081a3039a1e1405f802f13fe02c41b9864b085621bc3ac858f13e210dc4fd89bb0cc6174a21bc02f039a143428989f9016a1ee21f0c44f03c611940e68291092a005424b83e1088610da1f0c57b0ab622fc49983e0892f14540f1449588ca078c28d81cd0aea37e44ab8af2888702c41c88db9003e529461b41e383c6110a232c1cd08ca00545b0851508a5119622784530636155c4a74453805e27fa227c1cd08a6119400ac6d10b1205fc38484bd25f61404226844f00da0054070861b2dc63d72232c075122a0a62229c075167201d428a8299805e27ca113c88f089e188c20f419b8336043c11341e38f0a073203ac1e3110201d40e692b3005e09c414c846f08ca114c03a895717bd114e0e6802f05324acc03a846f0a2a114a232c29900ea2c7a14cc73900ea073495981e304f200bc2c5846511161f2432582990bc9119622184650ab6125491f81cd2566264a24ac55b156d11960e692b308ca29e2237c9ef033e29a2229c075146a255c50940bf817e27aa0f1c1e302b60b8c22982710a2a2c6a229c1e304e64acc229846f04e229d2237c46f03c6131c3bf8823033e2532237c45303c609cc959846504e22b22232c55d033e2ada229c51503c7114c4f6845303c60e9c39c968b2b3e09ec4f491f513e1114e92981e2816b12c405a41e388860fb405f81e287db4acc0e641e391161f240f183ec888702fc3e0440386fa0a440dc96292446100a19fc33f061e2242218cf89284e0652206c9052a5600aa201c7812e110fee6ad8bd287db1dcc4f643d987f643621e6cc29156603f607c80fd15510ece5448a93037629fa1b6cbe5172606ec62342e182822ad2152c90f2a81092e017824a84eb0734017858b17a629a4171818d831a02cc13a420386e6203a0e6c02f04e607344fd857913ee080c01489ef111227fa125c9b31421080e139802f0406092c13d8279031e27dc4f689eb13d208040dd840d13fd092e1018273005e092c13b807513ee27cc4f589e913de15641b9864d0376) (ReplayFast.packedGroup 6 0x148e01485228a4f00a4293452180521482294c0290a5119a60148aa28c9f00a462746438052325a31fc029190918ee0148ce48c6b00a45ac462b80522972311c029193518860148cb88c1700a461e45f9805233da2eec0291831174e0148b5e8b9700a467c45c780522cb22ddc029148516960148cc48b3b00a4658459180522f822c5c02918d516060148a328afb00a4638457b805231da2bcc02918ad159e0148c788abb00a463d455b805228ea2acc02913c5155e0148a608a9f00a45f545498052307a299c029181914c60148bf68a5700a4507452580522f1a28fc0291719146e0148b7e8a3300a45bc451580522e6a289c029174914360148bcc89e300a455644db80522b32263c029157912e60148a9a895b00a456144ab80522f3a252c029178112860148a86893b00a45dc4497805230e224ac029152111d60148c2e88e700a4663446f805233ea236c029188911960148c20889f00a4666424f8ad62424082824e8887110c22781f708a7409c27b91be889f451c27b901088873d6c878443797062e3c5c38b9117163b842c09350885700a45a844278052032c0ce849f1669102659e819d14f1100e10396792509100636e955c87e716142f443678ace4a12137c36704dd0fb62f381ea87cf1c2c386806e87bf0eb49f143c786a22112183c4a9107d08d60148b3b01eb00a406c8b65010b00a406c8b1d01b205f4014808501b203d4016964d00520d1c2b492c906f22cb414094bf16b20c1c1dc86990faa192411a8b50860f00a49648347165a00a41408b5f0ad20de42c794cf0faa190432487b5113a02cc03e86a90b3a0c1c5a3434780524b24b2682df8052216457b40858052036453b802901b2021407a802d068e00a4b2f8569165a2d64186828105be1c7c34e8402868f00a42b4808525920de45af8b0b165a1dbc18682810b1e2274a6787d5016601f432087b5168e49843548307881e06e47e88f1a81eb00a406c80f516390bae0148af681eb03640148331005a2d7c03e8b4724c2103c07a9164810b00a453b802927de15a4042975315ed021601493ef06f25a6444b808516150a6e0148b5f16ce55bc585417d805229da0a2c029295a2d9a06cc14524ce1cdc2b6856b0b3e12d4930829b01b22d345a982eb02fa1ee2175d65f215231a42078c5c81b30a6c0a2873724ce15ac2aa85d106ee167c25a849905d6112c06c8b490a1e2d8206cc64912b60362175cb1916b62ca445d8649072e533a14dc14524ce15ac39b859f096a29d4537850f14e5088e314870e82fb143c5a741458236088c1758b690c962064434886b10de1edc3d6875905362c842c78b3102fa23040a28ae516ba0c6408087be82fb05f41ba8b89010a2c3a14dc8190c9615a4590829b16a90bae08d8223044e0e6c58f866908d9089e1cd88568447088c53d414586620512111c39b14d211b418c8a62828b12cc4498661032e15040a2822282370bac08d8b6315ea089c5b088c3169e3bbc43a42278166230c58d89090c82089a153c0d72c91046e1838afb05d60c1c590834716d209dc08d8b55096601f49308b4b0946581208dc57f0ad21c1413b820702fa3b84324849f0896218c434886b1062535c63687b70ffa0f9c25c8b5d08d615ac04784e109c61a7435786ab01e2046c08582a710f62cc467e83a910490d1e5908b6917120d1c05989090c82569c43787590f862b921a3cb0f0ede2d52183c2eb06ee0d1c2b684b30b3215041e38af915d215a4b0f88750efe494431095a71c1a1a743208af327aa0c1c4bf43c7873602cc4848641078e52b4113c39b10ea21f492887592b4e089a1e3cb1f0ee2569a1a3c39b068e0e6c3b883c72c3e21f43ac87c315b50f1e1cd8ee12c3e21f43ac8226868f2c5c58f94e90bbd0bae53d8a6906e626dc531429b90da1d5c43587ad06ea025cb3781910536273a042c08510b101a6034910285c715b468942bd80522f8460f89c918290ac60148bf72d36315a14cc0292d510a460148b468517529c79c427599122ea462d83c71979028e46e8391077e064c051893c84e71ee44d58b9c849f4f54273854108ea1662125cc7d0a1e3202119c397107108c636688a4844f1f0c571420397862cd20f1c02917362f3c63f8bb8834300a41bf8beb182a30843508561034107360148ae0834700a45b341a1ab5e1c4a0cfc02916390136014804c831f192c3248bf0831b1c6c5b440bf80522d9203ac029161501366478bea805f2cec014c029009a06840d1802f13a207340178029009a068c12189ef005201340d1802f039a06343c280bf13d6063c4fc80750f721284a9d418f809a063446b80be831b00a4017804d034627fa05fc02f005201340d18230809b00a40178203030a0634445804d033e280446f80be831b00bc0148203033e063c0f1818d13de09e40e680bf01660e24103873328b608e418581b90de2014447589f8831f00a40178203030a08cc127819f13da078c113818f05c6073405f83df10ea4944ad384db1c1a2064320869d13f2222cbb184bd0ae258a427042338052080c0cf802f13da089c0e680bf070a157428689f907be144c43a87b924a21d02113c04d005e00a4ba18203805202fc017820303c6089c119846f031b06340e642338052089c0e6829113a208cc445804d14f609e42ee864b10c6493c12595092e7d))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd4375832b0cfa0ebc86a8231045a22ac4bf8ea884630e3402096d9059e090414282870a1617c420f806312be101a01bc043019600dc11694e0806f010c06584b30166115c32a8043019612cc2b680b3295609ec01b93c32756167c2cc897f13d227ec37786e90dea150411784452b0a08c418288b3285a4ae43c7423182a61dac11881f50e9e103c8098a3922a508c61f8841d04621ee421491cc846310748e140378086032c259856d2966010c4f4827b04ee010c06584b3006e08c44f9867d120e19542b693ab13f6054c2cf85990a821914221833b0dd6189403786f12689110e221831313e108c602180cb29ca010c06582770cfa241c01b8655096602cca55827b0a821614a6e86410b3e27ec4f481b10cfa033c02a86450c4a01bc11886f10d5a1aac4d5812b0d5e291422c8a468d5f1e5c35781f70eca13d48a3479783f6275c0fa8fbd030e3c5201bc277008627a498b8655019612cc2b680b3275652cc33e89070b3225fc2a28547044a08bc01b80cf21aa01540d8882d13f61b840fd841d0ecb47347bd848b23851b86370920909f240e2370c4f509ee410a357c67d23a646fc8ea84f50275195602180cb0166195448445b9a372472422f8f2a8abf032c1fe8409033a0c7c1bc8a71109a299a282ca6d0212113c59a44e38c92312222cca6d2b4e218c2dc8b00889f0e1403d430783ae07644c185c684eb19ac3378c3a84e72d243b78b4084971b2c0174229a45e48ac343922082b30a4431a850f0ba50426335866f186503a65d486bf1725010e2278043019e035406d807d00ee01c42cf82231372208407481050ad6130427284e30de21abc0bd840708b22422074c0d5019e036c021822313722084227807d000a02ec03b807104ee09ec0ac810902f203a4a6c8d17044a08bc22b8797133a30241d781ef05fe03d459e8273027225ac5e2830681d3010c06780d501b6088c4dc882102b20424227807d017601dc13b827b1212101407482ff01ea2cf409c84230f7208a41bf8385152508a6114850f197a31bc6154229985a330c25494ea8273328c656850f195d03a603e80d50086033c06d8223137220840ac80e501d2042422780bb042604e4114811a8273035406780db0086088c4dc882102b2039413d844f00fa03a408480f1167a09d409c82298b0a001c282413992122cd4599866b167204e4125415981aa033c06d8043044626e44108181089e02ec13b827b104a24242af817b028203ac1d782291cee033c02180db00e201f413d82770176035422788251212157c0bd8077044626e448288210282167c07a81591679088e29d876482b32ccc33e840502b22cd437186e082b3435433e83af02b206040758229166a088c59986ef0dc31924251921917a21b82111cb350aca09cc37e869d0cfa1924251822324322ea43368b7c8abf167c03e833706621bac0bb882901ea157a414c93d2755209602180db0b3e113c06a807d017601dc038827704f6536422b899d25ca11640bd833129fa157c19b80f48abf2ccc59c896b166a2c8c09c8b3e88b308bc112807d000a033c06a827704f6157c29d853f08b1157e117822500fa001402180cf01aa036c13b827b0b32150c2a38459937220840a080eb2d39115e2b6962129c900de01b9500889f010c163c0db1f51010e01680d501b601f405d807104f60b1c0218c091bc2189c978844f1796128c05f845712b2427a22bc89d0abe192422b8f30808701f414882c7005a01f413d80bb01b6010c3f680d504ee128c3ca822b113a18a48f48f2f08b2157a163c02d071a033c06d807d00ee01c448e8109050a0cdc16388a911791146104809f04ae11444d8482380e201dc06b80d11246208240bc6b30a95203e9328243019504b625e84c50259201e06089c49007192c45043c5870e0f12400d5090c7d1fee3a0873f235d1fe63a0867d235d1fd637797108fc75dac06540e38cfa038c83c47df8c960e0c1cb8315299d1f3e065856d09664eaa3e4d057210e07ec85a47c18c86055a3dfc567115a15f217cc181110e0be407f47b784f201d23d8c2eb0c9602fa3d7c9270a864e9a3d0c5b31ae11e6e97088708d3f19344b7464397862bc43258b52894b231c252403b807a00ec41e41e38a4a078c28c413d850203e409e43c1a5660f0405f817d0c822204ad38863249e271c0d185c7073e051227ec69f0c8626842ce40ab8a9214c44d0854e808b0e341b784fd008a02ac3c04795817e00bc2158e2d0c9200a43f4455f913a1ee405f8e2d0c921a4442187fb24a2157cb408620844712a43248222889f113c3dc84228f2311d40ec863e8bbf02fc0be85df08551e0e2629529137e0d4c11d42a781ae131403b80712a5226fc1a982a7047d014618780508f030d4cad5420582ee08123b9c0290ee30de4a6746c5850e0cdcab3469380e207ba309c445008250b2241c48b2149000616c86930c261b14000885b141a120a3b4c5870b4216623a9c56b0f1d00a601493ee8e8f00a4b31474180525962393c0292d4d00b6014802c8e4300a452a40cb8052032a38fc0290f211c4e014960a8e1f00a4b13470d80525afa385c0292d311be6014933a8dbb00a4b3d46d38052560a366c0292ba51b2e01492c88d8300a464e46bb805227f2353c029143d1a960148bd48d4700a4621469f805233aa344c0291595) (q (ReplayFast.packedGroup 6 0xf4c27e873d06c2068a27ec66b1f6607341758c8b0c9651fc8d244fb8e7a02fa24dc27907a61cf44a0819e801309e400483d2891f16042ab88d90d4d12363258566801309e41d48ce71282546c1a983890606402c00488c10e7a12344c08459091e126c27d85670b22192c83b904d2d4a057a27dc31d209e3e540dd80f914c9126e2c096890d4d123e0d586bb16e2067a22cc5e508b1123607f882080131cf4004447788ee2dec5dd44778c9619245b94009875209e4a8d838919ce0024286851909420aec24e400984f2116c23b951b0712197436e81a512820ea41a9830104ca402c83b8009090745ac87381fb23350026377916b1bc20a6488091270bc205bc26780cb001255fc885930f00a911de1d494ae88db143428c84a1035e127222dc2610119116628685190a561284b11851e879b0ea422d40fd879a03f45494169a2ce41cc0b48fc2889f333c3268c04845308a44b386830d0a48a20b0d02302c23f32000c60d000110ee247859a886f0c5418d864e884f15e42d28621118e18fa20ec41d08ea0e84239441d87360e6423643c381f615f21dac64b11ca1c521d7c57909e21884b2f85a486b30d648da8435236d0d66219842f238d0c262b4819d2ea50b3e32582cf092a12e418d8304859f06741674305873208041848b7685db159427142e39e36061c7e042cf8ad20de438a88a110de03e43ac930b09350b1e2c083190a5502ae36e8e2d2d0221bc3ac89a109fa02ac10f8668857715a404b84e284f700dc94542778ac25342093c9830e7d010e3378074806f0aec01b804304ee09ec09380b30f0a00bc05f8029039a1aec03a817d063e4c2c3378699076a22dc3ea87d90c8218d434e877f0eaa56ec078961907ee0a442518728857700dc016838d008609dc13d83fb024f00bc04dc075017e020e3b7842a806f00dc13b82c712d500de1638036809712cc1714037824e026c2bb854304ee19f402580372956010c13d821301b60354171808303de3ccc1208463057629b498c8a7a8577067459f8e6f16010906538819d166907be2138171893e29c2093c09b0b0a150c13b867d009600dc84c80db01aa033c8f68f7f1372049c930848b23c9049e20f816b02ca3f6407290348137036c04d82770cfa00dca558043024e05ac0b286611fc61eac81e4127813609dca55804304f65394167409b809609dc33e90990426020e06d80d5019e42bc7808f530066117c041809b0ec21f9487990b71ed2120a025c0372956010c13b827b01b6167c11681710096049c2cc94e50cc216846a38d0108ee4dec202936316ea04ac2d993b10bd61084073838d059207bc163896b0dd62a5422c824125960c1482c412784ee0b6c2c2858702e200dc7028127045f08bc4b582319ff2059c844422f92d608960b78224824f036c2cf86eb024d08960b2902a824f03540938909045e08942c2864504ee0b6c2c385470a8a05c402580db045a167ca55804304f61bc437a881f06de1a6c1d782ed0c4a0d62093c5850c8a05c4702827705b6161c02580db0b3e00dca55804304f6351c11886eb0576049c19d801b05a6510c2108459004a25ac7fc90a509f6431215dc0cf01b616140b882310bb201542cf86eb1bc21914702827705b6161c2a38545006e52ac021827b06560ebc86a82ad044a090422c82bb12d60c167fc90a5216e419c0fb8826848300940d284090abe192459a423181b605c46a38de101aa088c06789b90b0a381413b82db0b0e14dc025822d2956010c13d86fd0d72565c118838d048204a420f96eb080e10ec2db42419a8e039c99796f084633784322962900aa0c141fe841d086e0a7454b422d8a7243ea0b8c23102e217ac6f08613116253920b8c23104ee036c2cf87370cfa08b4b1480d50446033c4dc8041006e52ac021827b04820c2c19d86eb0a161954887869512a610e420f862501da0a340b8840906b2157c28243598ca624220b8c1330cfa00947a38f4506b21e3c0b887790ef61dfc3eb83bd12d90d6633e856b0ada05c43bb877b249e1f5c1de8b3d06b204242278a6c82e305c4457848d0785195602086550a7215ac2b68ab5083e101232ac0410b3215042728ab5083e101430fd4d91211142e2cf96290e6e19f412086eb061601041fe8ad717120ef43eb877b0a1620a432286eb29fa0fc45318bc90ea22e2a285c30b0266443c0b8841f0c3e03b43a942418dfa565c12083fd1e422b5c98f8a9708870c6c569423181b6167c39b822d2c52010406780372956010c13b827b0d3a17d437886ef0b424eac32280550462107422184598abe141420444438cfa110c0fd831f021242da221d0831e96122c840441d87fa2b5c5718b892bb615a42b28a82860b26a44d582cf884e157c536423181b601042fa85a1275619142cf86ef0dc609dc39b867d01aa010c4848907046220440e2920d0c4908c61178225019e036c1169629008217d42d093ab0c8a16642a0859f0dde1bc4371827701aa088c4dc80372956010c13d895d0d6e108420f85bf0d2e03bc9b78231048326ac0b5816f1f5908c61fe861f004a3e447ca941b1f3108b606a80db0446033c4dc8041071a08c43ff94750b4216642a082410d6629344ae8909083e08b414290c0848301042d085990a820b34272822d12fe2932118c0d501b6088c06789b90b3e09dc13d86f10e6e) (ReplayFast.packedGroup 6 0x5663258304823b0bac6cd82eb026200bc1c6817d06ee047401b8045017e06d438681a30ad2171c3908c87299e174c3208366823b05f41758131005e0cdc03a811d006e0abc05f411d80ea05f417583b1006e02fc13985d30ede10ac059807d24c202e420782e3023a0562139c02f04e6090c04d4273805e2f4c0be827305d6010e05f8043106e128c03e80b884e700dc19b807500fa25142e381cd14b64db210fc2eb0716192c14c96ab005a4acc151421b843601d43db83a51069086e175821b0b8e02fc6fa8635070615841da87990345086e141832705d608046fa863507164acc05f842b0df2158410d88430da906fe839868520f102e605c87b9037e0a44139821f14de27d45a4852f2b7636b458a80f116861cf440b41bf84e627d41738b1505220adc1c083350e7a06fa1c0c6b329110ade173838105221cf41e18387066a0adc59286d905061bfc2e096f922390f0e1738b14856f09c415b877c87030a4439e827318c20e1c19a9481175e1db41f542e784e627d4148873d07021e1c437877d0f7a493c10f8a6f16922d141e18b4b05ce55bc40c8b2516062bbc197892e87870a441c08b450a2225945a1438185221cf410f8a6f06fa1e1c437838116823a845a442b7a49e0ada1c0d76d05210adea848b4a837f06fc37d427384e623e414842738e7a0a4210fc0b925660a4410f873d017302e4599421f8f7252ac32e90c3089e19243258bfc817311645a580b904e60a4205ccb0308b202e45a541c99ba20d241c040b981722d243dc8291056e29bc10f80d316820e5c259842303910ade38d8290817311645a58291017252ac57740b981721f545a48aef0f720a4402282b70ba22c944d08031145d0ade022829107620ada05cca6f0f721dfc05c8c05008a318cb188cd512ca0a4205cd2512b4e19043dc877f1abe023c1d6870915de0114103803724a23b843da877f0f720a445a08b15096602e41e189f488b311a41bb845888d30a4453794ab24fa11663dc924488474eac2b68b40854b008c152441b92864512201c5870e76158a1f5c8f3164a054cb0843c3878600dc57743c3878611fc2118bfd20e641dc341868720f241d44e29446878701dc1e1858729ba09642038de1047a4a545fe849f27150f0e03b866129ca10121ddc3bb063e0c742bc43bb8a260c6c28f4333866615642c081010c550cce3a383c3097109cebb58272857f4c94b9e41c9964a1ee40e442af97561f820e4c2bf29560afc15783b114de03d4002837906520a0c1c68db50faa4c2c1dd8b03072a052417c81c8857f0abc15f8aef14320ccc53742bf855e2c5406c89111686158435096f3057d0abe15789f481730de418d852f14de05fc96f8391017203c41b7823904fe5a1a157c2af10ea587c15f42af87d629bc1998aef006e1dfc29782af16290cce40c926906650faea558aef0c960ccc3ea87a90f6a49447708b4114fa090c0788b15132e2b62199c469057f17445a542b797da03d2114c40710921012029c2bf0666106c178806b02ee37f434a95ed0e6216cc20180530a6e15142a38585276e4b6c96c910f0dca08a419a8d9f08163d7c5e993850de20adc129907c845316f42d9833b03aa33641f58a4d09ca1bc432b822887d700b42d985bf2c0e1adc24d87a108b24e2c24783eb0a16134c2d0440385e201ac0bb80ed029d0afe199858905e2162c15f433385e205dc0a942ed845611b2145c569092a15842b2860b1b22125a11dc075184e068a098c13111a6129c03892ff00fa01dc01b9289074e0d741ad83330a9a0e2433e823b01ae034425b823f2232247408c911105961b1449292610dde257a11dc03702624a241d3807d11a61d0433e919309460a42098c33904f60e9c1ae83892a36129c01b813100e201dc03e92ff0516023c05980d701c608ec604885505d9038e2f6964703aa4ec49c584a30f72038a176c4a10a1a0bb424e404589961c241d6943910f6081c01b85cd071a1144ae1804487c7132c38483ad287221ec01b85cd071a0f8c201808f0ce6214c23580bf1c5a138c215446b89961c241d6943910f600dc2e6838d07c6100c047867310a6131c34485650c9211ac3fe886b1dc216ac278404585ee01122d2c71f0b3906be2d284f10b3a06bc29845d786f20e0c298437386e615e41bb84b886e70dcc1be84f0809b013432745a18e8e15f22cdc6dd0545162e20086d11329086e92887a907061c5caab821a8aef0e3c0bf8283075603cc36f89bb011a0c0c30e845b26dd157e8b284f72029152e2b8859c8a173f143438fc68a0b1cf413c420580e2081227ed2e325c90f4620384050bea152a13cc3a504f20f441aa8009035a167a15dcadb159e0aec53144fb9eae4392229c269197609b21f5d19f0d0a46b2004c279283a00221a7c3e707d50bf62c8881b0b15002613c86650bae073413c894109fa0cbc00483f505fa402c0af904e85fb00244a0832f04f213f41fa86d9074a0f2c17e86bb09f605f217ec72b05fa067c805807d23761ee41a7862908a6177227dc15b033e06ac14c80f909f64372246c48d0b2113f627e827906160f4c399800912821ba4805819f039a0bac1a78ce12d1113f64a0819f039a0c7435d44fb8426509c7df449b8b2e02cc009899e86c3466c341919c8323064407c819e80130cbc24d827900120f4c399894109f6))) (q (ReplayFast.packedGroup 6 0x3142bc84f100622f4c2dd83af01f206dc9e684bd11421e3c324854a80630cf401840c5821a00540188271008e0dcc05f93150cc6067c0be8569150a01ec35d84d5085500c6138810d008e02fc01880a3805e067c365808b8d761d440be403184e200bc00a80310526011c05f80a3011605f2051c10d033d00c6138810d008e02fc017819f08561b2c770886f0b8e1d64655803081170d1c05185c680db15e431f862111c213c2023c0bf002a4c54339810d04e20314023806d00ee04340168015075a031413893150ce602fc023806d024616243688709025a050c061808b10f6241449e8962828709a41b1820d00e21032096c58908025642091c0b714fa356c083835510f65652036c06d02461e144294123822a048c0cf86cb025a153c41c8622825b231c31a4123822a1604353862b0466156a08ac437056d01b621385ba808f4c5433985890da2011c9e6806d24ba0a52062c6d1021a00b400a80c5067a4c54339858908020eb4aa185af022a1bc4261806f025a085c14f8193032a0d5429c81230a02030c20f92e4818b053406281e7079904b6096806d11f504b6a1386f10dea00b40a194fd152a4b94262812d0b2e0ffc32e85fa8287052c178803d005621ec9fa4115802a4c542c483ad021a00b4368898b08b604540a5829f024621ec132830106a600f40c94123853e03743f894230a02095c29c841f0352065208ac3ad06060d4c144829f127a066200ac015017d020e2b085690959005608a801505fe094403a85c70146051c04140a3821a067c18682810da218d42da94bf01e2028c0be401584a20de4014810d033e1aec03a831b0ea24d3c4e4817d0faa18d492880151dc210aa08ac10d04e2045417f870f049609449d281230d460a2c352864b299d048e0868251274a09c408a82ff04961c3c2c486d10e120edc3ea925105d6048c2b382fd02861efa091c27105fe04343878159017d04560868271017e048c08a830b005e043403a81dd0b02056435341dd805209c42eb83b70faa494408681dd0b220bf43df8015059d077613885d7076e1f549288ee1021a05643a882bd14ca005429941238a3e14ac289851b0a320c6c0ac411584e2043401681150b760ac41dd81dc822b04340cf80bf00ea0c640ac82ea821b04341958337061610ec13882c50d9602fc1bc8115071e048c13983fb0c6a09dc2154273817e0de4365830b07721f549288ee10b8e18d421586bb0ac23d7c05887df0fd20ae41758641006e08f210ccee10dba212c31d4115887605f4154810d8da204542c4873506a204341ad82cb0d3a0864162843b04e200a41a58273017e05f42b495da86b32064175434b9ebe026a16acbd320d9045621d8219022a162413886c904fa52dc369913300ea0c1c0e64219887616243688647262a0f8c05c846d0cc602fc17586350ac2128c10c42c588760946138802e822b09c421d8115005d04a61c287050f16206208ac43b04e2043433a872f0496178c08a8669092a07cc13e936d0399045605f827301a60472086c43b04e203c4086864702521cbc08a824b005e02fc0be837904e65212094c43b04e200bc21d810d04e204a432380bf17a601d4985809b0d761f541ee877f0c6a24b40be41298876043413886d10aee09443238589005e048c0bf95b904e6026c05884b10d7602fc2e392350faa494418a824b0c6a1584abb87e908ce1a7432082eb0dfa1f6c490862c821b04342c48401262a19cc35886d106961bf2086c43b0b1209c436882c5021a0b545e9846d16ea0d649e7876725ca16cc03a804f1e92142401b80db01aa1e8423f404f809e0fa409443598da2162423682c505aa0d6416a82c50da216242368b75021a260c1d592c1137618740a58d0127f202b446843598da20d62236c48f26210d664ba850685ab090c086c2c5087612dc13886d1021a4c443a1846d0aee02e43698358821b10ec16282710da211b42bb810d1ed20b54283448fa79a12f44d2446d97a61e52162c72f087609c436882c50697168c1a542c58dfa0b140f9827d10aa073213ec03704f90aa613882a908772f8c39b86d1288210ec33f927712790aa61958337061606145e9802f0b8e1aec05f839709e61d8c3ea86030c6a0aa4215446b8a3a02e20a1c4bd00da4f340a1855283b31ce40ec446989ee13d48104461a02e13e48c5445da0ea05bc8b4443b8b0a10ea22cc66b0955113ea0a80b10195108e12c96fb2ac2135c35a89b5080d0d869c5836127161a1434391a482032e8453f81011705004e009801b00fd103e01b80c110f603720dfc1bf20e90fae0608a1687d3008400d80c6878712a405c436b86d6459a1c0c4612a2d0dde343907286d71a148b64367807e018c930858506ce0e3403f94e5222211440154367a89216ccb1f4327833a29aa182c6ef12760b32173c16d1c0a3e9a171c1530e264072123c40f017107661d3824704e221040ec858105ce0b8c38981532b3e220435381d12d610b8e00482e285cf21040ec858104e20dac38981532ca61a9c32581bb2d5907660cf884104e2076400481530e260e9c96296530e4e05f407c8fff284e3e2a0ecc84104e20e9c171871302a6567c03a900f03b2171a171c7c706d64e6c4a540fd82b603f2163c3bb058e16ea15bc55b061a1602157c5b725ed0a8e2dc8f2508ba3c9a148c3e90171) (q (ReplayFast.packedGroup 6 0x26c274822b0762010c05584c9006e1b7410c82ed038701f4435875504fd026e055822b0086132401b80cb0dba197410c8d2110d621b43d68757125a026c01682b9065608ac15b837505060ea40be838f0d8e070a15bc03705d508ae01b82eb017e00dc02186dd005a0ae4055856107061c5443587ad045613a415e82b729f50af601682b9045613a401b80430dba02ac2b083830e2a21ac3fe87b70b3a16940a6422b806e010c36e80ab0ac20e0c38a886d0eae21ac3d6865d1a4200b415c8283057a1edc23a822b07520e3c363832b0387070c1f242bd806e010c36e80ab0ac20e0c38a886b0f5a00b4a7d82bd056f0adc2d242bd805a00dc10d802e85730ae40178721006e02fc0558561008602fc32186cb0ee10ae6021802d006e1edc15bc21b0bbe10ac0be82eb0d1e21aa021c0bf006e010c0dcc64b05d5010e01b82eb00860adc122802d03721b341ce85c7057a00ba0dcc2b7037200dc0928043015600bc01685610e2a09143cc81cd0e82541a021c2b7037202ac2b0803707620e64175864b2ea62f4c15b83b1073200dc0dc80ab0ac21fa444b824500850ade01b80ab03721edc017817d05d620644368757125a1aec4358755039a192c03e827f84a202e4348422b89e22f4cae385ba8373090c016412990de1d64985802e8087010c0be40ab81560054094822a824b0e141c18a64815700b401b80ab113218d2055c1b905721c4c0a981cd0c6a1b4c13e802d006e37d4359932f17a602ac7f78ffd11821bd40928ff5005601cc05c41b9805a1e64094c7b7005a0cd41c380370d9a18d46fa86b30e160adc0dc82c904fe0b1423784650252136a162c0bf039a0bac4aa817c857300b401b822b0f6e18d46fa82b8857b1ce448d42b9870e0a0c19586b3059206e415bc17d017e2a04175422b805a00dc115802f0c6a22645e9817d017e073417586bb063e1e4a115c02d1bea18d2114c22b060e01d2055c0cb017e02ac0d74221a31e07748c1421186ba59241e341b38672038a0d3d34716d505e613881a9212505de02390aa82eb427413890ba8203010420280ef8ad6599a071c06d0662038c19b822901b201f4110817702f20c2c59e80ef0b3e08b437586f50de2310400681010172069c0ba92610dc105d662a828102e9069e4bc8c31190505d655594bf196d03be036833101de038c19b822901b201dc03e822102ee05e406b80d1034e05d410888211046106459a81090cfa06cc53642118ad6130445184e50de20f420d3c0d101b62cf4185800d034e040405c8210820304045c18b930b6a2e82108d261056e09b42d38f0504210ade6fe836504231b8459c41a7a4c2036c59e867d02122cd432481a715ae02e40fe41b3967a192432e8aed012e3cda0d3cc09234903be19b807d00da1cdc4b281b301de1bb419183df034d06ce39b86e706460f7c22040ef80ee05e403e822100da1cdc1e892670a7614e44b28229056e498406880d701b6038c19b80d90b0e05dc37b8dfd0d9e06cc077835306b60d8c27f82690c7a4fe480581fd0172040442f8b6e8367034406b88211046095c805865d042217ec0d942b79f5201b2114c01500fa01b40bb8007056e088403e806d02f201dc114807101b603449798767184625ac8be827123390ade036858502ee140c29c94fd28810a9e1c6823e800f1614116800710510886071806d02ee01f4a72858524c2088419b80f4844312cc2cf94e50b0a2b5c59c86f50dd602e437042058c3e06520fed179036e460a0aac20d22e9038e03681790ade0efc1a98f6101ae0274116820480db0cc419c806c8107139c25e93d51bc101b6041807102ee07f405d806d066e03d42e18015006e01dc0e681550182038ca7e85070dda08844c68351252a33cc3fd422183aa26ba071c1fd00e205dc05d806d066e03d400a803700ee01f43b394330442208c20787fa810701c40bb81fd017601b419b80f5006e01dc03e8179061654a4153835b06c6038ca24943309fa16cc49e83e903aa03743c18641017e020c93888a28107020c3b940e382f207f405d806d066e03d40bb952906c60d6c01b82a700e2170c00a807700fa0734a7e85070dda26bc0ea8cf301c50aa689b81b7226906b601b83ea80db07f431f80bb006e01c403e81cd02ee0c2c19b857900da435411a84750f2200541ce84730b0619c417286b90a0e1d9c89f406d866e2cf40fe80bb006e05dc0bc830b00da06b405988c10ae2208445194b12c521e020d6c207006e01c403b807d02ee05e40ba81ad081e52c41a9835b145657bc27380c907aa1e020d6c207006e05dc0bc882305ba06b20fec02f066e07340bb802d2016171c14c819f1ffe0c2c2c790ef0fb21bac3d181fd21d90a562108526852710841f7428b8842148213bc4210a5109ce2108410817318a405c4271886602e2128c4a3017108ce28b80b8842f143c05c420d885a02e20eec429017106de21280b8835310d405c419b86d645a2000c1f5000106661bd87ea832b12cc22b40858762021207ec0fd185105362b2882a828f00dc403413d86fa04f20a1c38f062d03d61d880f4825b15cc0cd4123806e1aa2089c00f022504362f5861281f300dc17b40c58bee1c8a045c56f1ec200f441d401b8036332a00ac43b0029011e21780b88063067c04580be802b04342c482710da2005498a80bf008e) (ReplayFast.packedGroup 6 0x57c16a8f9300160c7c07d82c1090a06bc5ff862085cf0b9c84742dd85ba1aec01782e5863e073216ec2dd005e00a401842dd82fa2f4c05f802f070a00a43c983b90faa2e5c17542cf8cba1b748d542c597a641f215fc2450f6e163215ec389005a522a10fc271036e481208ac11503c216ea10dc21b043d0a06927814483ff522c2e341d98532002a0d5c17d017e0e140ad8713005a06ac15c808501f6571c450877d0c821924325924f002a10ac17580b3224608ea0d5c5c702fa02fc0ad87130356068ca8488750efe494429795bb0bbe1f340cf41ab82b60054389413d86fe1c141408bd30e1600b40be81d903460e7c0a288752a1e1ed43a481ab027a07fc1c480b328f1076601681d903990ae615c819f010a02fc46385c685730ccc2ad862b0b02155c2da830f0a550ade2e293e529790a5e35d80cb08060a565008295089e27444ff950f103227c44318009249e309c4f642958d76113c065856d029a12cc2018a0113a227ac28280b313fe2ecc08f94ad0cce50fa149c24704a247fa145c207075238043464287940209e63f186ba83fb07f40aac27102a909de1a8941e8457281450a8a2d044f06ec00541e1822a18fc1888578830f23f427c84f5206d026614386ad0f65021e39b9509175102061e987f5251100cebaa97071881002e0f0808105a6021c16280330872438422290e50c02061c172800b00a60bd486890ed00b609cc11587f30fee205450686c327720792040c08101320bb20f0c2dd0101026604082dd0102056c35e408781020b3c86e4081858a00cc21c90e1088a4394300818705ca002c14a88092692122c1398f590912016c13c4069857a0a2a019c2e5058a0a5c6f6904d00663c1c039807d01920154034816f02ca05ac86e8fff1f56039420f81e1010e089c96c406981960fcc35d4033858a413486f803305ca002c22f82771f56023c0c380dd00d2438422482b701023ffc71281650571020616282b700fa00f4172800b08be00cc0c380e5002e21ec040806721a2016c13987ef25761d7c149809909920614af14069811e0b9406e82c500fa01cc82690df0066002c22f82771f5600f40c3843f21ca43cc3f384fb0d0e4bac034861b21ce0a549fc816510f63ffc0a592d8830f0b9400582c509da015403e80c9209a3c1c0c390df0066117c13b8fab2e963ffc27b82be84ef13440b58277057b4aa4149418785ca13b402a80c91e0e4134162807d088a10e487290e109ea13dc8768fff2e96518c7d590d102d6061c0658a7d13a60af42ac42bfa1c210fc15f42e585ca4374162807d09620b3c06542ed9f5605ac82642e5858a12d416281b3087a01cc25880d101ae032c826816502d63ffc7d580e521fe4b6420f82f5284626e42cd42dd9ffe059482642c5858a438410690e521de0b7437a90dc85bb0b14870820d21ca06dc86f85eb21de1ba487681dd0016393c868860f00b60b6416e81e501a2511c45a8f5885bb0b14870820d21ca06dc86f90ef0dd243b427a810d09921e749758523059f05bc82642c980820b22162d449058a002c3f890e90c2a439413890df1cc61a0487342c9880e16cca2442c5808e06a486f93c321c90af631384ed095e015400581d710aa0af437590ed09ea438415fc06909f50af60d988f701950ae63c48294856f181c3078279a1d221cc868422b891243a2113c2ef055905de0bb9094843301f421141f196aa0de40f88037044e08645b989b717b5089e0f8821915b6213c18c8b16843300b46fa880f03920c7c56d41c98ee21584042414d805a1cf442e411b82a622cc9c98cd6815712149af81372579026e32681c8810b18d40558b19010a2bcc1bd809b16ba046c59b8b5b0c960864594839f15ba053439e8279160e19b4430421981362d745ad808515e6192c08d8b3701562c641bd8009160e0e8433682fb0d162b740a6c11b166e18d444f80b882370214579809b16ba213c05588c51631026e31a85870e6e00545ab809b166e19fc2b18b4d0786046c58395330cc6112c2bf8247092620149288ee116b5046e337809b166e18d439b85870cfe158c5a683c307b62d6a04dc6350ba22ca439b808515e602ac58c852d0f4e09e433186b915ba0cfc583408581562c6431a94ab14e62d6c2b4809b19ea2cdc2e88015165202141cb891313f1026e31a94ab14e600dc0558b1916ba026c59b873d29e627e409583e081572b7408d814d166e08640558af30c6a2d6c3258227169a206c4e7808f012e3ec4539422782365dac31a414d8f32046e5ad814d14e6046c59b8b5d01562bcc56e8955160e0024a878b28829b18d408d8b3701562bcc9599415169a023c5ad881b10d61ff40a6411b96ba02ac579809b14e6090ca9b8b4c815718d4a558a7301562c1c022850516ba026c59b40ab8c6a52ac5398b5b0ad22b740558b3701360e645ae85870432046c3b842198c6a0c4c2e88b2882372d6c31a864929ca2d32055c03728be18d204dcb5b0156026c1138af28157532c5ad409b96b60de404d8b2918be2b7204dc19d13f206145ad856904260e6c38c863501362c6408d8add0b0a0c64a7287710c922d3204dc037013606d4583409b813627e40ce8add0f1a3a2a04dc38d05060ca403e82bf00fa2d6c1bc8b5b0c6a026c5a694e50a86012a04dc3c329d5010e8fe81b723d500b605f802d0572)))) (q (q (ReplayFast.packedGroup 6 0x167c00e802d096a024e2358084810f1eec016407b816202d200dc14d0036021c03d8093167a2c7c01b8af9012e214400e4097831a00b2049c01d0126046453d4093829a29b400e8a69063600dc4278a6480f7021c00d801d029a00dc03d8a6d130a29a418d8511010a0244a7a8a7a80f7021c00e803700f6024c32180970e320e6c0f885650ee20c7c2214097806e021c049864300f6007401b809702322bea04bc01d01ce007404881f116423b842b2831b10d61dc43d6834903322b92049c07b005a15bc276801d006e12cc53e94b301262c8457d831b02b214445878085021e2b942188ca4812701ec1cd8037274a00740498ae9063653e2049c0b1003a00dc0ab864b00f6094498c407b803a053401b8aed01260e0c0428091167e19ac03d8b35016202d4119408780360534016808701aa29b2043c01b005a025c2e880f106f2021c53d801d14c60c7ca7a4087810e0072078c03714f22be45b482432a6e2d4a04bc09709da00740ad803702a603c453c8b2f04860c5409a86430cba40a2078c01d012e00b407880d581aa3ec2078c37909da056c0a98a6b062a04d43ba902d0e6e29ea04bc01d06160cac04b837901e237d40488a6b0eea29ea078c01d006e00b4042856101e215bc12192670c8625cc0e440f194ca1f7c5354097803a29e4043cdf501cd006e276801d005a006c04b819d010e03c407d80850ad602446cf815106160cac1de89730fa6493c3838037003a06741de87d50efe00b42b48d5f0ee2023c320864309661f6a043c087003a067401b8138810f00740ce8037029a4c8418f8087010a4abcae34087803a0c7c0ce8037029a4c841de87d50efe0b0cadd818b16a6023c043823282732b8c4018ace812f053401b8aed167a192c09c881910d61d54431924f15ae5cc4195886d0eae15a400e81510cb6023c04b8b3504fe055e05a80e682a3007401b80f101f6021435993fa8273007408cc09101cd006e00e801b01cf144404240938a22007200dc4ed003a024c119802d030a12d400d85b30c5e0f6200dc02d096a00dc066801b0d5604e40e286590c5a04641fb84df006e190c0a6827d003a056c016859f0de2039c0ab87c903d2054c0ae4119805a12d401b974d10ba13743d786f10c86046209cc02d096a16f409c83f721b21bbc2cf4139829a09f41078037005a19740a8401b806e053401684b504fa04e41fb801b0cba083c0a8c22309d504e601684b51269006e01684b5006e1964752814d04fa024400e815b003601bc3168139036207a43228624827318b432180cd06761e944768118803700dc01684b51d4a190c066801d02b605342df834d097e0cec620801b2806378408cc15701cf0aec571409381224a5c94a802d030a024c25a814d04fa095412e825f006e15ac276801d0b32088c2a2854707264a7c1b787af01aa01cc03c8419220600ac07380eb05120574aaf83f0812708cc00e409192ca00b2043c037016900760168091006e0074043880f2ed6280404989eb13de213c18c89e8819f28447068a0a8127053400e89f2810f00744ff814d003a27cc01b89eb13a20244016881910c6493cbb58c64803b02440438093005a12cc111856d01aa01f403b801c812700dc44c4087812201f4043802d0966167c0a680cf01aa06cc03b807104fa08141a086e90dde24dc0cb81050065021e016856d09664eac01180f50b3e53942a38545045a053401b80cf01aa17540d9807700e2015413e897f040a0d043208821032e041444980eb18820db434e8393130a2cf4388825310c6493c04382511351024606580910232036c01682230126053401b833104fa0e4c06a80cf0752106403e8821000a0be2049c02d019e035406d807700e25044049822300560d5412b41198122032c03880db01aa033c0168037045a088c09c882102320b8209cc3290506095c20c835d06aa584c0b995d08123032c0d98090825f01f40654091819602440a6827d01b606ba085d2f30dd21402048c0d5006e032c016814d04fa033c06d807d00e208b411184191042070c930809301220d94074c65d0c860a8c0d482908127041c7b04091806e00b406d8fa901be01f4038822d029a09f406782230832070c2cf865d01224ddc04980d9059a1bbc3e08178812700dc06f80db019e053459e815f0125037e8059407055e5002049c65d00aa024c16686ef0dc6055c07440938e0a0eccad3886310d6493c3aa812f04fe2e8c5cf8ba109762e0a048c07d24c2053413e80cf005a036c11184191042037c038822d038600dc32e824503b6042c80580f500aa057c1d9836d02720f0c0bb81511e6247f48ac830f0122024c3a640e9834a03a45d142a3a42608348fe4291843e47c20e1c00d020a04020d7c02d0446033c06a807d00ee1064482800682f32b6c567953715c905de2dc8381054505760ad814d006e00b432e817501aa3d8412083fd02ee067457680971de6057477a4177829a1024536803714ca04942b2802d1dc21f7c43783270eb20c7c1db839b0ba229ea0bac0370c85057e0a680370405054679891eb052216a208dc1750b2a05e40bb40ed805e03b400a81cd017e03d40be811d0c96070c40c40ed805e1aec076817d017e15a4542819e81db0b745e9802d002a01140be832b0d76260c49581cd03ce22cc0a893930236060407682e7060a) (q (ReplayFast.packedGroup 6 0x20c00d806d0bda0cd41e986e9249200040988f69007e01fc98d93bf082a0132041c00100da17b400d8083010e260c0da8198810f006c08a86d3002a07c2041c06d0bda0004109811c80db000400d808d00da020c076808700fa3c14b348198810f03b439f81c4810700044e3806d8002006c0368389010e020c37a945d0ff1020e0518087000201b40988389011a006c1e9873304f61bbc10880db024602cc5048082814701b400d83c5066a1fd41e940878002523c036c001011a006c08a80a300fa01b400a8f69039a08d40059563010d028e08a817d003602fc3698bd3070a51843ea80e3008a028a071c01b04960ee488487910a25023600d8391015e1e14481408381961d040af4081a7ba09ca034c01b0a4a1774113857a809b006c16b81570d8100e6076873e8003501c00d800101c600e41fa800b00d21bd4377873922e245bc046808102a205e402686bf05ae05cc7df82a109a615ec041857c82f30e8c925832c811b006c7228e43280e002c0bc808d0b5a0a620bcc01b02460b5c2e3412380be054c96c82cd01060ae2034d4070036002c01c83f501c600048b994950de60cbc19a81bb057201340418981083500e6a03801b0016048c2f3865d0f425a9422a8631088e10fc01c91af233212248c64039888a10fc00d86ef0dd205e489b91352282450c27a8039099e01a2091d4070036002c18580010316048c0fa91450dde450414e848d070e5c441e5418ba80e006c005913d02f307d40e640e38002501c00d92b307161b7432e948b01c60c2c1e98ce70dde1ba4b8881a5001644f416c804c81c70004959865d0dba006c8d586f522d5000600d8001022a00540bc818b01c607c60dd871302a61bd480a40e3800205e40c594070036038c8b986ef2a8a07c20c5c6d30f8a1c3a0bcc001022a005488f94070036002c0e6817906161b4c387807d1132021e086808682f307340008115002a447ca03801b07ea0bac113818b0dea1bbc16a917122ca01f40bc84f50b460b342bd418b8036062c0e24001a80e006c005800101da073439f9145038a07d40c5c0e322e500060c580b10406000436b81bd0c62111452840018316080c7b494070036002c0008123042a005439f80bf228a175c32581f508ca53d42984215a80e07c4195838f05a23cfa101c5750162179c3d086590c6218e4223844508f907c6a0381da8003006c8d5913d034a461437a86ef22d6469c27a800083170b4ca03801b00161b7432e818b1bc246ac89e898322f61bd4377803922d6469c1dd860881a7045400a823502fa02fc069811c82f3006c8b8901505ae13e40bc40d3805e1b2c06941238a1a1924325849d024614620f4c4892339076e00d81d88393090c215417b80da05ea0bbc01b0ace14341138548828b067c1a28084822b072405f802f022a05dc2e381a3028a21f43ac858f033e178c08e950f02f907262e3873f017e00bc1bc801b0392076c18984ab08b21afc8d785a72365076e1bc8c87034507262e58c5f0a49066639f801b0ff104560e480bf0036068c39f9173033221f43ac81db005e045406583150b8d076e1bc802e822b05dc1db87450eba04520e4c30b005e05dc05f8379076e1f4c0d1924f0331071600d82c48377006c3898534836315942ff4087810e07d415441af819208e20cec31b033d0666b0f8800831b17c4526418b8e7e0b3a0c2c1dd210105e607680150d8105de386802e82eb006c0784171810a14442e9415f844a08c20aec52b0b0206ec35341598abe1bac0abc46908c1054623284ab037615720a6c20d036e41d46f0906e8087010c02381dd23c500de30886311e0a219c0de80368273006c06893df06c10486a2485b300360d9ca004119843e0a4410691e281e345fc0db918c81b70d44a35409ba2f606dc8c24091a30e06dc8be4087a2c606dc8b2407b9ede06dc7b84037864a0f7c9d8402d803615bc6fc801d15ea517c00e856f1bf22c6c56f801b042a089a00ecb390ade37e400e8499096600dc0168c0b2a7633a2016c02d006f1c6c5b1401d8e3615bc6fc801b003a021c03d8036810f15bc6fc871b003a37d43308b610a820a940438af516c6214458d4087850e2874128953a803b021c058871b121219045b080850ac20074b4040878e3615bc6fc801b006f2d3c016865d183a1a7c24f9190805b15bc6fc802d2a6e306a016c71b1dc2007640988628037026c048801d0036021c0a6802d01aa00dc06d8a8f0b6100b6043801b006e2bd4016809b1bea021c00d8b1b0ad600dc56f84310376048204dc0870036053459c801d0036021c0a680f101aa00dc01681190b0e1cdc2e885631106026c09c8abb0c062b2209cc0870036220c00e8763024b0c54595409b98262b0464c8ce3062a026a08cc087003600dc078801d029a035447140f1810e006c01b802d0ade499c06d808515ea2d843ee88c281b7006c0a680871671035659c819d14e9021e00e815b029a00dc016808701b615b42b7856b0b2a19740ba80f103de03540b2816b20763f8407dc079266503c6016856b0ade15b42aa801d029a00dc85680f1167a049438a886d0eae127c5f88b81154d03c6016856b0ade15b42aa801d006e2a3c04280f10e2a21b43ab95c702e103c624f8b5281b700b42c280db0b310356049801c812f09043268a65033a080a043c087005a) (ReplayFast.packedGroup 6 0x4c00883c7133a07b401d4011802602bc0228799003649240084045866a006c92480292a0200ee007801b00ea0734ad685c6803300ec00c800f02b6004c1c683fb0036005401f8045007206ac40e4045803200ec01f801500023d7c0e38045125601ac09340458026133400c800f02b60e341fd80bf0036092c369871302a600bc80a8faf0c6a19043cf403f802a00a4007815b123606ea01dc0290332006600080290032006c00980b3001e056c01d93b7023e12c49df403b857a004a00cd2b30026006c00c836306ba082c19a896103961ce42a8801080334acc00d801301660d5c1c68239000616b401f8011805219f43a08335009a003c00d8050800300a4009838d001e056c00d8011003200840c18209035a000c000803b0b5a4acc0a780450cfa1d0419a804d00a306ac80f404d844a003a022c03b00320084009838d002206b40c18209007f0e9c159827a80770004009820900360e3404f823f0c82060c01080190052003c0ad80bf07f6066407980750da6053c09480152b4e1c4c0be85f3202900060098209071a006c04f898d047e060c01080190052003c0ad81eb000206640798075029e0054389866f203d000600d8013071a0cd41e58335001e056c00c802100260e3400881ad0006060c10485ad029e00a400d809f047e26340f5803b00020e9c3a080d1037e066c0b1901e8077004c00d80a708a100a615f8045002700a40098009007e0bac01d817d017e171ca8781a2807f003c0ad8739002a06ea01dc0bf0052004c004800f02b61ec4959865d00360b8c00992b30cba006c01483a519ce0e2c4a480090f62003c0ad8001078a0134028803b007e017c381816502d6019c9c7901c80cf006c7e3405f801e056c4cd93e90b8626b49c78cd880a3003c28a84a50a3d0136014801312920e9400d8ce70eb600fe031805f29f9004e009802e8053004c01782eb005205f405f807510322a04431924f04761e6414c4029843602fa009c03f0052003c1758375017e0c24009817d0b8e01d418a8201269e01343ea40138762004c07682eb007e00a40078075040201343ea82e516ed0136325837524a2092475081c9033d00fe1758051017e192c1d88013007e00540768709001e056c03388b3009a0e3c1958cd7130602540f381c680cf004c00d901d125651fc0ed40518762004c01f80150ba603b400781331256076c28884310ae6021201fc00f02b600fc0dd81530e260bac365801b017e171c2e983090c960c543ef815902fa0b8c80a85610cba1e84378863501620f5c20b403f802a004e1d8873f017e068c00981b900a1004e00d938c801f006c007803f00260a1c38c80f6802700fc06580130f0a00fc2ab800f0d4e192c143871900a3006c39f9295253e46aa01fc013007e1e1405b8f63009b006c0e781d8807f004c05d800100361b7432e81cd00da466a007c01325660e2c06581131bd204c436e865d001e041c01f8013256604ba01fc0010036101408c807102720a7c041400f871604c419c801b19ce0d6c9e48841022620f404e800f120a05ea007c38b2a364acc09886dd00360cb4b55800f03c605da009c0130d7600fc01c80010036073403691a2807f05f419e80bf0262006c4208009010e0a6a009c013007e0a1c14b8719022900fe0be801b007e019c0268841026253fc034808d00a202fa046c001003614542a7864f0e560744113405180360144066808d02a2002a046cda7010f21d4928835880a3021c02840698002006c034852503a21caa043d68d010d01460a884ab0aba01442fc408783421642026c03f017e08d4022804c807f00fc033c339066e08d201fc03f042604c408e8234807f073401f823500ce4354000801b227601b603e80b880cf045411480d2807f0734000801b1082435406f8854801f000400d803f03da4bfc2d987a1001e074c241403f8002006c036401382fa000400d8015022a1aec19c8131002600fc0f9806700db215403e96ed0172466a033c50d0a32146c28a84ab070a15a41da403f8026005408a81310672000400d94ff2016073439584830f425642009c0bf002a045409881b88003000430b801300da0024bb44013810e019c01f82c70036004c8b94087800200fc03382c707ea1cfc00a84dd0026006c8b8916509ea174a033c0010c2e019ca1b936f12560662033c001008a019c377836500260a0c01c838f0f65019e0228013007e000430b801b038a39ac8b9838f0da6026414183a92df20d3a022c01b036a011408a4013807e000430b86f50e62004c19586ed27d2141c0dd40138002185c03380132ed1019e01f800106760bcc30b87310dea006ca0c800b051e0574034816108f650d2009c03f067600040f38067007e000430b86310026051a033c03f067600040f380f9040e185c37a862f07ce20b41c881c4807f01f4036803f00ce030c04381411041019e0008067007f000401f86170d2500fe01f807d010f00040368331067a13740f383a90c2e006c318872d037a221407f814702ae01a201fc06d066201f4000806d067a05040f380090c2e006c318872d028e002c0b9960d007e17bc0528083896e0372036c3650001013601787210d960b7c0be403f81ea0ac2000c06d0bda020c19a801b078a0d6c000838d07a61bbc16586e9249204c47b4803f00e64b64283804c807f))) (q (ReplayFast.packedGroup 6 0x1d4047807700524bb407840298366001c03a807700fa023c03880a325ce006c0fe84070bea1c02003c1b300fa01c400d8113006e001c06892f3279e048442a801b2892267406b8121047a00a423b919a805309c40144007806e044c03e801b000e03749ef804d06c201f4033404d9ed200da003c007009a00da003c01b022601f401b807700e23da4a2480070b6616f404f865f06c1019e4ce9448800f4b9c4828006809b01f40388766806f044c03e801b006e07740db804d015e00348bb404d80fa044c01b80d1009a003400d81fd00f600042488090809b035c03b807d006e06dc0ee81132a820134067806701ea091c5558caf0896172459e406780fa1fb2026c143097a05cc0774037809a044c0338069006d033e00d80ce80732e8410b8ba2806f035c0d9807d00ee006c0fe9183001a398c12c84070072026c11e800b0bea08640fd8b6d2311000601b8000824304840004147976200020a2c1c30001007600e8000805b00b4000414397d20002055c0ab000103be0778000820304040004033806600020a0c3f30001022e0458000800f001c000413da57a000209cd35f000104ce620800082630814000412f8a0a0002096c965000104a63028000824f06540004123845a000208ec7690001046e1118000823319fc0004115849e0002089d4e50001012e0258000820f226c00041039f52000207ed4b3000103de2f480008047008c00040f392fe0002076c9090001038e49a800081bf227c00040d985b60002069d3ab0001033ea798000819b52ac00040bf9f66000205dcf61000102de4338000816b4eb400040af8cc20002053d38700010296961800081471614000409b8ad6000204cc5870001025625a8000811f12cc000408d895e0002043c59f0001020e2cc800080eb164c000406d8ade0002035c56d000101a600080d700ee01f406894e500364bb401b8c090136461c78d917508c6463439b86e904ea09b41b283a919b624da033c00129ca01f400d866100ce011c8c04067801a09448ef404d8366013400d9164809b000402694e5036601f400d81dd041a06dc03380d101ae01a48db8f79006e0f3a034c001041a00347318de104b2550478b823d14ca3ca40b98be9204e13dc57a4067800206cc03e8661001a46d2026c001009a539400d907100fa006c0a6405f80be427c0db909280bf07740239090809b3da400094e500fa01c402686610b32003408d404d8002006c06880d70fe24f3ca248c23133a04847a488b9047a069a024c0010b264b9c0c29082808b000403e8077004653941028d7501b100fe01f909f0352428201fc1dd041a42aa01cc0010966006c0aa825901ae268a014c0010966006c3f882c922f61a048be400984f2000400480290a0a00e400488e7000252ac4e84039807227fc1c28a01001249144f94039852a000200bd07109ea0092004c001007e002406584b3003627ec2cf976b140219ac8c9800f0cfa460448584f502a6465c1d4872528c6114c064890880130024128800101960a1c00d80b104864acca55856d016a10c4115839b2c3e27bc43e875910ea49443e180ce8013000412880cb07e60a5c02683fd13f65dac50094e50a8a12cc2cf822308720fe41fb8079007215b400d804501660374240805f05b6099c39288c10b2e50e40ab801703aa0024009800b06e203f4a7a81fb0091017e33591871cba3c7427784f5090e06244e840458002094406583f3052e01341fe89fb0966167c21c80390036121400580490d0e07dc0fd815902a601449c8804505e2066a028c48300a644f2024d183009213d424591a11ee61bac43989a6809b000412880cb07e60a5c03980390966006c111976b0892012c0558a0107fa440c26e800b0cd601148ce404983d2460a022c68519fd00fe3e780008073032c01c802f04a100ee000856d0c22040c91b867a8073032400080cb0966006c1288f69088a5dac500866b00623dd42459186806300042b686110f3500be0008445032900a6514867d003641e200fc73d000100664e1800080273f2c27a8fc0802352d4000400f80c6440a004c207294e4a12000c0130002007c1c48011074a0024007817f015e4acc00c883c801f007c00880090002004c007815b02fa0ae4a2d8733017e0f045e285df0de215a443688eb0eae023c0c8401180ea02fc00886cd005200bc000819f003e4acc0098389001e056c00d813d03fd00be000819f003e4acc0be8011001e14bc140877c8053004400081a3033e0f24215401f80220004009800f02b602fc0148bd30f0a007c20e802f085606740d8401f8026003c0ad802917a60e4405781931bf214f40bf96c30022045400f8049051500a60178011033200443868115017e0004009800f02b60514096803080330adc42940118026003c008834301da0054b6181708023004c00d87cb002a003c0ad800103c2054c389801b06764052000c00f02b6006c008801900520004369803b002a1c4c80a400180520004495806b130500a60088029033100060098039015e00040a1403b8022003c0ad8115002a054a00cc0190656004401f81148033004c01c84cd0616004400c800f02b61cfc00a832b017e092c45381b1085500e6008800f02b6006c5e9803b0e7e00e40d58015103900ee008800f02b60712008c33500360f1492480190052) (q (ReplayFast.packedGroup 6 0x400280870dea421c0b3816d1fee3e7c072843f00f243fc01e8018809300140a3403f89ea3fdc1b490a2803f012430883ed00020464002801b00f200e437486ef0dea00fc33b867d0c66082c0918005000210fc01180c900e6032c06680df0036006400f85ed0256036caf7825b008a05a40f7906c808b0c7418f8c550a22314a00fc245000a000421f802300e6032c07c80cd0c5e0f9c06f801b003e4f0415a8e05009a03540128045211641848438fef0bb6015a026c18703de0fc2022c125167100fe308823d008a17b401f867880930004002809b0092111402f84e0809300140914047855a04aa022c23d2246590a01fc20b054d007e166801f280e0a140604007807e2ce444180070ec61a64678403f826a235453589730ec6021200fc2cb059a0e34a03400d801a49840008005007e0014043800d00460024119802d003e0112003c9e1009a2a82000c001000e00340238e0500460104906801b00120184024826d04662c22024c0230012001c006911f021a001402e8087015e007c37486f500ce00b406a804902ce3fcc0ee8ff080cf003488f801b02ad01860118009000a001c6f0806b01fa00340238e05048a021c37a822e808f001c0868de1008e15049ea800500bf1bbc0434047800e044c6f0403d897a5c32006c007014600f4089800c807b001405a4039800a021a003c007007200f40118009000a011c7ea816d00cd011e0038039007a06dc0118009008e05ac0b680050066420a023c0051ed23f6a01ec039000e008c004800500c205ac01e8005212500f600280070046002401c806102d609c48554039800e008c002803d008e00e4031807e808f00147b4805f0b4640c40db9036800f011c0ee8069000e3da402f85a3205d017e0118009000a059402f400780d200f40d480470046001401c8009212a001c0b2806d01364ccc81940698352011c011800900d23f5c0b5909480d3008c0048069008e05bc0b68f9680d3011c033c023001200cc7e7816b20fd00ce002803280c33f541388fde805701ac96689b501ca00aa003c0050106028c930400580d2026c04a800524c250cc00380a3097a4f344da93be800b01a40478095003601846f080411cc6101c002806700e10016034808f00c2378401180090036398c04a8075000a01dcb3a816f02d60594044835f230a08347f3904100f64742044c07700c2023c6f0801b01124b5c8c14089812a0184731808f1bc2006c03b820d00d2008c004967502ca05ac0b7800500ea394c8b48fc5203601ee26c8a9f1c0901de0308095011e0104203806700d1018604a801b03fa01dc04a8061000201ea030c02300d2025403086ef00fe00f4273407b80d201dc03d86f500460024068801b04da04b437784e700fb3814117407b80ea12f436d810a80ef02540ba4071a356468c34091ae80d3025401180930011019e096929480ab190c06682410c921022026c13514e9007600e80d48043008404e808a808b08cc06a40438dd2006201cc043035200e2021c04303ba011c8f04043a3d206dc8fd4039841a09c48ef4037937a463a003c0a3000d00ce37a8086804701c403e80070a82028c9738033004600a401b8107022e040201bc01b03f900a603e8071000e028c97380290066008c03b92ed003600e2019c02900fa00cc038800701464b9c02180370cc6006c0fe807d003649c41b04043806600a4043807d00ee01c40218de124e25bdc05086ef0229010e00d807d005201c400380a325ce00e601c81dd008e45d201cd181036e45da01bc0330052021c00380a30a8606cc00d8037017e01f405b807125ce01dc377803925da09448ff81b723d900e60d9807100fa4b9c05980a1015600e412680f48073006c59e803905262fd201cc64b012249c48d24037836600cc064802900e201f400380a325ce02642a180770036010c05380d9252a00dcaf68277008a4a7ca00805510aa00e409c80ad285a044407a836d07662cf45b7950f1751011600d80330192001c06c8071006e57b413b807d01464b9c0598207145607f201bc00701324a5406c8029036600cc064854500fa01dc00d804504b605240ea8036808b001c04c9295005200cc038807d01464b9c2a18077253e00e410e942d027100e620380e8806f094409f4033806e006c01480dd0066030c038807d000e028c97380990a6e150406c80390086029c6b380f50211010e02181a9041a47fa021d20703ba485201cc037003600a4043807100fa001c05192e70a6e15040d980bf0dd21bbc6b3813301ea05cc0ab8b38806f006c01480dd0066030c044807100fa001c05192e7013201dc098800d01b2029c0fe8c09008600dc0848090806f028c00d80f5054e190a019c00700e2006c01480dd018e2084043807d01464b9c0d98077006e04c40978893032e041401980450dde2b5c05c8220806f001c2a0807d00ee01c401b810501dd00de038807d000e15040a2801b00520374063882101464b9c0d98037075203fc0a381fc806f01c403e80070a82051400d802901ba031c05192e7006e00e48918c0903f900e632e8643008500de00380a301ea033c03e800704a200a403880a325ce02640d9807700362cf402680370072031409f404d8036000460483652c86010c2e7818e806f1bf401c85b703aa04fa014c01b00fa01c400380a325ce) (ReplayFast.packedGroup 6 0x1180090002002c00180cd0cb9000600680df000e0014001800d0252026494a80110152002c03680d3001e004c20580010891004e0068073000a000c0948123010e004404e800b00da034c0168007002a0384099939900aa1bc401f40118016001c002800d000601b4069800f0036037405d80790252026406c8001252a043c20584488017001c00180cd016203b49c88126800700140818029000e4a5c33e8015001a008c002801b07fa000c0f78055001634ac8c84007801a037c011800d002610fc00580050236111400a8011002e0ff40f7800700961f4200bc00d019a1974058802e8023008c004800d002610fc00580050236111401c8015027207bc036812901a6026437a86ef0dd2038c010841f051a18b42758355041e01f400840138026005c0068073259616f42d980050236012400d803506c1004e00680df0032001400680d30a7e14f401181410196005c0518129082602d40398015003609040f7808507fa0d8432e93c1002627341858237055603741ca80bd0e3a040c53d8763167d0066011800d02820014051812901a6005400d802903de0ff41b09647027e00cc4e64017801a001400d8017028202d4224818d06c1005e00680df004600240068039002a001400d801d002e03342248019017638140b781588033001400d925b06c1005e00b800b0912002c00a800d0046006c0f788110056007a00bc0230012005400d816b02ca405c7028fc0802b00540068005003601cc00b843f220606fa00bc01b0072008c00b8fed003241d400481670dea41b200cc01b002e3fb4838800d00f200e400290730062189c30084491c4a17c408e87f7141a00dc31b87250cee009430e8019004e417a01bc01b0079005e00a802302a60b4c00d9071006e0914006803b20da0bc417a905f002e016c307808103c900ee00d8015004638147c9816d001100de018800d003600dc01d843f007b41e4005801b091241c201dc005003600c40df8037801a4fe406c80f7133900662df80071339005600680050246021c00a843f008500560068015006205044ce93f9000a006c0df4015806200340a08019002a59f200cc00d006200dc0a0899d00e6001432e8079081e052cac880eb0046028c09480b52666081c0438123003609ac02f8351294a249400c843f037d00de00280870062034c49e872500361ba40df40358cae012c32c403380a637f449e4031800a046c006801b20e641dc0189075088a04e4341800120f100c600d9077000a0dda015c00d0046006c0b280fb203d007e83c816b1f91004e002801b22ce001400d80368017002c00f80050036459c0b79072801700140058123003200ac0068005003e004c06f801d030e38140b584f51fc900ae002801b20e5007e01180088027001400d918080171bac01c40078046004c0068057000a007c22483f7000e01ac00d80090056020c06c81bf06c211e406e8065009e05940b5800b1f1900ae00d80b10042047a00fc00d0062001402e8007004600c4002803b002601ac0418123010e02644e086e9026e01cc00480a1015a1d2c00f81531c0a00ac07586ef0dea0b3418080e7074604ec00e80452111007e01180070062001401d806b010602640048033045d004e0518112800f006c003400ba0361a1480f40078016001c006400b801a007c0028003037d001e0118009025e01841fb81410015000e039804d1182107c03083f900ae01ac00380028017039c00e400781461314aa984710031000e460841f00c20fe40118009003e001400381531c0a0ea4001800b03ae0c84178805108ba1a1c0b4400b80c2230420f8023000e054c1d480031c0a018c004812f00ae007c005801302d6005a005c02d01aa4d1a001c0032c5250e4242400780c6008c0028073009a230420f8061001204bc0208057003e055c01680d5000e0324132826701e64d1cb1482850069001e0118009025e018402b806302ae00b406a83f903820fdc00f8245000a203402383a904c6002cb1484850166448c02c86410bfa001c033803d04e6122c3fb8a0d00d1019e0339182800f406401b800680d3202c0f28f6c80cf44dc80b81f9000d011e030805700460014039804d1182107c1fb801f008e09a410384850017002c4e68a030916460c0fb9136808f0014af6826105120c0c091804705d1018e03083f90382008c0028073009a230420f8009003e01ac30c955f00de4b841d48289089a120436380c9016609dc2428dfd08ba120c343813e80c3015c00f80050892003200fc005003e00c6222800c803f007c018806104da0d9430b83a904dd0186064805c803f179c00f4031838200c202fc207253209b41a881ae80bb046c09e405780ae003402e808d0236029202ec00d1ed202cc21c808d01ee05044e087a121b10166035806f0ca6194202bc063009101360c080ad03bd012621c8041004601fa01ec05b00b2403a014c005014d007e08d8138800300a4065801f27fa001401e80870dd21bd4000806d0252034c321802d007f06940b7816509ea40a41b491c08003001404386f50dde00a4065800101be00fc0b280972052111403c80e302d64ccc7e9403f805205bc065403d803e4ff40028049007a01b409480d30c86009401684f9007d00f600f8643003e4ff402480290196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40501 : (runProg 6 (evenMask 217) (s40501,get4 s40501 0) p40501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,Z7309,(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R (R Z4936 u15 15) u79 79),Z7774,(R u29 Z1044 29)⟩,⟨Z1756,Z5467,Z1756,Z1756⟩,⟨(R u49 Z2578 49),Z6371,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,(R (R Z4054 u15 15) u79 79),(R Z7435 u80 80),Z194⟩,⟨(R u29 Z1255 29),(R Z5078 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z5656,Z1974,Z1974⟩,⟨(R u56 Z2841 56),Z6518,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z478,(R (R Z4220 u15 15) u79 79),Z7526,Z478⟩,⟨Z1408,(R (R Z5224 u15 15) u79 79),Z1408,Z1408⟩,⟨(R Z2236 u108 108),Z6036,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6942 u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4519,(R Z7652 u24 24),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5340 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6220,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3454,(R Z7136 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R Z7341 u24 24),(R u65 Z28 65)⟩,⟨(R Z1121 u24 24),(R Z4964 u126 126),(R Z7814 u64 64),(R Z1121 u24 24)⟩,⟨Z1818,Z5502,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6410,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4096,(R Z7455 u80 80),(R u72 Z277 72)⟩,⟨Z1327,Z5132,Z1327,Z1327⟩,⟨(R u39 Z2035 39),(R Z5700 u126 126),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2965,Z6570,Z2965,Z2965⟩⟩,⟨⟨Z503,(R Z4254 u84 84),Z7552,Z503⟩,⟨(R Z1437 u60 60),(R (R Z5246 u15 15) u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6082,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R Z3235 u64 64),(R Z6978 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z793,Z4596,(R Z7676 u24 24),Z793⟩,⟨(R u29 Z1568 29),(R Z5366 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6260,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3506,(R Z7198 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3826,Z7383,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,Z5006,Z1146,Z1146⟩,⟨Z1856,Z5576,Z1856,Z1856⟩,⟨Z2734,(R Z6448 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4152,(R Z7481 u80 80),(R (R Z321 u8 8) u15 15)⟩,⟨Z1351,Z5172,Z1351,Z1351⟩,⟨(R u109 Z2116 109),(R Z5741 u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3020 u60 60),Z6616,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z541,(R Z4292 u84 84),(R Z7575 u24 24),Z541⟩,⟨(R u29 Z1470 29),(R (R Z5268 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6132,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,(R Z7056 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z905,Z4671,Z7700,Z905⟩,⟨Z1639,(R Z5398 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2513 113),(R (R Z6302 u24 24) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3577,(R Z7229 u24 24),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,(R Z7412 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1187,(R Z5049 u126 126),Z1187,Z1187⟩,⟨Z1940,Z5611,Z1940,Z1940⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6480 u24 24),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4195 u15 15) u79 79),(R Z7503 u24 24),(R u1 Z408 1)⟩,⟨Z1380,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1380,Z1380⟩,⟨(R Z2183 u108 108),(R Z5788 u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3051,Z6694,Z3051,Z3051⟩⟩,⟨⟨(R u44 Z569 44),Z4352,(R Z7631 u64 64),(R u44 Z569 44)⟩,⟨(R u93 Z1492 93),(R (R (R Z5301 u15 15) u79 79) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R Z6176 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,Z7087,Z3375,Z3375⟩⟩,⟨⟨Z959,Z4915,Z7735,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5438,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6338 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3632,Z7267,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3725,Z7316,(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),(R Z4943 u84 84),Z7785,(R u93 Z1076 93)⟩,⟨Z1762,Z5474,Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6382,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4062,(R Z7440 u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5091,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1983 39),Z5662,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6532 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z488,(R (R Z4230 u15 15) u79 79),Z7533,Z488⟩,⟨Z1412,(R (R Z5229 u15 15) u79 79),Z1412,Z1412⟩,⟨(R Z2240 u108 108),Z6048,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6950,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z686,(R Z4546 u126 126),(R Z7657 u24 24),Z686⟩,⟨(R u93 Z1528 93),(R Z5345 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),(R Z6234 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3470,(R Z7173 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,Z7348,(R u65 Z32 65)⟩,⟨Z1132,Z4978,(R Z7836 u64 64),Z1132⟩,⟨(R u44 Z1823 44),Z5533,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2647 56),Z6418,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4114 u126 126),(R (R Z7460 u64 64) u80 80),(R u72 Z284 72)⟩,⟨Z1333,Z5141,Z1333,Z1333⟩,⟨(R u56 Z2042 56),Z5712,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2972 u60 60),Z6582,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z507,(R Z4262 u84 84),Z7559,Z507⟩,⟨Z1442,(R (R Z5251 u15 15) u79 79),Z1442,Z1442⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6100 u64 64),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3246,Z6986,Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4614 u126 126),(R Z7680 u24 24),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5372 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6272,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3528,Z7202,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,(R Z7394 u64 64),(R u65 Z69 65)⟩,⟨Z1167,Z5012,Z1167,Z1167⟩,⟨(R Z1865 u108 108),Z5588,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2748 56),(R Z6456 u24 24),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z4163,(R (R Z7485 u64 64) u80 80),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1355,(R Z5181 u126 126),Z1355,Z1355⟩,⟨Z2136,Z5754,Z2136,Z2136⟩,⟨(R u124 Z3026 124),(R Z6628 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z548,(R Z4310 u84 84),Z7580,Z548⟩,⟨(R u29 Z1474 29),(R (R (R Z5275 u15 15) u79 79) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6140,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3323,(R (R Z7070 u24 24) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z926,Z4708,Z7707,Z926⟩,⟨Z1650,(R (R Z5406 u84 84) u126 126),Z1650,Z1650⟩,⟨(R u113 Z2517 113),(R Z6309 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3589,(R Z7234 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R Z7421 u80 80),(R u65 Z127 65)⟩,⟨Z1195,(R (R Z5060 u15 15) u79 79),Z1195,Z1195⟩,⟨Z1947,Z5619,Z1947,Z1947⟩,⟨(R u56 Z2794 56),(R Z6488 u24 24),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4202 u15 15) u79 79),(R Z7508 u24 24),(R u65 Z441 65)⟩,⟨Z1388,(R (R Z5209 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2187,(R Z5805 u126 126),Z2187,Z2187⟩,⟨(R u124 Z3083 124),(R Z6708 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z577,Z4420,(R Z7637 u24 24),Z577⟩,⟨(R u93 Z1496 93),(R (R (R Z5312 u15 15) u79 79) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z6184,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3386,Z7093,Z3386,Z3386⟩⟩,⟨⟨Z980,(R (R (R Z4921 u15 15) u79 79) u84 84),Z7742,Z980⟩,⟨Z1723,Z5445,Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z6350,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3639,Z7284,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3730,Z7321,(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),(R (R Z4950 u84 84) u126 126),(R Z7795 u64 64),(R u93 Z1088 93)⟩,⟨Z1789,Z5480,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6392,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z256,Z4078,(R Z7444 u80 80),Z256⟩,⟨Z1307,Z5110,Z1307,Z1307⟩,⟨(R u39 Z1996 39),Z5667,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6540,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z495,(R (R Z4235 u15 15) u79 79),Z7537,Z495⟩,⟨Z1416,(R (R Z5235 u15 15) u79 79),Z1416,Z1416⟩,⟨(R u44 Z2246 44),(R Z6056 u24 24),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3180 u64 64),(R Z6958 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z696,Z4555,(R Z7662 u24 24),Z696⟩,⟨(R u93 Z1534 93),(R Z5351 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2459 u64 64),Z6242,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3489,(R Z7189 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,Z7354,(R u1 Z41 1)⟩,⟨Z1137,Z4982,(R Z7847 u64 64),Z1137⟩,⟨Z1830,(R Z5540 u126 126),Z1830,Z1830⟩,⟨(R (R Z2677 u84 84) u120 120),Z6430,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4123 u15 15) u79 79),(R Z7466 u80 80),(R u72 Z288 72)⟩,⟨Z1342,Z5150,Z1342,Z1342⟩,⟨(R u72 Z2069 72),Z5720,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2987 124),Z6592,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z511,(R Z4275 u84 84),(R Z7565 u64 64),Z511⟩,⟨(R u124 Z1449 124),(R (R Z5257 u15 15) u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2303 45),Z6114,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3260,Z7011,Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4619,(R (R Z7686 u24 24) u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R Z5377 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6284,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3536,Z7207,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3850,(R Z7402 u80 80),(R u1 Z99 1)⟩,⟨(R Z1173 u24 24),Z5020,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1917 109),Z5598,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2759,(R Z6464 u24 24),Z2759,Z2759⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),(R Z4182 u126 126),(R Z7489 u24 24),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1359,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1359,Z1359⟩,⟨(R u44 Z2151 44),Z5768,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3031 124),Z6660,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4326,(R Z7596 u64 64),(R Z560 u79 79)⟩,⟨(R u93 Z1484 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6152,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,(R Z7076 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4904 u15 15) u79 79),Z7718,(R Z931 u84 84)⟩,⟨(R Z1656 u80 80),Z5421,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2522,(R Z6314 u80 80),Z2522,Z2522⟩,⟨Z3613,Z7242,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3880,(R (R Z7425 u24 24) u80 80),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1199,(R (R Z5064 u15 15) u79 79),Z1199,Z1199⟩,⟨Z1961,Z5633,Z1961,Z1961⟩,⟨(R u39 Z2807 39),Z6496,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z459,(R (R Z4209 u15 15) u79 79),Z7513,Z459⟩,⟨Z1394,(R (R Z5213 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u44 Z2192 44),(R Z5841 u126 126),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3091 124),(R Z6905 u24 24),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z586 u4 4),Z4450,(R Z7641 u24 24),(R Z586 u4 4)⟩,⟨Z1500,(R Z5317 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6194,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3422,(R Z7109 u24 24),Z3422,Z3422⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4925 u15 15) u79 79),Z7754,(R Z986 u84 84)⟩,⟨Z1735,Z5455,Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6358,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3645,(R Z7298 u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R Z7335 u24 24),(R u65 Z24 65)⟩,⟨(R Z1116 u24 24),Z4957,Z7808,(R Z1116 u24 24)⟩,⟨(R Z1813 u103 103),Z5494,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6402 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4086,(R Z7449 u80 80),(R Z269 u8 8)⟩,⟨Z1317,Z5121,Z1317,Z1317⟩,⟨Z2030,Z5687,Z2030,Z2030⟩,⟨(R u113 Z2933 113),Z6556,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,(R (R (R Z4248 u15 15) u79 79) u126 126),Z7542,Z499⟩,⟨Z1424,(R (R Z5240 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u44 Z2253 44),Z6068,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3211,(R Z6972 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R Z721 u80 80),(R Z4584 u126 126),(R (R Z7666 u24 24) u64 64),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5357 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6252,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3498,(R Z7193 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,Z7364,(R u1 Z45 1)⟩,⟨Z1142,Z4996,Z1142,Z1142⟩,⟨(R u68 Z1848 68),Z5554,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2713 113),Z6438,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z293,Z4132,(R Z7477 u80 80),Z293⟩,⟨Z1347,Z5156,Z1347,Z1347⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨Z2999,Z6606,Z2999,Z2999⟩⟩,⟨⟨(R Z535 u15 15),(R Z4285 u84 84),(R Z7570 u24 24),(R Z535 u15 15)⟩,⟨(R u124 Z1458 124),(R (R Z5262 u15 15) u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2314 109),(R Z6122 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3297 124),Z7029,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z883,Z4656,Z7692,Z883⟩,⟨(R Z1629 u64 64),(R Z5385 u84 84),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2509 113),(R Z6294 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3568,(R Z7215 u24 24),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3856,(R Z7407 u80 80),(R u1 Z103 1)⟩,⟨Z1180,Z5028,Z1180,Z1180⟩,⟨Z1931,(R Z5606 u126 126),Z1931,Z1931⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6474 u24 24),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z395 72),Z4188,Z7497,(R u72 Z395 72)⟩,⟨Z1369,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1369,Z1369⟩,⟨Z2171,Z5774,Z2171,Z2171⟩,⟨(R u124 Z3035 124),Z6674,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4336,Z7607,(R Z564 u79 79)⟩,⟨(R u93 Z1488 93),(R (R Z5293 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R Z6168 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R Z7083 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z941,Z4910,(R Z7726 u64 64),Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5433,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6328 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3617,Z7253,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z3884,(R (R Z7430 u24 24) u80 80),(R u72 (R u68 Z180 68) 72)⟩,⟨(R u72 Z1235 72),(R (R (R Z5071 u15 15) u79 79) u126 126),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1969,(R Z5645 u126 126),Z1969,Z1969⟩,⟨(R Z2835 u120 120),Z6504,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z471,(R (R Z4214 u15 15) u79 79),(R Z7521 u64 64),Z471⟩,⟨Z1401,(R (R (R Z5220 u15 15) u79 79) u126 126),Z1401,Z1401⟩,⟨(R u44 Z2199 44),Z5856,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3100 124),(R Z6936 u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z605 68),Z4470,(R Z7646 u24 24),(R u68 Z605 68)⟩,⟨(R u29 Z1504 29),(R Z5322 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z6204,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3433,Z7118,Z3433,Z3433⟩⟩,⟨⟨Z998,(R (R Z4930 u15 15) u79 79),(R Z7765 u64 64),Z998⟩,⟨Z1750,(R Z5462 u126 126),Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z6366,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3671,(R Z7303 u80 80),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,Z7311,(R u1 Z5 1)⟩,⟨(R u29 Z1056 29),(R Z4939 u84 84),(R Z7775 u64 64),(R u29 Z1056 29)⟩,⟨Z1759,Z5468,Z1759,Z1759⟩,⟨(R u49 Z2579 49),Z6372,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4055 u15 15) u79 79),(R Z7436 u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R Z5079 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z5657,Z1975,Z1975⟩,⟨(R u56 Z2843 56),Z6520,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z481,(R (R Z4226 u15 15) u79 79),Z7527,Z481⟩,⟨Z1409,(R (R Z5225 u15 15) u79 79),Z1409,Z1409⟩,⟨(R Z2237 u108 108),Z6040,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3105,(R Z6944 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4520,(R Z7654 u24 24),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5341 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6224,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3455,Z7163,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R (R Z7342 u24 24) u64 64),(R u65 Z29 65)⟩,⟨Z1122,Z4969,(R Z7816 u64 64),Z1122⟩,⟨Z1819,Z5514,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6412,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z281,Z4098,(R Z7456 u80 80),Z281⟩,⟨Z1328,Z5133,Z1328,Z1328⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5708,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z2967 u60 60),Z6572,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z504,(R Z4256 u84 84),Z7553,Z504⟩,⟨(R Z1438 u60 60),(R (R Z5247 u15 15) u79 79),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6084,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3237,(R Z6979 u24 24),Z3237,Z3237⟩⟩,⟨⟨Z796,Z4600,(R (R Z7677 u24 24) u64 64),Z796⟩,⟨(R u93 Z1580 93),(R Z5367 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6262,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3512,(R Z7199 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,Z7386,(R u65 Z66 65)⟩,⟨Z1147,Z5007,Z1147,Z1147⟩,⟨(R u68 Z1857 68),(R Z5579 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 Z2736 56),(R Z6450 u24 24),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4155,(R (R Z7482 u64 64) u80 80),(R u72 Z329 72)⟩,⟨Z1352,Z5173,Z1352,Z1352⟩,⟨(R u109 Z2121 109),Z5742,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3022 u60 60),Z6620,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z542,(R Z4294 u84 84),(R Z7576 u24 24),Z542⟩,⟨(R u29 Z1471 29),(R (R Z5270 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),Z6134,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z7057,Z3318,Z3318⟩⟩,⟨⟨Z906,Z4676,Z7703,Z906⟩,⟨Z1641,(R (R Z5401 u84 84) u126 126),Z1641,Z1641⟩,⟨(R u113 Z2514 113),(R (R Z6304 u24 24) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3581,(R Z7230 u24 24),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,(R Z7415 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1192,(R (R (R Z5057 u15 15) u79 79) u84 84),Z1192,Z1192⟩,⟨Z1943,(R Z5615 u126 126),Z1943,Z1943⟩,⟨Z2787,(R Z6482 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4197 u15 15) u79 79),(R Z7504 u24 24),(R u1 Z421 1)⟩,⟨Z1381,(R (R (R (R Z5206 u15 15) u79 79) u84 84) u126 126),Z1381,Z1381⟩,⟨(R Z2184 u108 108),Z5796,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3079 124),Z6696,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z571,(R Z4362 u126 126),(R Z7633 u24 24),Z571⟩,⟨(R u93 Z1493 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6178,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3376,Z7089,Z3376,Z3376⟩⟩,⟨⟨Z960,Z4916,Z7736,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5441 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6340 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3633,Z7268,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,Z7318,(R u1 Z12 1)⟩,⟨(R u93 Z1077 93),(R Z4945 u84 84),Z7787,(R u93 Z1077 93)⟩,⟨Z1763,Z5475,Z1763,Z1763⟩,⟨(R u49 Z2589 49),Z6384,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4064,(R Z7441 u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z5092,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1984 39),Z5663,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6534,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4231 u15 15) u79 79),Z7534,Z489⟩,⟨Z1413,(R (R Z5230 u15 15) u79 79),Z1413,Z1413⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6951,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z692,(R Z4547 u126 126),(R Z7658 u24 24),Z692⟩,⟨(R u93 Z1529 93),(R Z5346 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R Z6236 u80 80),Z2435,Z2435⟩,⟨Z3471,(R Z7176 u24 24),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,Z7349,(R u65 Z34 65)⟩,⟨Z1133,Z4979,(R Z7839 u64 64),Z1133⟩,⟨Z1824,Z5535,Z1824,Z1824⟩,⟨(R Z2652 u60 60),Z6420,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z285 72),Z4118,(R Z7462 u80 80),(R u72 Z285 72)⟩,⟨Z1335,Z5142,Z1335,Z1335⟩,⟨(R u56 Z2044 56),(R Z5715 u126 126),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2975 124),Z6584,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z508,(R Z4266 u84 84),(R Z7560 u64 64),Z508⟩,⟨(R u124 Z1443 124),(R (R Z5252 u15 15) u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2297 45),Z6106,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3255,Z6987,Z3255,Z3255⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4615 u126 126),(R (R Z7681 u24 24) u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R Z5373 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2497 49),Z6276,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3530,(R Z7203 u24 24),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,(R Z7398 u80 80),(R u65 Z70 65)⟩,⟨(R Z1170 u24 24),Z5014,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5591,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2749 56),(R Z6458 u24 24),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z382 72),Z4164,(R Z7486 u80 80),(R u72 Z382 72)⟩,⟨Z1356,(R Z5185 u126 126),Z1356,Z1356⟩,⟨(R u44 Z2138 44),Z5755,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3028 124),Z6654,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z554,(R Z4312 u84 84),Z7583,Z554⟩,⟨(R u29 Z1475 29),(R (R Z5276 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),Z6146,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3324,(R Z7071 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z927,(R Z4730 u126 126),Z7708,Z927⟩,⟨(R Z1653 u80 80),(R Z5407 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2518 113),(R Z6310 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3591,(R Z7236 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R (R Z7422 u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z1196,(R (R Z5061 u15 15) u79 79),Z1196,Z1196⟩,⟨Z1948,Z5620,Z1948,Z1948⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z6490 u24 24) u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4203 u15 15) u79 79),(R Z7509 u24 24),(R u65 Z446 65)⟩,⟨Z1389,(R (R Z5210 u15 15) u79 79),Z1389,Z1389⟩,⟨(R Z2188 u108 108),(R Z5809 u126 126),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3085 124),(R Z6710 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u44 Z578 44),Z4422,(R Z7638 u24 24),(R u44 Z578 44)⟩,⟨(R u93 Z1497 93),(R Z5313 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z6186 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3413,(R Z7094 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4922 u15 15) u79 79),Z7743,(R Z983 u84 84)⟩,⟨Z1729,Z5449,Z1729,Z1729⟩,⟨(R u113 Z2551 113),Z6352,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3641,Z7285,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,Z7323,(R u65 Z21 65)⟩,⟨Z1095,Z4953,Z7803,Z1095⟩,⟨Z1799,Z5488,Z1799,Z1799⟩,⟨(R u113 Z2603 113),Z6394,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z265,Z4082,(R Z7445 u80 80),Z265⟩,⟨Z1309,Z5116,Z1309,Z1309⟩,⟨(R u39 Z1998 39),(R Z5670 u126 126),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u49 Z2895 49),Z6546,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z496,(R (R Z4236 u15 15) u79 79),(R Z7538 u64 64),Z496⟩,⟨Z1418,(R (R Z5236 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u44 Z2247 44),Z6060,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3181 u64 64),Z6963,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4564,(R Z7663 u24 24),(R Z718 u80 80)⟩,⟨(R Z1552 u126 126),(R Z5352 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2469,Z6244,Z2469,Z2469⟩,⟨Z3493,(R (R Z7190 u24 24) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,Z7356,(R u1 Z42 1)⟩,⟨Z1138,Z4986,(R Z7850 u64 64),Z1138⟩,⟨(R u44 Z1832 44),Z5541,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2681,Z6432,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4124 u15 15) u79 79),(R (R Z7467 u64 64) u80 80),(R u72 Z289 72)⟩,⟨Z1344,Z5151,Z1344,Z1344⟩,⟨(R u72 Z2071 72),(R Z5723 u126 126),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2988 124),Z6594,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z512,(R Z4277 u84 84),(R Z7567 u24 24),Z512⟩,⟨Z1451,(R (R Z5258 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u45 Z2305 45),Z6116,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3261,Z7012,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4620,(R (R Z7687 u24 24) u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1612,(R (R Z5380 u84 84) u126 126),Z1612,Z1612⟩,⟨(R u113 Z2506 113),Z6288,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3540,Z7209,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3852,(R Z7403 u80 80),(R u1 Z100 1)⟩,⟨Z1175,Z5022,Z1175,Z1175⟩,⟨(R Z1920 u103 103),Z5601,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R Z6470 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z389 72),(R Z4183 u126 126),Z7492,(R u72 Z389 72)⟩,⟨Z1360,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1360,Z1360⟩,⟨(R u44 Z2152 44),Z5769,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3032 124),Z6664,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4327,Z7603,(R Z561 u79 79)⟩,⟨(R u93 Z1485 93),(R (R (R Z5283 u15 15) u79 79) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6154,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,(R Z7078 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z932 u84 84),(R Z4905 u84 84),Z7719,(R Z932 u84 84)⟩,⟨(R Z1657 u80 80),Z5422,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2523 49),(R Z6316 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3614,Z7243,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3881,(R (R Z7426 u24 24) u80 80),(R u72 (R u68 Z174 68) 72)⟩,⟨Z1200,(R (R Z5066 u15 15) u79 79),Z1200,Z1200⟩,⟨Z1962,(R Z5636 u126 126),Z1962,Z1962⟩,⟨Z2828,Z6498,Z2828,Z2828⟩⟩,⟨⟨Z460,(R (R Z4210 u15 15) u79 79),Z7514,Z460⟩,⟨Z1395,(R (R Z5215 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u44 Z2194 44),Z5842,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 Z3093 124),Z6912,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z593 68),Z4452,(R (R Z7642 u24 24) u64 64),(R u68 Z593 68)⟩,⟨(R u29 Z1501 29),(R Z5318 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6196,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3427,(R Z7112 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z988,(R (R Z4926 u15 15) u79 79),Z7757,Z988⟩,⟨Z1736,Z5457,Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6360,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3647,(R Z7299 u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7337 u24 24),(R u65 Z25 65)⟩,⟨(R Z1117 u24 24),Z4959,Z7809,(R Z1117 u24 24)⟩,⟨(R Z1814 u103 103),(R Z5497 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6404 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4087,(R Z7451 u80 80),(R Z270 u8 8)⟩,⟨Z1321,Z5122,Z1321,Z1321⟩,⟨(R u39 Z2031 39),Z5688,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2942,Z6560,Z2942,Z2942⟩⟩,⟨⟨Z500,(R (R Z4250 u15 15) u79 79),Z7543,Z500⟩,⟨Z1425,(R (R Z5241 u15 15) u79 79),Z1425,Z1425⟩,⟨(R u44 Z2255 44),Z6072,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3232 u64 64),(R Z6973 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z722,Z4587,(R Z7673 u24 24),Z722⟩,⟨(R u29 Z1557 29),(R Z5358 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6254,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3500,(R Z7194 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3800,Z7372,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1143,Z4997,Z1143,Z1143⟩,⟨Z1850,Z5558,Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z6440,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z298,Z4138,(R (R Z7478 u64 64) u80 80),Z298⟩,⟨Z1348,Z5159,Z1348,Z1348⟩,⟨(R u45 Z2084 45),(R Z5736 u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3012,Z6608,Z3012,Z3012⟩⟩,⟨⟨Z536,(R Z4286 u84 84),(R Z7572 u24 24),Z536⟩,⟨(R Z1460 u84 84),(R (R Z5263 u15 15) u79 79),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2315 109),(R Z6124 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3300,(R Z7030 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z894,(R Z4666 u126 126),Z7693,Z894⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z5388 u84 84) u126 126),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6296 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3569,Z7216,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3857,(R Z7409 u80 80),(R u1 Z104 1)⟩,⟨Z1181,Z5036,Z1181,Z1181⟩,⟨Z1934,Z5607,Z1934,Z1934⟩,⟨(R Z2783 u120 120),(R Z6476 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),(R (R (R Z4190 u15 15) u79 79) u84 84),(R Z7500 u64 64),(R u72 (R u68 Z398 68) 72)⟩,⟨Z1370,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1370,Z1370⟩,⟨Z2179,(R Z5777 u126 126),Z2179,Z2179⟩,⟨Z3041,Z6676,Z3041,Z3041⟩⟩,⟨⟨Z565,Z4342,Z7618,Z565⟩,⟨(R u93 Z1489 93),(R (R (R Z5296 u15 15) u79 79) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6170,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3341,Z7084,Z3341,Z3341⟩⟩,⟨⟨Z945,Z4911,(R Z7729 u64 64),Z945⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5434,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6332 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3618,Z7257,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3885,(R (R Z7432 u24 24) u80 80),(R u68 Z182 68)⟩,⟨(R u72 Z1241 72),(R (R Z5072 u15 15) u79 79),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1971,Z5646,Z1971,Z1971⟩,⟨(R (R Z2836 u103 103) u120 120),Z6510,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z472,(R (R Z4215 u15 15) u79 79),Z7522,Z472⟩,⟨Z1403,(R (R Z5221 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2209,(R Z5868 u126 126),Z2209,Z2209⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6937 u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4510,(R Z7647 u24 24),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R (R Z5325 u84 84) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6210,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3434,Z7126,Z3434,Z3434⟩⟩,⟨⟨Z1004,(R (R Z4931 u15 15) u79 79),Z7770,Z1004⟩,⟨Z1752,Z5463,Z1752,Z1752⟩,⟨Z2574,Z6368,Z2574,Z2574⟩,⟨Z3672,(R Z7305 u80 80),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,Z7312,(R u1 Z8 1)⟩,⟨Z1065,(R Z4941 u84 84),Z7782,Z1065⟩,⟨Z1760,(R Z5471 u126 126),Z1760,Z1760⟩,⟨(R u49 Z2586 49),Z6378,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4056 u15 15) u79 79),(R Z7438 u80 80),(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),(R Z5081 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z5658,Z1976,Z1976⟩,⟨(R u56 Z2846 56),Z6524,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z483,(R (R Z4227 u15 15) u79 79),(R Z7530 u64 64),Z483⟩,⟨Z1410,(R (R Z5226 u15 15) u79 79),Z1410,Z1410⟩,⟨(R Z2238 u108 108),(R Z6042 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6946,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z671,Z4526,(R Z7655 u24 24),Z671⟩,⟨(R u29 Z1510 29),(R Z5342 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),Z6228,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,Z7165,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7344,(R u65 Z30 65)⟩,⟨Z1125,Z4973,Z7833,Z1125⟩,⟨(R u44 Z1820 44),Z5516,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2626,Z6414,Z2626,Z2626⟩⟩,⟨⟨Z282,Z4102,(R Z7457 u80 80),Z282⟩,⟨Z1329,Z5138,Z1329,Z1329⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5710,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z2969 u60 60),Z6578,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z505,(R Z4258 u84 84),Z7557,Z505⟩,⟨(R Z1439 u60 60),(R (R Z5248 u15 15) u79 79),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6088,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3242,Z6982,Z3242,Z3242⟩⟩,⟨⟨(R (R Z799 u8 8) u15 15),Z4602,(R Z7678 u24 24),(R (R Z799 u8 8) u15 15)⟩,⟨(R u93 Z1581 93),(R Z5368 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6264,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3517,(R Z7200 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,Z7390,(R u65 Z67 65)⟩,⟨Z1148,(R Z5010 u126 126),Z1148,Z1148⟩,⟨(R u68 Z1860 68),Z5580,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2742,(R Z6452 u24 24),Z2742,Z2742⟩⟩,⟨⟨(R u72 Z332 72),Z4156,(R Z7483 u80 80),(R u72 Z332 72)⟩,⟨Z1353,(R Z5176 u126 126),Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R Z5745 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u60 60),Z6624,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z546,(R (R Z4306 u84 84) u126 126),(R (R Z7577 u24 24) u64 64),Z546⟩,⟨(R u29 Z1472 29),(R (R Z5271 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),Z6136,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,(R Z7068 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z907,Z4692,(R Z7704 u64 64),Z907⟩,⟨Z1645,(R Z5402 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2515 113),(R Z6306 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3582,(R Z7232 u24 24),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R Z7417 u80 80),(R u65 Z125 65)⟩,⟨Z1193,(R (R Z5058 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1945,Z5616,Z1945,Z1945⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6484 u24 24),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4198 u15 15) u79 79),(R Z7506 u24 24),(R u65 Z434 65)⟩,⟨Z1382,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1382,Z1382⟩,⟨(R Z2185 u108 108),Z5797,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3080 124),(R Z6700 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u44 Z572 44),(R Z4364 u126 126),(R Z7634 u24 24),(R u44 Z572 44)⟩,⟨(R u93 Z1494 93),(R (R (R Z5305 u15 15) u79 79) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z6180,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3382,Z7091,Z3382,Z3382⟩⟩,⟨⟨Z962,(R Z4919 u126 126),Z7737,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5443,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6342 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3635,Z7270,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R Z7319 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R Z4946 u84 84),Z7789,(R u93 Z1082 93)⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6386,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z4070,(R Z7442 u80 80),Z244⟩,⟨(R u93 Z1299 93),Z5095,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1987 39),Z5665,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6536,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z491,(R (R Z4232 u15 15) u79 79),Z7535,Z491⟩,⟨Z1414,(R (R (R Z5233 u15 15) u79 79) u126 126),Z1414,Z1414⟩,⟨(R u44 Z2243 44),Z6052,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6953,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z694,Z4550,(R (R Z7659 u24 24) u64 64),Z694⟩,⟨(R u93 Z1531 93),(R Z5347 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u44 Z2442 44),Z6238,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3472,Z7180,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3771,(R Z7352 u64 64),Z35⟩,⟨Z1134,Z4980,Z7844,Z1134⟩,⟨(R u44 Z1826 44),Z5536,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 Z2662 124),Z6426,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4119,(R Z7463 u80 80),(R u72 Z286 72)⟩,⟨Z1336,Z5143,Z1336,Z1336⟩,⟨(R u56 Z2047 56),Z5718,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2976 124),Z6586,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z509,(R Z4270 u84 84),Z7562,Z509⟩,⟨Z1445,(R (R Z5253 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u45 Z2299 45),Z6108,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3258,(R Z6991 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4616 u126 126),(R Z7682 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5375 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2499 49),Z6278,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3531,Z7204,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3848,(R (R Z7399 u24 24) u80 80),(R u65 Z71 65)⟩,⟨(R Z1171 u24 24),Z5015,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1905 109),Z5592,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2750 56),(R Z6460 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z383 72),Z4168,(R (R Z7487 u64 64) u80 80),(R u72 Z383 72)⟩,⟨Z1357,Z5186,Z1357,Z1357⟩,⟨Z2144,Z5756,Z2144,Z2144⟩,⟨(R u124 Z3029 124),Z6656,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z558,Z4318,(R Z7587 u64 64),Z558⟩,⟨(R u29 Z1477 29),(R (R Z5278 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6148,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,(R Z7073 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z929,(R Z4731 u126 126),Z7710,Z929⟩,⟨Z1654,(R (R Z5410 u84 84) u126 126),Z1654,Z1654⟩,⟨(R u113 Z2519 113),(R Z6312 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3594,(R (R Z7237 u24 24) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R (R Z7423 u24 24) u80 80),(R u65 Z129 65)⟩,⟨Z1197,(R (R Z5062 u15 15) u79 79),Z1197,Z1197⟩,⟨Z1949,(R Z5623 u126 126),Z1949,Z1949⟩,⟨(R u56 Z2796 56),(R (R Z6492 u24 24) u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4204 u15 15) u79 79),(R Z7510 u24 24),(R u65 Z447 65)⟩,⟨Z1391,(R (R Z5211 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2189,Z5810,Z2189,Z2189⟩,⟨(R u124 Z3087 124),(R Z6712 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u44 Z581 44),Z4426,(R Z7639 u24 24),(R u44 Z581 44)⟩,⟨(R u93 Z1498 93),(R Z5314 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R Z6188 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3417,(R Z7095 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4923 u15 15) u79 79),Z7744,(R Z984 u84 84)⟩,⟨Z1733,(R Z5452 u126 126),Z1733,Z1733⟩,⟨(R u113 Z2552 113),(R Z6354 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3642,(R (R Z7295 u24 24) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7332 u24 24),(R u65 Z22 65)⟩,⟨Z1101,Z4955,Z7804,Z1101⟩,⟨Z1811,Z5489,Z1811,Z1811⟩,⟨(R u113 Z2604 113),Z6396,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z266,Z4083,(R Z7447 u80 80),Z266⟩,⟨Z1311,Z5117,Z1311,Z1311⟩,⟨(R u39 Z1999 39),Z5671,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2921 113),Z6548,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z497,(R (R (R Z4246 u15 15) u79 79) u126 126),Z7540,Z497⟩,⟨Z1419,(R (R Z5237 u15 15) u79 79),Z1419,Z1419⟩,⟨(R u44 Z2249 44),Z6062,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3182 u64 64),Z6965,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4568,(R Z7664 u24 24),(R Z719 u80 80)⟩,⟨Z1553,(R Z5353 u84 84),Z1553,Z1553⟩,⟨Z2475,(R Z6246 u24 24),Z2475,Z2475⟩,⟨Z3495,(R Z7191 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,Z7358,(R u1 Z43 1)⟩,⟨Z1139,(R Z4989 u126 126),Z1139,Z1139⟩,⟨(R u44 Z1835 44),Z5545,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),Z6434,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,(R Z4126 u84 84),(R Z7474 u80 80),Z290⟩,⟨Z1345,Z5152,Z1345,Z1345⟩,⟨(R u72 Z2074 72),Z5724,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2992,Z6596,Z2992,Z2992⟩⟩,⟨⟨Z522,(R Z4278 u84 84),(R Z7568 u24 24),Z522⟩,⟨(R u124 Z1452 124),(R (R Z5259 u15 15) u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2312 45),Z6118,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3263,(R Z7015 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4651,Z7689,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1627 u24 24),(R Z5381 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2507 113),(R Z6290 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,Z7210,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R Z7405 u80 80),(R u1 Z101 1)⟩,⟨Z1178,Z5023,Z1178,Z1178⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨Z2779,(R Z6472 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),(R Z4184 u126 126),Z7493,(R u72 (R u68 Z391 68) 72)⟩,⟨Z1362,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1362,Z1362⟩,⟨Z2156,(R Z5772 u126 126),Z2156,Z2156⟩,⟨(R u124 Z3033 124),Z6668,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z562,Z4332,(R Z7604 u64 64),Z562⟩,⟨(R u93 Z1486 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6156,Z2329,Z2329⟩,⟨Z3335,(R Z7080 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z933 u84 84),Z4906,Z7721,(R Z933 u84 84)⟩,⟨(R Z1658 u80 80),Z5426,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2524 49),(R Z6318 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,Z7249,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3882,(R (R Z7428 u24 24) u80 80),(R u68 Z176 68)⟩,⟨Z1229,(R (R Z5067 u15 15) u79 79),Z1229,Z1229⟩,⟨Z1963,Z5637,Z1963,Z1963⟩,⟨Z2831,Z6500,Z2831,Z2831⟩⟩,⟨⟨Z465,(R (R Z4211 u15 15) u79 79),Z7517,Z465⟩,⟨Z1396,(R (R Z5216 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u44 Z2197 44),(R Z5845 u126 126),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3096 124),Z6927,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z594,(R Z4462 u126 126),(R Z7643 u24 24),Z594⟩,⟨(R u29 Z1502 29),(R Z5320 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6198,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3430,(R Z7114 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z991,(R (R Z4927 u15 15) u79 79),Z7761,Z991⟩,⟨Z1737,Z5458,Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z6362,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,(R Z7301 u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R Z7338 u24 24),(R u65 Z26 65)⟩,⟨(R Z1118 u24 24),Z4960,Z7810,(R Z1118 u24 24)⟩,⟨Z1815,Z5498,Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6406,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4088,(R (R Z7452 u64 64) u80 80),(R u72 Z275 72)⟩,⟨Z1322,(R Z5125 u126 126),Z1322,Z1322⟩,⟨(R u39 Z2032 39),Z5693,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2946,Z6564,Z2946,Z2946⟩⟩,⟨⟨Z501,(R (R Z4251 u15 15) u79 79),Z7544,Z501⟩,⟨Z1427,(R (R Z5242 u15 15) u79 79),Z1427,Z1427⟩,⟨(R u44 Z2257 44),Z6078,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3233 u64 64),(R Z6974 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z789,Z4588,(R Z7674 u24 24),Z789⟩,⟨(R u29 Z1564 29),(R Z5363 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2485 u80 80),Z6256,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3503,(R Z7196 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3813,Z7373,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1144,Z5002,Z1144,Z1144⟩,⟨(R u68 Z1851 68),Z5567,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2719 113),Z6442,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4146,(R Z7479 u80 80),Z300⟩,⟨Z1349,Z5160,Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z5737,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3015,Z6610,Z3015,Z3015⟩⟩,⟨⟨(R Z537 u15 15),(R Z4288 u84 84),(R Z7573 u24 24),(R Z537 u15 15)⟩,⟨(R u29 Z1468 29),(R (R (R Z5266 u15 15) u79 79) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z6126,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3309 124),Z7039,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z895,(R Z4667 u126 126),(R Z7696 u64 64),Z895⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5389 u84 84),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6298 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,Z7221,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,(R (R Z7410 u64 64) u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1183,Z5037,Z1183,Z1183⟩,⟨Z1936,Z5608,Z1936,Z1936⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6477 u24 24),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R (R Z4192 u15 15) u79 79) u84 84),(R Z7501 u24 24),(R (R u72 Z403 72) u80 80)⟩,⟨Z1374,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1374,Z1374⟩,⟨Z2180,Z5778,Z2180,Z2180⟩,⟨Z3042,Z6680,Z3042,Z3042⟩⟩,⟨⟨Z566,Z4344,Z7625,Z566⟩,⟨(R u93 Z1490 93),(R (R Z5297 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6172,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3372,Z7085,Z3372,Z3372⟩⟩,⟨⟨Z955,Z4912,(R Z7731 u64 64),Z955⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6334 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3619,Z7260,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3886,(R (R (R Z7433 u24 24) u64 64) u80 80),(R u72 (R u68 Z185 68) 72)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5075 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1972,Z5653,Z1972,Z1972⟩,⟨(R (R Z2837 u103 103) u120 120),Z6512,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z475,(R (R Z4216 u15 15) u79 79),Z7523,Z475⟩,⟨Z1406,(R (R Z5222 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2233,Z5890,Z2233,Z2233⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6938 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4514,(R Z7648 u24 24),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R Z5329 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z6212,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3451,(R Z7127 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1010 u4 4) u24 24),(R (R Z4932 u15 15) u79 79),Z7771,(R (R Z1010 u4 4) u24 24)⟩,⟨Z1753,Z5464,Z1753,Z1753⟩,⟨Z2575,Z6369,Z2575,Z2575⟩,⟨Z3675,(R (R Z7306 u64 64) u80 80),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,Z7315,(R u1 Z9 1)⟩,⟨(R u93 Z1070 93),(R Z4942 u84 84),Z7783,(R u93 Z1070 93)⟩,⟨Z1761,Z5472,Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z6380,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4058 u84 84),(R Z7439 u80 80),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R Z5083 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1978 39),(R Z5661 u126 126),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2852 56),Z6528,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z486,(R (R Z4228 u15 15) u79 79),Z7531,Z486⟩,⟨Z1411,(R (R Z5228 u15 15) u79 79),Z1411,Z1411⟩,⟨(R Z2239 u108 108),Z6046,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6947 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z682,Z4527,(R Z7656 u24 24),Z682⟩,⟨(R u93 Z1527 93),(R Z5343 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),(R Z6232 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,(R Z7166 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7347,(R u65 Z31 65)⟩,⟨Z1128,(R Z4977 u126 126),Z7835,Z1128⟩,⟨Z1821,Z5526,Z1821,Z1821⟩,⟨Z2628,Z6416,Z2628,Z2628⟩⟩,⟨⟨Z283,Z4104,(R Z7459 u80 80),Z283⟩,⟨Z1330,Z5139,Z1330,Z1330⟩,⟨Z2041,Z5711,Z2041,Z2041⟩,⟨(R Z2970 u60 60),Z6580,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z506,(R Z4260 u84 84),Z7558,Z506⟩,⟨Z1440,(R (R Z5249 u15 15) u79 79),Z1440,Z1440⟩,⟨(R (R u44 Z2267 44) u60 60),Z6092,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3244,Z6984,Z3244,Z3244⟩⟩,⟨⟨(R (R Z802 u8 8) u15 15),Z4604,(R Z7679 u24 24),(R (R Z802 u8 8) u15 15)⟩,⟨(R u93 Z1583 93),(R (R Z5371 u84 84) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2494 49),Z6270,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3527,(R (R Z7201 u64 64) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R Z7391 u64 64),(R u65 Z68 65)⟩,⟨Z1160,Z5011,Z1160,Z1160⟩,⟨(R u68 Z1863 68),Z5587,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 Z2745 56),(R Z6454 u24 24),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4162,(R Z7484 u80 80),(R (R Z352 u79 79) u103 103)⟩,⟨Z1354,Z5177,Z1354,Z1354⟩,⟨(R u109 Z2128 109),Z5746,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3024 u60 60),(R Z6626 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z547,(R (R Z4308 u84 84) u126 126),Z7579,Z547⟩,⟨(R u29 Z1473 29),(R (R Z5272 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6138,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,(R Z7069 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z908,(R Z4702 u126 126),Z7706,Z908⟩,⟨Z1647,(R Z5403 u84 84),Z1647,Z1647⟩,⟨(R u113 Z2516 113),(R Z6308 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3585,(R Z7233 u24 24),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R Z7419 u80 80),(R u65 Z126 65)⟩,⟨Z1194,(R (R Z5059 u15 15) u79 79),Z1194,Z1194⟩,⟨Z1946,Z5618,Z1946,Z1946⟩,⟨(R u56 Z2792 56),(R Z6486 u24 24),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4199 u15 15) u79 79),(R Z7507 u24 24),(R u65 Z440 65)⟩,⟨Z1383,(R (R Z5208 u15 15) u79 79),Z1383,Z1383⟩,⟨(R Z2186 u108 108),(R Z5800 u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3082 124),Z6704,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u44 Z575 44),Z4366,(R Z7635 u24 24),(R u44 Z575 44)⟩,⟨(R u93 Z1495 93),(R (R Z5306 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z6182,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3385,Z7092,Z3385,Z3385⟩⟩,⟨⟨Z979,Z4920,(R Z7740 u64 64),Z979⟩,⟨Z1712,Z5444,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3637,Z7278,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R Z7320 u24 24),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R Z4947 u84 84),(R Z7790 u64 64),(R u93 Z1083 93)⟩,⟨(R u39 Z1770 39),(R Z5479 u126 126),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2591 49),Z6388,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z4074,(R (R Z7443 u64 64) u80 80),Z247⟩,⟨Z1304,(R Z5100 u126 126),Z1304,Z1304⟩,⟨(R u39 Z1990 39),Z5666,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6538,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z492,(R (R Z4234 u15 15) u79 79),Z7536,Z492⟩,⟨Z1415,(R (R Z5234 u15 15) u79 79),Z1415,Z1415⟩,⟨(R u44 Z2244 44),(R Z6054 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3179 u64 64),Z6955,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z695,Z4551,(R Z7661 u24 24),Z695⟩,⟨(R u93 Z1532 93),(R (R Z5350 u84 84) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u44 Z2453 44),Z6240,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3488,(R Z7188 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,Z7353,(R u1 Z40 1)⟩,⟨Z1136,Z4981,(R Z7845 u64 64),Z1136⟩,⟨(R u44 Z1829 44),Z5537,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u124 Z2668 124),Z6428,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4122 u15 15) u79 79),(R Z7464 u80 80),(R u72 Z287 72)⟩,⟨Z1341,(R Z5146 u126 126),Z1341,Z1341⟩,⟨Z2067,Z5719,Z2067,Z2067⟩,⟨(R u124 Z2986 124),Z6588,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z510,(R Z4274 u84 84),(R Z7563 u64 64),Z510⟩,⟨(R u124 Z1446 124),(R (R (R Z5256 u15 15) u79 79) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2301 45),(R Z6112 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3259,Z7010,Z3259,Z3259⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4618,(R (R Z7684 u24 24) u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1604 u79 79),(R Z5376 u84 84),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2502 49),Z6280,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3534,Z7206,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3849,(R Z7400 u80 80),Z88⟩,⟨(R Z1172 u24 24),(R Z5019 u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),Z5593,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R Z6462 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z4170,(R (R Z7488 u64 64) u80 80),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1358,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1358,Z1358⟩,⟨(R u44 Z2150 44),(R Z5759 u126 126),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3030 124),Z6658,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4322,Z7589,(R Z559 u79 79)⟩,⟨(R u29 Z1483 29),(R (R Z5279 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6150,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3326,(R Z7074 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z930 u84 84),(R Z4732 u126 126),(R Z7711 u64 64),(R Z930 u84 84)⟩,⟨(R Z1655 u80 80),(R Z5411 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),(R Z6313 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,Z7238,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R (R Z7424 u24 24) u80 80),(R u65 Z130 65)⟩,⟨Z1198,(R (R Z5063 u15 15) u79 79),Z1198,Z1198⟩,⟨Z1950,Z5632,Z1950,Z1950⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6494,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z455,(R (R Z4206 u15 15) u79 79),(R (R Z7511 u24 24) u64 64),Z455⟩,⟨Z1392,(R (R Z5212 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u44 Z2191 44),(R Z5816 u126 126),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3089 124),Z6887,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u44 Z584 44),Z4442,(R Z7640 u24 24),(R u44 Z584 44)⟩,⟨(R u93 Z1499 93),(R Z5316 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z6192,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3420,(R Z7108 u24 24),Z3420,Z3420⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4924 u15 15) u79 79),(R Z7747 u64 64),(R Z985 u84 84)⟩,⟨Z1734,Z5454,Z1734,Z1734⟩,⟨(R u113 Z2553 113),(R Z6356 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3644,(R Z7296 u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7334 u24 24),(R u65 Z23 65)⟩,⟨Z1114,Z4956,(R Z7807 u64 64),Z1114⟩,⟨(R Z1812 u103 103),(R Z5492 u126 126),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6400 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z4084,(R Z7448 u80 80),Z267⟩,⟨Z1316,Z5120,Z1316,Z1316⟩,⟨(R u39 Z2001 39),Z5675,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2928 113),Z6552,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z498,(R (R (R Z4247 u15 15) u79 79) u126 126),Z7541,Z498⟩,⟨Z1421,(R (R Z5238 u15 15) u79 79),Z1421,Z1421⟩,⟨(R u44 Z2251 44),Z6066,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3183,(R Z6971 u24 24),Z3183,Z3183⟩⟩,⟨⟨(R Z720 u80 80),(R Z4583 u126 126),(R Z7665 u24 24),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5354 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u108 108),(R Z6248 u24 24),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3496,(R Z7192 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,Z7362,(R u1 Z44 1)⟩,⟨Z1140,Z4992,Z1140,Z1140⟩,⟨Z1847,Z5550,Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6436,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z4130,(R Z7475 u80 80),Z291⟩,⟨Z1346,(R Z5155 u126 126),Z1346,Z1346⟩,⟨(R (R Z2077 u103 103) u120 120),Z5732,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2997 u126 126),(R Z6600 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z534 u15 15),(R Z4280 u84 84),(R Z7569 u24 24),(R Z534 u15 15)⟩,⟨(R u124 Z1455 124),(R (R Z5261 u15 15) u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3296 124),Z7027,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4652,Z7691,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5383 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6292 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,Z7211,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3855,(R Z7406 u80 80),(R u1 Z102 1)⟩,⟨Z1179,(R Z5027 u126 126),Z1179,Z1179⟩,⟨Z1928,Z5603,Z1928,Z1928⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6473 u24 24),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z4187,Z7496,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1368,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1368,Z1368⟩,⟨Z2170,Z5773,Z2170,Z2170⟩,⟨(R u124 Z3034 124),(R Z6672 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4334,Z7606,(R Z563 u79 79)⟩,⟨(R u93 Z1487 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6162,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,Z7082,Z3337,Z3337⟩⟩,⟨⟨Z936,Z4908,Z7725,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6326 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3616,Z7251,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3883,(R (R Z7429 u24 24) u80 80),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u72 Z1230 72),(R (R Z5068 u15 15) u79 79),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1967,Z5638,Z1967,Z1967⟩,⟨(R (R Z2834 u103 103) u120 120),Z6502,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z466,(R (R Z4212 u15 15) u79 79),Z7518,Z466⟩,⟨Z1400,(R (R Z5217 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u44 Z2198 44),Z5846,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z6934 u24 24) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u68 Z599 68),Z4466,(R Z7644 u24 24),(R u68 Z599 68)⟩,⟨(R u29 Z1503 29),(R Z5321 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z6200,Z2382,Z2382⟩,⟨Z3432,(R Z7116 u24 24),Z3432,Z3432⟩⟩,⟨⟨Z993,(R (R Z4928 u15 15) u79 79),(R Z7762 u64 64),Z993⟩,⟨Z1749,Z5459,Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z6364,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3651,(R Z7302 u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7339 u24 24),(R u65 Z27 65)⟩,⟨(R Z1119 u24 24),Z4961,(R Z7811 u64 64),(R Z1119 u24 24)⟩,⟨(R Z1817 u103 103),(R Z5501 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6408,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4094,(R Z7453 u80 80),(R u72 Z276 72)⟩,⟨Z1323,Z5128,Z1323,Z1323⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5697,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2953,(R Z6568 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z502,(R (R Z4252 u15 15) u79 79),(R Z7545 u64 64),Z502⟩,⟨Z1430,(R (R (R Z5245 u15 15) u79 79) u126 126),Z1430,Z1430⟩,⟨(R u44 Z2260 44),Z6080,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3234 u64 64),(R Z6976 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z790,Z4595,(R Z7675 u24 24),Z790⟩,⟨(R u29 Z1566 29),(R Z5364 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6258,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3505,(R Z7197 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,Z7375,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1145,Z5005,Z1145,Z1145⟩,⟨(R u68 Z1854 68),(R Z5575 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2731,Z6444,Z2731,Z2731⟩⟩,⟨⟨(R u39 Z319 39),Z4151,(R Z7480 u80 80),(R u39 Z319 39)⟩,⟨Z1350,(R Z5163 u126 126),Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z5738,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,Z6612,Z3018,Z3018⟩⟩,⟨⟨(R Z538 u15 15),(R Z4290 u84 84),(R Z7574 u24 24),(R Z538 u15 15)⟩,⟨(R u29 Z1469 29),(R (R Z5267 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z6128,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7054,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z897,Z4670,Z7699,Z897⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5397 u84 84),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6300 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,(R Z7227 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,(R (R Z7411 u24 24) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1184,Z5041,Z1184,Z1184⟩,⟨Z1937,Z5610,Z1937,Z1937⟩,⟨(R Z2785 u126 126),(R Z6478 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z406,(R (R Z4194 u15 15) u79 79),(R Z7502 u24 24),Z406⟩,⟨Z1375,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1375,Z1375⟩,⟨Z2182,(R Z5781 u126 126),Z2182,Z2182⟩,⟨Z3044,(R Z6688 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z568,Z4350,(R Z7626 u64 64),Z568⟩,⟨(R u93 Z1491 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z6174 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,Z7086,Z3373,Z3373⟩⟩,⟨⟨Z958,Z4914,Z7733,Z958⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5437,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6336 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3620,Z7266,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z4050,(R Z7434 u80 80),(R (R u68 Z191 68) u84 84)⟩,⟨Z1254,(R Z5077 u84 84),Z1254,Z1254⟩,⟨Z1973,Z5654,Z1973,Z1973⟩,⟨(R (R Z2838 u103 103) u120 120),Z6516,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z476,(R (R Z4219 u15 15) u79 79),Z7525,Z476⟩,⟨Z1407,(R (R Z5223 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2235,Z6032,Z2235,Z2235⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6941 u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4518,(R (R Z7651 u24 24) u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5335 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6216,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3452,Z7133,Z3452,Z3452⟩⟩,⟨⟨Z1042,(R (R (R Z4935 u15 15) u79 79) u126 126),Z7772,Z1042⟩,⟨Z1754,Z5466,Z1754,Z1754⟩,⟨(R u49 Z2577 49),Z6370,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3677,(R Z7308 u24 24),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40501 ok40501)
