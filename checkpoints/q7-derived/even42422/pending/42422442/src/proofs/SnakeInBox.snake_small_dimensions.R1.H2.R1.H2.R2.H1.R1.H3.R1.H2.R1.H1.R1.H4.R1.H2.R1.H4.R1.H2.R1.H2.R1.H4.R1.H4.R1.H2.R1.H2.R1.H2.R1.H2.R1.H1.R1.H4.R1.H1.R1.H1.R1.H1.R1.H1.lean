import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s29417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 112161729380396) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601103884) (lf 891802896575283236) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590573) (lf 12348489776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9740205143287027277830) (lf 918841536031588368) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16308920467) (lf 131956428636256) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 1130537660042870852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 130857453863016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511056563710617616408) (lf 98961684168756) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8523604055) (lf 1062931982679457800) (lf 8523604055) (lf 8523604055)) (lf 14020088513050138345532)) (node (node (lf 253979) (lf 9371765723749927010320) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 17181138952) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 91269397528596) (lf 7986815079) (lf 7986815079)) (lf 3178789))) (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 139649654702126) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040648847) (lf 11141341222) (lf 16040648847) (lf 16040648847)) (node (lf 13503521126143666995246) (lf 140753326932016) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95117487743109) (lf 1335326) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702859460757) (lf 98960341893150) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622509721) (lf 1130538759688732742) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023543) (lf 1153056759033544792) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 112155823800387) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564851) (lf 9371846809433940754486) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 13288128520) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 14093884496544365527102)) (node (node (lf 303139) (lf 109961363914776) (lf 303139) (lf 303139)) (node (lf 12027736550504451858498) (lf 1044920335097200652) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781959) (lf 135249863294996) (lf 16577781959) (lf 16577781959)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 131953610063926) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 108862053597232) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452463) (lf 1153051259327840312) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731956875) (lf 13691543628) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 138546787287070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 2097403) (lf 680011) (lf 680011)) (lf 1144050111280365782)) (node (node (lf 963870386017198226) (lf 83572547584016) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107765) (lf 1144037459110920256) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 1099008059235991560) (lf 1876131) (lf 1876131)) (lf 141304291885280)) (node (node (lf 99517413499013) (lf 8855211858086892765208) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 972862741193359374) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 127553416003606) (lf 7449976939) (lf 7449976939)) (lf 3309881))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446957) (lf 138551887888456) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748119) (lf 1071957876786708536) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363561) (lf 118760544075846) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288473609) (lf 16912449603) (lf 3288473609) (lf 3288473609)) (node (lf 135801968320663) (lf 8265060173910305767468) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 140753998405750) (lf 1663131) (lf 1663131)) (lf 1693418338862825528)) (node (node (lf 5972893717) (lf 139647641436176) (lf 5972893717) (lf 5972893717)) (node (lf 8523341855) (lf 137999849668616) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 1098956382188994574) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 12416508069) (lf 12080021534) (lf 12416508069) (lf 12416508069)) (node (lf 127557845983428) (lf 1130494776001740822) (lf 127557845983428) (lf 127557845983428)) (node (lf 62129722466349) (lf 134151425392676) (lf 62129722466349) (lf 62129722466349)) (lf 3162439)))) (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 131952938975276) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 16845668388) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 972885277557686320) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9597722763) (lf 1135014318145765392) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 139654083887216) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603545) (lf 140750642700356) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389566549) (lf 130857722298476) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840614172431630340) (lf 819750794189783086) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 1144013269854847028) (lf 12416622745) (lf 12416622745)) (node (lf 1843423) (lf 891803990382395400) (lf 1843423) (lf 1843423)) (lf 141304224719037)) (node (node (lf 86441664369572064459407374) (lf 1143993478645547024) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 698140415009931276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 101165002326036) (lf 7449927751) (lf 7449927751)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674276) (lf 112162266251316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130855441318030) (lf 1044926383417786406) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194347) (lf 107764488110136) (lf 16175194347) (lf 16175194347))) (node (node (lf 774698310208405636) (lf 13087637548) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759956) (lf 100059853537310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687640) (lf 16846094424) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523800663) (lf 1153055660864077932) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517438318590189256710) (lf 1144026468625399884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466539) (lf 9371909859828724056118) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 15570108424) (lf 843877) (lf 843877)) (lf 140204310388927)) (node (node (lf 1368227) (lf 123155503644696) (lf 1368227) (lf 1368227)) (node (lf 12027736550504384708614) (lf 1130537656284774412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161895) (lf 1153051256911921172) (lf 7584161895) (lf 7584161895)) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 13690830912) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974708232082422267924) (lf 2056240) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 118760409858116) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 688195) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 1135039055815114782) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810643) (lf 1071984265065775208) (lf 1810643) (lf 1810643)) (lf 1144050110474928310)) (node (node (lf 1253401) (lf 94567664025616) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 1135017065582329928) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891)) (lf 3162371)) (node (node (lf 1368103) (lf 6715425574329711493144) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1107970730014720014) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 17181098006) (lf 15906726091) (lf 15906726091)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 11216124826914795126800) (lf 131955086458956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441649815) (lf 1130538758749208632) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124990184) (lf 134153707094086) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1187982) (lf 17047249022) (lf 1187982) (lf 1187982)) (node (lf 9076626847213796245654) (lf 8855446056262632734764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 1098956382188716040) (lf 6510321741) (lf 6510321741)) (lf 1024123)) (node (node (lf 5972893705) (lf 79169132412944) (lf 5972893705) (lf 5972893705)) (node (lf 139650796011694) (lf 107762541953032) (lf 139650796011694) (lf 139650796011694)) (node (lf 15906709733) (lf 118756785979406) (lf 15906709733) (lf 15906709733)) (lf 3162383)) (node (node (lf 12349391012) (lf 13690830878) (lf 12349391012) (lf 12349391012)) (node (lf 1679563) (lf 1130511268676403222) (lf 1679563) (lf 1679563)) (node (lf 139104396091627) (lf 9003074047650059616292) (lf 139104396091627) (lf 139104396091627)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 59926672416805) (lf 100067235512366) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062962225558880396) (lf 1107975678689460260) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 15570108464) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 94563637493790) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332425) (lf 972886381565771846) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329169461) (lf 134156391448686) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190661) (lf 900827140072210486) (lf 99516071190661) (lf 99516071190661)) (node (lf 516147) (lf 1144013269855010868) (lf 516147) (lf 516147)) (node (lf 2089183) (lf 393224) (lf 2089183) (lf 2089183)) (lf 9445872513900345131196)) (node (node (lf 4362330129) (lf 9371954874934276915216) (lf 4362330129) (lf 4362330129)) (node (lf 112713432342661) (lf 828747552983023628) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 107762072190996) (lf 6912794663) (lf 6912794663)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3359083) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763625100) (lf 131953475846196) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7718215763) (lf 1098969578946330662) (lf 7718215763) (lf 7718215763)) (node (lf 132507192058031) (lf 118759604551736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891447050372) (lf 12215148598) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 117653516058654) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 16846258284) (lf 778333) (lf 778333)) (lf 69826975031351)) (node (node (lf 118207768879251) (lf 138546787287107) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 1144024264971190336) (lf 2056363) (lf 2056363)) (node (lf 876647) (lf 16509747208) (lf 876647) (lf 876647)) (lf 9445881521099197104318)) (node (node (lf 10773132750418740527108) (lf 83567178924056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503909063) (lf 738675560569667598) (lf 15503909063) (lf 15503909063)) (node (lf 16175145191) (lf 91269531746326) (lf 16175145191) (lf 16175145191)) (lf 3424565))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 1071952929991475342) (lf 16107044928) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 17180876848) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695729) (lf 134153572876356) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9346855575561) (lf 15033172003) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 7527082324569524437036) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 1130537662727225452) (lf 1827027) (lf 1827027)) (lf 7986815065)) (node (node (lf 1677910025) (lf 9664200720) (lf 1677910025) (lf 1677910025)) (node (lf 4362592303) (lf 1135030259721961556) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 130851279847436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 12282355879) (lf 7379517368183718068248) (lf 12282355879) (lf 12282355879)) (node (lf 12101532535098123517960) (lf 828747553519894548) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15772246187) (lf 11006246948) (lf 15772246187) (lf 15772246187)) (lf 3473729))) (node (node (node (lf 40133315338247) (lf 3506559) (lf 40133315338247) (lf 40133315338247)) (node (lf 3691421747) (lf 15033172052) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164759) (lf 1130512371275055172) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 1153040265150922822) (lf 1990771) (lf 1990771))) (node (node (lf 3422740499) (lf 112163272884254) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558581) (lf 8855256906177794457646) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369933) (lf 972858889278226440) (lf 8389369933) (lf 8389369933)) (lf 2072827)) (node (node (lf 119307280507029) (lf 1143993478645268496) (lf 119307280507029) (lf 119307280507029)) (node (lf 11806208975238779568176) (lf 118757658394632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 134149948997646) (lf 16443613413) (lf 16443613413)) (lf 3162391)) (node (node (lf 15570763942) (lf 16107044894) (lf 15570763942) (lf 15570763942)) (node (lf 15772246155) (lf 1071941933532561430) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 118758396592166) (lf 139104127639725) (lf 139104127639725)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 117659421818926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040681671) (lf 882796796832153638) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 16509747248) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000834017446539126980612) (lf 83568521404440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447573) (lf 95661806960670) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385241) (lf 1130534361642156102) (lf 5973385241) (lf 5973385241)) (node (lf 1135041812513980596) (lf 1153049062452035672) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966046916740) (lf 963880284506996808) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548467) (lf 1008906378532094006) (lf 1548467) (lf 1548467)) (node (lf 141302345490649) (lf 1062950674377408520) (lf 141302345490649) (lf 141302345490649)) (lf 2089087)) (node (node (lf 6509764625) (lf 95667712540696) (lf 6509764625) (lf 6509764625)) (node (lf 1026930679425286276) (lf 891797947766325260) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 127553281785876) (lf 15638257831) (lf 15638257831)) (lf 3375405))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 109963377180726) (lf 61026184060967) (lf 61026184060967)) (node (lf 1089988771729391762) (lf 101165472088112) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17114718443) (lf 17181376568) (lf 17114718443) (lf 17114718443))) (node (node (lf 81604190059559036492267526) (lf 1597504) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424767508503) (lf 112155823800350) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 16846323828) (lf 778323) (lf 778323)) (lf 140204310323415)) (node (node (lf 118209782145171) (lf 1144031961552699459) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 138546787287104) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 1108004263508508680) (lf 1892581) (lf 1892581)) (lf 141304358904033)) (node (node (lf 11611185285) (lf 6420241640352802766872) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 1130511268139532302) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 7969876227838769135638) (lf 15638241481) (lf 15638241481)) (lf 3424567))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688749) (lf 13422461000) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 1130512370469748792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792662138928) (lf 9002983993249698086980) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288473615) (lf 16107044899) (lf 3288473615) (lf 3288473615)) (node (lf 135801968418983) (lf 7527091331768779194412) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 140753461534830) (lf 1728715) (lf 1728715)) (lf 7852597305)) (node (node (lf 48929945346057) (lf 117657408552976) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309023) (lf 85221546491912) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 82472901722126) (lf 7047258181) (lf 7047258181)) (lf 3178761)) (node (node (lf 15503646887) (lf 8855337958876459368472) (lf 15503646887) (lf 15503646887)) (node (lf 128107668906181) (lf 10403086356) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722712109) (lf 118758262374436) (lf 62129722712109) (lf 62129722712109)) (lf 3178821))) (node (node (node (lf 9739988966106397196292) (lf 13087408144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 1130533261996294212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 134154915053656) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 7379517383576880857140) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553499295948) (lf 828744798566531080) (lf 138553499295948) (lf 138553499295948)) (lf 2072701)) (node (node (lf 118757524684948) (lf 810727102059282448) (lf 118757524684948) (lf 118757524684948)) (node (lf 680003) (lf 134150821412872) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 7969669061156398088212) (lf 16443547813) (lf 16443547813)) (lf 3408159)) (node (node (lf 7181033515) (lf 98967589650476) (lf 7181033515) (lf 7181033515)) (node (lf 12249124504285601153092) (lf 1130538756467507222) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091597) (lf 134151559610406) (lf 139104396091597) (lf 139104396091597)) (lf 3375445))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 15772016811) (lf 11543412780) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 1130512369127571492) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 1098979471933243440) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9740205143287027277828) (lf 107212048072720) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1107993270875504708) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 134155988795496) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 963869282075672628) (lf 12416639157) (lf 12416639157)) (node (lf 6376054815) (lf 1098960780235292680) (lf 6376054815) (lf 6376054815)) (lf 114852565098911132447113276)) (node (node (lf 1269907) (lf 918813493921579024) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 17181925384) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 7969741118750436147220) (lf 7047274567) (lf 7047274567)) (lf 3195173))) (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 100067638165556) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845455) (lf 16845684774) (lf 16040845455) (lf 16040845455)) (node (lf 13503584177088541573166) (lf 140753461166128) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 112709673787525) (lf 548894) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322458773) (lf 98961684070430) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441666201) (lf 140750777180230) (lf 119311441666201) (lf 119311441666201)) (node (lf 8523800691) (lf 9076897090125446414440) (lf 8523800691) (lf 8523800691))) (node (node (lf 30238650327059) (lf 112163272949836) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564843) (lf 1080963973643927606) (lf 1564843) (lf 1564843)) (node (lf 140752589668572) (lf 1062958370958917640) (lf 140752589668572) (lf 140752589668572)) (lf 141304358953199)) (node (node (lf 319523) (lf 112160387203096) (lf 319523) (lf 319523)) (node (lf 12027664485213765386246) (lf 1062934733606715404) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781927) (lf 17181081620) (lf 16577781927) (lf 16577781927)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 91276186993368266130636814) (lf 138550679928886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400632900) (lf 138001997414448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 9076897063737167347768) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387271) (lf 13690830915) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104703966975552176150) (lf 1144031961552699422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007699) (lf 1071975468972752984) (lf 1007699) (lf 1007699)) (lf 1144050111280365750)) (node (node (lf 7896026202252887867526) (lf 684626310210977808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107757) (lf 1135039055815114816) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 140753326931976) (lf 1925351) (lf 1925351)) (lf 1157564759124345056)) (node (node (lf 125906229502117) (lf 9297933715856727310360) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 1071941932995690510) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960523) (lf 129752439291926) (lf 7449960523) (lf 7449960523)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 62125695672337) (lf 139651399532616) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881991) (lf 1130534360702631992) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419347177) (lf 127556637229126) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731948684) (lf 16913031292) (lf 9731948684) (lf 9731948684)) (node (lf 7010591510958326464662) (lf 9298077842039919706156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 140754334695542) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1693418338862694456)) (node (node (lf 31337759285257) (lf 774698303697960976) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292335) (lf 10402267144) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 101164599672846) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 15637733541) (lf 12214255646) (lf 15637733541) (lf 15637733541)) (node (lf 1663051) (lf 137998776008726) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 135250937036836) (lf 68726792233005) (lf 68726792233005)) (lf 3211591)))) (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 138550008840236) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1062939682415673380) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368015970476) (lf 1098986069003108400) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476770955) (lf 1144021517400522768) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 139654889193596) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288983) (lf 140754334285892) (lf 6510288983) (lf 6510288983)) (node (lf 8389566517) (lf 134156257230956) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182981059645083369476) (lf 900815593925050414) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717040857240) (lf 8265042163909842763828) (lf 101717040857240) (lf 101717040857240)) (node (lf 17114603743) (lf 11140382728) (lf 17114603743) (lf 17114603743)) (lf 141304224653501)) (node (node (lf 2080579601) (lf 9371846788543219826704) (lf 2080579601) (lf 2080579601)) (node (lf 97926681115941660810297348) (lf 738675560435449868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 7969822183543728963604) (lf 7449927719) (lf 7449927719)) (lf 3326245))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 12080283700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528078) (lf 1062940781927301158) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192090799) (lf 7969876246530466807864) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 918813498284261508) (lf 11678277678) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002839869819446395028) (lf 1008906378532012062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 15570526312) (lf 119311374549144) (lf 119311374549144)) (node (lf 8523800631) (lf 1153056760912593012) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 117653516222531) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 9372026953419035902006) (lf 1466523) (lf 1466523)) (node (lf 876645) (lf 15838576648) (lf 876645) (lf 876645)) (lf 9445881521099734106334)) (node (node (lf 1400995) (lf 131951596797976) (lf 1400995) (lf 1400995)) (node (lf 14430052551) (lf 1107970729880502284) (lf 14430052551) (lf 14430052551)) (node (lf 7584161893) (lf 1153055654958497812) (lf 7584161893) (lf 7584161893)) (lf 3195187))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 688192) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400518164) (lf 127553751547952) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946281) (lf 127556503011396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 1597524) (lf 11745222791) (lf 11745222791)) (node (lf 105015777091751) (lf 6641611587432091074604) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 1108013062084804712) (lf 1810635) (lf 1810635)) (lf 7986913385)) (node (node (lf 1677910037) (lf 95667175669776) (lf 1677910037) (lf 1677910037)) (node (lf 138551150149804) (lf 8855446073854818779212) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925315) (lf 118756651761676) (lf 1925315) (lf 1925315)) (lf 3187075)) (node (node (lf 10846928735012479320070) (lf 810731500105793560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 140747891392526) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 9076770944255903072278) (lf 15906726059) (lf 15906726059)) (lf 3375425))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333678096) (lf 138552156323916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804250415255) (lf 140749837656120) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753663541484) (lf 135253218738246) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1187980) (lf 107213926793246) (lf 1187980) (lf 1187980)) (node (lf 9076653869361651826838) (lf 9298167914032467279916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 675621309442588680) (lf 8389402717) (lf 8389402717)) (lf 1040507)) (node (node (lf 5973155865) (lf 918813493921300496) (lf 5973155865) (lf 5973155865)) (node (lf 4362575929) (lf 138001997414408) (lf 4362575929) (lf 4362575929)) (node (lf 16443580645) (lf 127552879132686) (lf 16443580645) (lf 16443580645)) (lf 3244303)) (node (node (lf 127555698213028) (lf 688158) (lf 127555698213028) (lf 127555698213028)) (node (lf 15772262603) (lf 891797948437413910) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 11140464678) (lf 132507057873101) (lf 132507057873101)) (lf 3375433)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 11677466670) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464460) (lf 140748495478820) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574827) (lf 15838576688) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 42334217674763) (lf 900803493189935128) (lf 42334217674763) (lf 42334217674763)) (node (lf 93091568025198314593222676) (lf 963864884028997662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288981) (lf 1044943975603830854) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 17181868148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83572884127876) (lf 963877534855512118) (lf 83572884127876) (lf 83572884127876)) (node (lf 417835) (lf 9298167918430513791028) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 134148203610120) (lf 1843297) (lf 1843297)) (lf 9445872513900345000124)) (node (node (lf 6509813777) (lf 9372080975723843518480) (lf 6509813777) (lf 6509813777)) (node (lf 1026932878649893058) (lf 1130504670935449612) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040927463) (lf 7969876226739257507860) (lf 16040927463) (lf 16040927463)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3391851) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1130538757541249062) (lf 16309215443) (lf 16309215443)) (node (lf 17114734831) (lf 127555697705016) (lf 17114734831) (lf 17114734831))) (node (node (lf 918828891648401540) (lf 524323) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772796951) (lf 131948912050206) (lf 31339772796951) (lf 31339772796951)) (node (lf 761939) (lf 15973179502) (lf 761939) (lf 761939)) (lf 140204310421719)) (node (node (lf 100615582834823) (lf 139646433132611) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056347) (lf 112155823800384) (lf 2056347) (lf 2056347)) (node (lf 843843) (lf 2097160) (lf 843843) (lf 843843)) (lf 9408965512754617893054)) (node (node (lf 10773348923200854310916) (lf 83568521101336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430036103) (lf 747682759824424974) (lf 14430036103) (lf 14430036103)) (node (lf 15638257865) (lf 10066722838) (lf 15638257865) (lf 15638257865)) (lf 3522869))) (node (node (node (lf 1543577607) (lf 3539321) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 16912449600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254295) (lf 882806692436803640) (lf 65426915254295) (lf 65426915254295)) (node (lf 1657386792662171752) (lf 135253084520516) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 26939175854093) (lf 15033720928) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669479) (lf 810742496564248620) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 1099009161364930670) (lf 1827019) (lf 1827019)) (lf 7986815033)) (node (node (lf 3825410071) (lf 109960827043856) (lf 3825410071) (lf 3825410071)) (node (lf 4362592287) (lf 1135039055815114836) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 135249326424076) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 11745419399) (lf 900803493190172696) (lf 11745419399) (lf 11745419399)) (node (lf 119310502125765) (lf 882790749048438804) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444023324234301610) (lf 101166076067876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506497))) (node (node (node (lf 40133852209159) (lf 3539327) (lf 40133852209159) (lf 40133852209159)) (node (lf 7717969971) (lf 16107044948) (lf 7717969971) (lf 7717969971)) (node (lf 135804653068487) (lf 13154607172) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 127557845188696) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570224147) (lf 5637693470) (lf 5570224147) (lf 5570224147)) (node (lf 3825655861) (lf 9371765740242601426990) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 1062930883167813640) (lf 15101305037) (lf 15101305037)) (lf 2089211)) (node (node (lf 119309428007063) (lf 6641602564839673528336) (lf 119309428007063) (lf 119309428007063)) (node (lf 565315) (lf 138004279394312) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 6789077440436839301140) (lf 15906676933) (lf 15906676933)) (lf 3211543)) (node (node (lf 15570763940) (lf 16912449566) (lf 15570763940) (lf 15570763940)) (node (lf 1679437) (lf 1130534358420930582) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 127554489745446) (lf 139104396091621) (lf 139104396091621)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 123156980039726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13624729743) (lf 1130511269750145062) (lf 13624729743) (lf 13624729743)) (node (lf 69826438291503) (lf 2097200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887797121270329483268) (lf 1080971123154092056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101716973625493) (lf 963865983540641822) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 1098987171132375110) (lf 6510288969) (lf 6510288969)) (node (lf 138554908754100) (lf 9003074076237361938520) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 98966248267908) (lf 1080973869248479299) (lf 98966248267908) (lf 98966248267908)) (node (lf 1548459) (lf 1080963973643763766) (lf 1548459) (lf 1548459)) (node (lf 141302345474265) (lf 1098979471933243400) (lf 141302345474265) (lf 141302345474265)) (lf 14093884496544902529118)) (node (node (lf 6510092313) (lf 98966247473176) (lf 6510092313) (lf 6510092313)) (node (lf 1026932878448541828) (lf 10403020812) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577847527) (lf 129752305074196) (lf 16577847527) (lf 16577847527)) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 61027123601455) (lf 12214501430) (lf 61027123601455) (lf 61027123601455)) (node (lf 64327403610181) (lf 138001057775664) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773485231) (lf 9002983986652628320312) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961448974183116652550) (lf 13423108168) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633159703) (lf 1080976068271767582) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 16510050422) (lf 778315) (lf 778315)) (lf 140204310323383)) (node (node (lf 118209782145159) (lf 1135039055815114819) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 1080981565829988416) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 140751984590856) (lf 1925349) (lf 1925349)) (lf 141304224686305)) (node (node (lf 15369347237) (lf 6641602569237720039448) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 891797947900542990) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145161) (lf 108861718052886) (lf 16175145161) (lf 16175145161)) (lf 3506487))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622097) (lf 117661166649416) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038389123694614) (lf 12349300792) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1657386792527921200) (lf 9076770969544670511172) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1140957193) (lf 16107044931) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 8264961094718503436332) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 1130538762775740532) (lf 2056403) (lf 2056403)) (lf 7852466233)) (node (node (lf 48932092846103) (lf 123154966773776) (lf 48932092846103) (lf 48932092846103)) (node (lf 8523341879) (lf 85222083428360) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 90169483231246) (lf 7047258149) (lf 7047258149)) (lf 3211529)) (node (node (lf 100617059360903) (lf 9371846792941266337816) (lf 100617059360903) (lf 100617059360903)) (node (lf 118760746303684) (lf 972862741596012564) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129722662989) (lf 127554355527716) (lf 62129722662989) (lf 62129722662989)) (lf 3195205))) (node (node (node (lf 79791760533807327459983364) (lf 774698305241579536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16308936883) (lf 131955757547606) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 1071964473856475204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 135254426697816) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 878297596391964716) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 8264961099116549947444) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 891795194289242120) (lf 6510338135) (lf 6510338135)) (lf 14020088513050675347548)) (node (node (lf 972878684850667668) (lf 810727103401459728) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1614019) (lf 138005084798984) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 8707538824106122330132) (lf 15369543845) (lf 15369543845)) (lf 3440927)) (node (node (lf 11745468587) (lf 100067101294636) (lf 11745468587) (lf 11745468587)) (node (lf 12249052438445024641036) (lf 747687708499165220) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091565) (lf 135251071254566) (lf 139104396091565) (lf 139104396091565)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 15771984011) (lf 117659287601196) (lf 15771984011) (lf 15771984011)) (node (lf 112713566560397) (lf 11007123492) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 140749836845104) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1006739467) (lf 963877532305375248) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 139653010145376) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 1130538759554515012) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852679253) (lf 135255500439656) (lf 7852679253) (lf 7852679253))) (node (node (lf 46732801155093) (lf 1144021519279570988) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107974297) (lf 1008905279020466228) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523603999) (lf 1107967979624251400) (lf 8523603999) (lf 8523603999)) (lf 141304224719085)) (node (node (lf 1269899) (lf 1008885487811166224) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 698136016963354636) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 9932505108) (lf 7047274535) (lf 7047274535)) (lf 3227941))) (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 130304812884109) (lf 12080119860) (lf 130304812884109) (lf 130304812884109)) (node (lf 130856783528134) (lf 972868789379727398) (lf 130856783528134) (lf 130856783528134)) (node (lf 13503584177088541540398) (lf 140753863868464) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 112711552868493) (lf 1597470) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936804533563976614036) (lf 1008905279020367902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622395033) (lf 140754334302278) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986896983) (lf 1153055660595642472) (lf 7986896983) (lf 7986896983))) (node (node (lf 47830836371475) (lf 1080976073842098252) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564827) (lf 1135007169977679926) (lf 1564827) (lf 1564827)) (node (lf 140752589668568) (lf 1098987168514752520) (lf 140752589668568) (lf 140752589668568)) (lf 141304358953183)) (node (node (lf 417827) (lf 10201235480) (lf 417827) (lf 417827)) (node (lf 12027736542807803314182) (lf 1071941932861472780) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 9076843000750429503508) (lf 15503777959) (lf 15503777959)) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 139650191573046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762089264516544363790356) (lf 1269808) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718383) (lf 1153055657374416952) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956871) (lf 13691805772) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 1080987063388209182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608356753915930) (lf 1130537661385048152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1144050111280234678)) (node (node (lf 963870386017198214) (lf 684626312492679184) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685058221) (lf 1144052852273938496) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 90169349013516) (lf 1990887) (lf 1990887)) (lf 141304291786976)) (node (node (lf 125905692565637) (lf 783709902341521432) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 1130534357884059662) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261412394) (lf 130851950936086) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446929) (lf 13690896460) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610110881943) (lf 1098979474550980664) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153054011731837160) (lf 129755660517446) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731948684) (lf 17046986878) (lf 9731948684) (lf 9731948684)) (node (lf 9076653869361651925158) (lf 1008900880974118956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 9395339272) (lf 1810525) (lf 1810525)) (lf 1693418338057388088)) (node (node (lf 48929945329673) (lf 810727101253795856) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325175) (lf 101165472088072) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 107761669537806) (lf 7852564517) (lf 7852564517)) (lf 3195149)) (node (node (lf 15637880999) (lf 524318) (lf 15637880999) (lf 15637880999)) (node (lf 7181279307) (lf 1130504671606538262) (lf 7181279307) (lf 7181279307)) (node (lf 110016382146554406048989228) (lf 17181212708) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 59926403964965) (lf 139649520484396) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464516) (lf 1071946881670430756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298226494919463764140) (lf 13288128560) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476787339) (lf 10939990040) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 94562295316510) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 13288824902) (lf 5973401673) (lf 5973401673)) (node (lf 7852564533) (lf 135255768875116) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981059645284720644) (lf 900827139535339566) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 516157) (lf 1008905279020630068) (lf 516157) (lf 516157)) (node (lf 1827031) (lf 972868784883023880) (lf 1827031) (lf 1827031)) (lf 139104664527037)) (node (node (lf 4362330137) (lf 1134986279256752144) (lf 4362330137) (lf 4362330137)) (node (lf 97926681115943859833552900) (lf 747682759690207244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 8707691946493453205524) (lf 7986798663) (lf 7986798663)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674252) (lf 117659824472116) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783495310) (lf 1071947981182058534) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203907735783) (lf 1153029269094957112) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7527046280383705464964) (lf 13087653934) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857884217955877012) (lf 1144014369366392862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 16846225512) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 7986798679)) (node (node (lf 84023517546408279848181766) (lf 131948912214083) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 2056371) (lf 109956800512064) (lf 2056371) (lf 2056371)) (node (lf 827459) (lf 15972810760) (lf 827459) (lf 827459)) (lf 9445881521099734106302)) (node (node (lf 1466531) (lf 138548666662936) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 140747891376140) (lf 15503794375) (lf 15503794375)) (node (lf 7584161865) (lf 90170020102166) (lf 7584161865) (lf 7584161865)) (lf 3375413))) (node (node (node (lf 882795696851353733) (lf 3408249) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 855780147877691534) (lf 14362001472) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 129752774836272) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 129755526299716) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 783705509597364358) (lf 14362632278) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015777091735) (lf 8855220876281263800364) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056413) (lf 140753058619496) (lf 2056413) (lf 2056413)) (lf 7986913369)) (node (node (lf 13745439023113) (lf 98965710602256) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 9298167931624653324364) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 127552744914956) (lf 1990851) (lf 1990851)) (lf 3195139)) (node (node (lf 10847144907794593103878) (lf 7379508360984463310872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 698140415546802196) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 9076843001849941131286) (lf 16040943819) (lf 16040943819)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 11216124835161333661712) (lf 139651667968076) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 135804116164807) (lf 140754334187576) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753663541480) (lf 17181491270) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 107214061027358) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 7896026214343152943150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 828743699054886920) (lf 6241820749) (lf 6241820749)) (lf 1007731)) (node (node (lf 48932092846089) (lf 79170474590224) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575921) (lf 1269768) (lf 4362575921) (lf 4362575921)) (node (lf 15638241477) (lf 129751902421006) (lf 15638241477) (lf 15638241477)) (lf 3195157)) (node (node (lf 15570616484) (lf 14362001438) (lf 15570616484) (lf 15570616484)) (node (lf 1925323) (lf 10403102742) (lf 1925323) (lf 1925323)) (node (lf 132507057873069) (lf 107763280150566) (lf 132507057873069) (lf 132507057873069)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 109962840309806) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 91269867372582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929839) (lf 15972810800) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 42334217707533) (lf 900827138058944536) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517816152213) (lf 1080958476085461022) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 1062958374113345606) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461493) (lf 17181884534) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966248267922) (lf 1144021519950659638) (lf 98966248267922) (lf 98966248267922)) (node (lf 94905178124558540946620442) (lf 900819985864589366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338137) (lf 12348489736) (lf 6510338137) (lf 6510338137)) (lf 9445872513899808129212)) (node (node (lf 6510092319) (lf 10200793112) (lf 6510092319) (lf 6510092319)) (node (lf 918844288368394372) (lf 882790748511567884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577798375) (lf 108861583835156) (lf 16577798375) (lf 16577798375)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349415) (lf 139650057355316) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134419) (lf 140748629696550) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 129754720993336) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171471) (lf 1335360) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 138546787123230) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 16846274670) (lf 761931) (lf 761931)) (lf 140204310421687)) (node (node (lf 118207768879239) (lf 1080981565829988419) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 123151745450048) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876579) (lf 1044953867785797640) (lf 876579) (lf 876579)) (lf 141304359002353)) (node (node (lf 10773348927598900822020) (lf 963853888912605208) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503777927) (lf 1130504671069667342) (lf 15503777927) (lf 15503777927)) (node (lf 132506789388489) (lf 101165136543766) (lf 132506789388489) (lf 132506789388489)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 17046683712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 1130511270958104632) (lf 65426780905495) (lf 65426780905495)) (node (lf 13577312605488510992432) (lf 17181474884) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973577) (lf 15033172035) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 1108016360619688046) (lf 2056415) (lf 2056415)) (lf 7986683961)) (node (node (lf 5972893719) (lf 112159850332176) (lf 5972893719) (lf 5972893719)) (node (lf 8523358271) (lf 9372026971011221946454) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 17181016076) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 15503581351) (lf 1080947480969347096) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147973) (lf 1130511268542185492) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 107763145932836) (lf 1941613) (lf 1941613)) (lf 3522881))) (node (node (node (lf 40133852209157) (lf 878285499884830736) (lf 40133852209157) (lf 40133852209157)) (node (lf 92487031301390908245950482) (lf 16912449620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 16845930564) (lf 135804116066455) (lf 135804116066455)) (node (lf 111830139851395719213236274) (lf 129756868477016) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10134659219) (lf 131954482479134) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 9298167915131978907694) (lf 4362543159) (lf 4362543159)) (node (lf 16980386013) (lf 1098959680723648520) (lf 16980386013) (lf 16980386013)) (lf 2056435)) (node (node (lf 119309428007061) (lf 7527046280379342618640) (lf 119309428007061) (lf 119309428007061)) (node (lf 581699) (lf 129752774836232) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 7305586274501646270484) (lf 15906676901) (lf 15906676901)) (lf 3277079)) (node (node (lf 1400875) (lf 17046683678) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1098963531296833558) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 129753513033766) (lf 132507057823949) (lf 132507057823949)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307602444) (lf 131953073193006) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040681615) (lf 891803996086911014) (lf 16040681615) (lf 16040681615)) (node (lf 13503584177088541573222) (lf 1098997064119550000) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 95117487743115) (lf 1135014318682636312) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 1008901980485435422) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973286937) (lf 1130537660177088582) (lf 5973286937) (lf 5973286937)) (node (lf 134706416615604) (lf 9076897081329353392216) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237015) (lf 1144024264971190339) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 1144014369366474806) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942040) (lf 13153894408) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 14093884496544902529086)) (node (node (lf 6510092305) (lf 100065759117336) (lf 6510092305) (lf 6510092305)) (node (lf 1630279) (lf 16845471756) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 130851816718356) (lf 16040911047) (lf 16040911047)) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 117659958689846) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933972254741) (lf 107762541953072) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 9076770962947600744504) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961448981879765196806) (lf 13422362691) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93694038668630720082395158) (lf 1135019264605519902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007711) (lf 16846340214) (lf 1007711) (lf 1007711)) (lf 140204310192311)) (node (node (lf 819738705199775878) (lf 1144046255204073539) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8389140541) (lf 1144031961552699456) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1099005860212703240) (lf 1990885) (lf 1990885)) (lf 1157564759124345056)) (node (node (lf 12148056197) (lf 774702703086764056) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 10403037198) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 8707754997987748134934) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522871))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446959) (lf 123158724870216) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748167) (lf 16845832248) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 9003074065242245660740) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175837705) (lf 16107724912) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802505322663) (lf 918828887084367916) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 140753864188020) (lf 1728667) (lf 1728667)) (lf 7047159865)) (node (node (lf 1677893641) (lf 131951059927056) (lf 1677893641) (lf 1677893641)) (node (lf 4228243487) (lf 85222217662472) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 91268994875406) (lf 7852630117) (lf 7852630117)) (lf 3227913)) (node (node (lf 127005875364007) (lf 11543085086) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839325892) (lf 738675561106538518) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930637) (lf 129753378816036) (lf 68727060930637) (lf 68727060930637)) (lf 3293509))) (node (node (node (lf 9740205138888510980100) (lf 878300893047848976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 138552827412566) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 1130534361507938372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880275) (lf 17181638744) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 810742495423397932) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 900818886352961588) (lf 3825639449) (lf 3825639449)) (node (lf 8523620447) (lf 10066509832) (lf 8523620447) (lf 8523620447)) (lf 14020088513050675347516)) (node (node (lf 118759605084310) (lf 9297969740255699828752) (lf 118759605084310) (lf 118759605084310)) (node (lf 1630403) (lf 135250333057032) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 90169885884436) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 11611234443) (lf 11543248940) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 828752501791981604) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057627309) (lf 17181229094) (lf 132507057627309) (lf 132507057627309)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 8633859947400709554314) (lf 123156845821996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 11006861348) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167084) (lf 13153894448) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033287691) (lf 1080971122617221136) (lf 5033287691) (lf 5033287691)) (node (lf 31339638464533) (lf 138554572243056) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401685) (lf 140750642962500) (lf 5973401685) (lf 5973401685)) (node (lf 7852679221) (lf 17181769832) (lf 7852679221) (lf 7852679221))) (node (node (lf 10182981044251920580612) (lf 819750800632234030) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 1135006070465888308) (lf 12416639129) (lf 12416639129)) (node (lf 15101321431) (lf 11006148616) (lf 15101321431) (lf 15101321431)) (lf 141304224719069)) (node (node (lf 2080563215) (lf 1134986279256588304) (lf 2080563215) (lf 2080563215)) (node (lf 55531042054213) (lf 698139315498287116) (lf 55531042054213) (lf 55531042054213)) (node (lf 7986864231) (lf 1098959680723877908) (lf 7986864231) (lf 7986864231)) (lf 3260709))) (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 109963242962996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122059348295822) (lf 1130522264866586662) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203907735787) (lf 140753998102576) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552835717) (lf 11544059948) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 1135006070465789982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687688) (lf 14496784472) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986896951) (lf 1153056760107286632) (lf 7986896951) (lf 7986896951))) (node (node (lf 47832447049751) (lf 1135019264605519939) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 8855401025763917086774) (lf 2056383) (lf 2056383)) (node (lf 140752589652184) (lf 14496235528) (lf 140752589652184) (lf 140752589652184)) (lf 141304358887615)) (node (node (lf 1351843) (lf 117657945423896) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 1098963530625744908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 9003074038853966594068) (lf 1908841) (lf 1908841)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 13422362688) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632852) (lf 1007664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017710) (lf 108864805060676) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745239183) (lf 1335380) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 1135030259721961502) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 1062977065811017832) (lf 1827037) (lf 1827037)) (lf 1112522164304265398)) (node (node (lf 963870385950048390) (lf 9663922192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 918844280784126024) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 9395634188) (lf 1892547) (lf 1892547)) (lf 141304157569248)) (node (node (lf 8412526040113556504708) (lf 7379481339386699038744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 1098963530759962638) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 134150485868566) (lf 16040960235) (lf 16040960235)) (lf 3522875))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 11215908654132681342992) (lf 123158993305676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804250415303) (lf 1130537659237564472) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153054011731837160) (lf 130855172161606) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731948684) (lf 17046683715) (lf 9731948684) (lf 9731948684)) (node (lf 9076653869361651925142) (lf 1135001672419541036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 9529573384) (lf 6510321749) (lf 6510321749)) (lf 1693417238545760312)) (node (node (lf 3825410057) (lf 819734300642754576) (lf 3825410057) (lf 3825410057)) (node (lf 17114325167) (lf 138001057775624) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 108861181181966) (lf 6778560549) (lf 6778560549)) (lf 3244301)) (node (node (lf 15637880997) (lf 13422362654) (lf 15637880997) (lf 15637880997)) (node (lf 12175328511995280900106) (lf 882790749182656534) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 110016824868412175078228012) (lf 9076843009546522525732) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 98967723868206) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 1098968479434702884) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007367613317292) (lf 14496235568) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7453250302387237781643) (lf 10201096216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 918828887084204062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401625) (lf 16845946950) (lf 5973401625) (lf 5973401625)) (node (lf 7852433461) (lf 17181802604) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 1080971124630487086) (lf 99516071190675) (lf 99516071190675)) (node (lf 499739) (lf 1135006070466052148) (lf 499739) (lf 499739)) (node (lf 17114587351) (lf 1098969576328445960) (lf 17114587351) (lf 17114587351)) (lf 9445872513900345131228)) (node (node (lf 6509813785) (lf 1143993478645710864) (lf 6509813785) (lf 6509813785)) (node (lf 125907840344261) (lf 85221546786828) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 9002839851673342902292) (lf 7986798631) (lf 7986798631)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 123157382692916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 1130534359494672422) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 108863999754296) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828891648401546) (lf 12080930868) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424645268) (lf 112155286831134) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866572952) (lf 15838961772) (lf 123159866572952) (lf 123159866572952)) (lf 7986667575)) (node (node (lf 100615582834835) (lf 138549404860500) (lf 100615582834835) (lf 100615582834835)) (node (lf 1400987) (lf 1008916274136809536) (lf 1400987) (lf 1400987)) (node (lf 827427) (lf 16375513096) (lf 827427) (lf 827427)) (lf 9445881521099733975230)) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 698140415144149006) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040712) (lf 7305658333195195957270) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 15033172032) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 138005219033136) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856913457) (lf 130855037943876) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 810742495222071340) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810587) (lf 1071986464089030764) (lf 1810587) (lf 1810587)) (lf 7986913337)) (node (node (lf 31337759301653) (lf 100065222246416) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592311) (lf 1080981565829988436) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 129751768203276) (lf 1990819) (lf 1990819)) (lf 3326211)) (node (node (lf 10847144912192639614982) (lf 819738699360550936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532535098123534404) (lf 747682760227078164) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040943787) (lf 91270471270436) (lf 16040943787) (lf 16040943787)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 14362001492) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 891820488761327684) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753663525096) (lf 8707836089169320017990) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1543675923) (lf 13086752798) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 8264961095818015064110) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 9932275720) (lf 8389369941) (lf 8389369941)) (lf 1007723)) (node (node (lf 101715094462613) (lf 1134986279256309776) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543153) (lf 2056200) (lf 4362543153) (lf 4362543153)) (node (lf 15638241445) (lf 130851414065166) (lf 15638241445) (lf 15638241445)) (lf 3277077)) (node (node (lf 127555698213028) (lf 15033171998) (lf 127555698213028) (lf 127555698213028)) (node (lf 1663115) (lf 16845553686) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 108862791794726) (lf 139104127639757) (lf 139104127639757)) (lf 3293515)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 11677630510) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062970472097415308) (lf 1130504672680280102) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856897071) (lf 16375513136) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 42334217674757) (lf 918841536568459288) (lf 42334217674757) (lf 42334217674757)) (node (lf 134702322573461) (lf 1135001672419213342) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972287513) (lf 1071965573368102982) (lf 48933972287513) (lf 48933972287513)) (node (lf 138554908754148) (lf 9003056061838852423768) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 810731505810817156) (lf 109956800512067) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564861) (lf 963870381587300406) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 972878680487821320) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9335178535360133824700)) (node (node (lf 4362280977) (lf 94568200896536) (lf 4362280977) (lf 4362280977)) (node (lf 8412634141899923931268) (lf 1130511268005314572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 118757188632596) (lf 15638257863) (lf 15638257863)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 26941189316623) (lf 12214337590) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309182611) (lf 140754334040102) (lf 16309182611) (lf 16309182611)) (node (lf 16175194287) (lf 134152767569976) (lf 16175194287) (lf 16175194287))) (node (node (lf 25840603750411) (lf 548928) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508519) (lf 139646432968734) (lf 65424767508519) (lf 65424767508519)) (node (lf 761883) (lf 16375832692) (lf 761883) (lf 761883)) (lf 135805995245751)) (node (node (lf 118209782161559) (lf 1135024762163740739) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 131948912214080) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1062968266563715080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304359002337)) (node (node (lf 12148121765) (lf 1143997876691779608) (lf 12148121765) (lf 12148121765)) (node (lf 8486466154191170060422) (lf 882790748645785614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145189) (lf 107762206408726) (lf 16175145189) (lf 16175145189)) (lf 3408183))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622125) (lf 112163608428616) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151174) (lf 891813891691561016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657386792662171696) (lf 8560262135479863541828) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 26939175854089) (lf 15033983072) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617327796375) (lf 9371756731943835041836) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 1130538762373087342) (lf 1826971) (lf 1826971)) (lf 7852597337)) (node (node (lf 31337759301641) (lf 9664364560) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309039) (lf 9298240000213807661152) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 1153040261258608652) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 12282290311) (lf 7896107267041817853976) (lf 12282290311) (lf 12282290311)) (node (lf 128107668906183) (lf 891797948303196180) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722712141) (lf 108862657576996) (lf 62129722712141) (lf 62129722712141)) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 10939924496) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282405043) (lf 17046683732) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 1062957274601717828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 130856380121176) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 138551552344094) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 819754092523339828) (lf 3825655833) (lf 3825655833)) (node (lf 16980353229) (lf 747680004065902600) (lf 16980353229) (lf 16980353229)) (lf 2056427)) (node (node (lf 101165338640532) (lf 7527055287578597376016) (lf 101165338640532) (lf 101165338640532)) (node (lf 614467) (lf 130852286480392) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 82473304375316) (lf 16443547845) (lf 16443547845)) (lf 3359007)) (node (node (lf 3154485291) (lf 95669054717996) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 1130537656955863062) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 130853024677926) (lf 132507057823917) (lf 132507057823917)) (lf 3490125)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 138550143057966) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966907023) (lf 1130512369261789222) (lf 14966907023) (lf 14966907023)) (node (lf 110621361578709332567834670) (lf 1099008059235991600) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 112709673787531) (lf 286750) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025301) (lf 1144009971319816222) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509769) (lf 1107994370387132486) (lf 123709622509769) (lf 123709622509769)) (node (lf 138554908639412) (lf 1153055659521900632) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 17044108140563) (lf 1144024269602144328) (lf 17044108140563) (lf 17044108140563)) (node (lf 2056381) (lf 7896107283534492270646) (lf 2056381) (lf 2056381)) (node (lf 123709958095064) (lf 972885277557686280) (lf 123709958095064) (lf 123709958095064)) (lf 14093884496544902398014)) (node (node (lf 1297071879068254224) (lf 10201071640) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 56630687899719) (lf 972862741059141644) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 134150351650836) (lf 16040911015) (lf 16040911015)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 123157516910646) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610133) (lf 138001863180336) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718439) (lf 9003056044246666379320) (lf 17114718439) (lf 17114718439))) (node (node (lf 96216999387275) (lf 13423370312) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855654) (lf 117653516222494) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778267) (lf 2097307) (lf 778267) (lf 778267)) (lf 135805189939383)) (node (node (lf 963853893275631750) (lf 1144052852273938499) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 1135030259721961536) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 1108013059601661960) (lf 1876163) (lf 1876163)) (lf 141304291885296)) (node (node (lf 15369412773) (lf 774702704428941336) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 16845488142) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 118757322850326) (lf 1925227) (lf 1925227)) (lf 3277113))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (node (lf 62125695688721) (lf 131954818023496) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415315) (lf 1130531062167699512) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419363565) (lf 1153055658179723332) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3288473613) (lf 16912769148) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 1080958476085624876) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056395) (lf 140754334679156) (lf 2056395) (lf 2056395)) (lf 1693418338862825560)) (node (node (lf 3825410069) (lf 138548129792016) (lf 3825410069) (lf 3825410069)) (node (lf 8523341871) (lf 90170355646472) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 9529851918) (lf 7315693637) (lf 7315693637)) (lf 3260681)) (node (node (lf 8486322024707295297670) (lf 11677319198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127557845983430) (lf 747682760361295894) (lf 127557845983430) (lf 127557845983430)) (node (lf 68727060930605) (lf 130852890460196) (lf 68727060930605) (lf 68727060930605)) (lf 3342661))) (node (node (node (lf 9740205143286557491204) (lf 900827137522073616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308953267) (lf 139652339056726) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 1098986071620747332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 129757942218856) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 918828892922937388) (lf 14161436819) (lf 14161436819)) (node (lf 4362543129) (lf 918833285130879028) (lf 4362543129) (lf 4362543129)) (node (lf 6510338079) (lf 972859988789870600) (lf 6510338079) (lf 6510338079)) (lf 14020088513050675216444)) (node (node (lf 118759605084308) (lf 8264961079325340647440) (lf 118759605084308) (lf 118759605084308)) (node (lf 1663171) (lf 138005219033096) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 9002749779680795328532) (lf 7449944167) (lf 7449944167)) (lf 3244321)) (node (node (lf 15772000427) (lf 109962706092076) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 882795697320525860) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590605) (lf 9003074048749571244070) (lf 139104127590605) (lf 139104127590605)) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p29417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b46eb85911a0e0f0c0328d5b009e05a406a8f908013119423084e2800f01ac6e7806d1bae16440328d5b0002001c0048237039a1e5c3e487e9074e1134227814105aa378a7fec0351baa0f646ec83b90a6a3fee0b480808a6b03846e845318a6a14c47fcc23903993fde3038ff58a921a5a7f9c3730ac610ec1c5447f9ba2341c1dc83d507b2375c6ec805702da11fc6ef858901c23e427f8c7c90fd2390a23fcd071bb205b402b837b1ba206a41258d5b01ae02043b187c90fd2341c02b8375074637642278de308fe19dc7f7c6db1bc111fe361863b0aa111f623e84d108fd3fb633b85770aa13fae21e838a9fd312bc1d584a89d8f0dec7634fd385763f4a7f3c033005e35124ebc15908a2275a7f2c58d08aa0e9a7f1c82d00fe0bae408876085d30ba419082ea80b301640c381289fc3016404280129fa7068c7e94fdf90961daa7eec54d0a8a3f6e23483b69fb3006400a813c9faf005409f4fd5834607347bf807e9fa7161402f81ce855f04ac3c9883b0ee90aae157831905553f4628683ab08ed3f3e283851e9f9b14242914f118a2218cc395469f86ce3c420a2c4cd098e0d943974141828a00840a0469b87d2109a307c69f0a7a1a6a305c60f0a76182a7e5c4f50e76148a7e4c8610f3b21143ce4fc78d161a3c59c4fc583ee091a7e1c57b038d3f0604480a89f7f0d8c1714fbd8a9e00aa7ddc0f5027d3ee629c853b0c8d3af612386eb1d793ede3e4882e9f6b1d2c41441b3834200dc10a81b29f6703d408b4fb181120332056c08901593ebe37986f10e811b2633b869c8d8b1b142a286c89f5b384c70a864b1c213eae1bd857308160e6a7d4c1a91f4f168c0ef4fa589e63d2a7d0c4c71f413e8e284851f1f43132c212452786f613cc1cd45258a4e131c2924f9f90e61f1e18a87d70f8d1ee642887b89f3b166c39186c29f370dec2bb839a9e8b1b0c36082e108f106660cc8f449f333e640cb819113293e664cf818b13c93e5e04480aa9f2b06140554f93835607f40154f919c863dc40404f7580ae3dd27c7c2b7039d3e3606280e89f171d643a5c74b0fc2390a74ec5911c870dd41d2439386f60e4a71ece430db21b5c71e4e439c861b7474e4f8986ea018c1d34f8781b635327c2c1a90b3e15427c1c1a302a20aec03c8f81839e3dfe761875892fb03f4230843892f73dfc4be868912f53dfe345868f13193df603e87838f063dee42b875a8f4f212c3d34f798b5e073476188289eef21543d14f6f9eca3dbc03e4f7586ea0e947b9c07d1ee31f847b7c8550eb1219e43388690ff13db63658cbc9ed7110c7b4c85f0ffb21443fe4f678aa21bd433e84e29ecb0dd40d1878d0fc2073c35783a69ec70f642de4f6180920e6233dc67b0d2d3d7e17b82ff16293d761a88370909f217c37187538ea6213a7adc37307110e861ba83a09eb321543f04f57899e13842074f55834206ca4d0ca4713ce06344d046fd8dd21bf27a9c0db01c2351a6b9c15d02a2059c6b946fb8dd21bea5aec48109552d6e7a88b5d02962d6a7a8c15d02a22f327a7c5930b793d362b886969e97142428f40b381ea044a057c0af002e02ca38dc6f30a1e1af439744b58dd61aa438d44018686178c38043fd87fa12d4200449189ce124428b4eb989e2177475c4f49900a1dea7a3c9ab031627c20ccc199032626527a2c9a9032e293a38ac4f70e29046e37887130e2a19dc2b88550822b045400c811a9e8701241ca4f419d66204a79fc3670e653cf62b683929e77156c0d94f3986ca1cb279bc467076d3cd613f83349e6709dc1724f31804e04fa797c0f502851cce37987328f7f20ec3df4f2d86f6069c025802a9e5715cc20383929e5315cc203839a978b07ec113483990aa20e25e1cbc51786138a793c57b00960e5a3eec8110fb93c9642b87829e4719dc3634f2181ee0cd23c5c0f5008e0a8c08b47518ea21e2a047c185011d3c7e2798f1d87d2103a78ac1b900551dde78a87769e3706a40ef4f1981f604f278bc0f502793c5643488129e2707ec1294f118de6144432287309e1f06a42d281de8ecf212c3b3476f90761dba41bc84b106d3c3627a8a6a9e1719dc34b47b389e6103a3abc7570f653c2627a83471e0f1bc438a4f0590ae1f6a401c86910051e6e42e879a9e07200c4348858900f207440348058ea62012780c807103a1eea77fc7dd10221e22396c6f30e593bf63ed885710553bee34583410dfd3be62e386069087210c32b47ad90ce21a43d64ef783f6093a77ac5950b793bce2b586990a8a16f2778c5390d853bbe2cd86c29087219c434883e8eab1d544214eed9d662162775c1ab035a0cd2774c1fb04593b9e1a78eca9dcb3b441b84ee3836e0d1411347af90ba1eba770c37f0702138a76fc487085e111a76ec42f08b13ade75b865a9db7177c10d4ed984ee3b5276bc33d14c13b560fd834506693b4e37482fb0d160dc437e8ed190b61f32767c43909c53b364d0819712a53b2e13882c09d930c1c0be4ec78aee0e62762c7811d8721543c64ec190e60dc43eac7570fa920863a588210a6d3af675e87209d7f091c75ec86f0f4321143d0479f90d21e7a75dc0f500553ae632b87011d6f210442dc85d10b53ad643487768efb20743be4eb390d2219a758c86710d21f2a6a8cd4f1a8e19346a843eb87d61032757c5d3065e138a756c3ed0849) (q (ReplayFast.packedGroup 6 0x35f23e0c7e31d3914c601380b0801f376c00787c10a62378c80b8dd303ca373c0d180550b1e40c6423876110221e547bd4f8f8b1e3e3a80bd0171bb214c4817c6d51bc502060408001010514c680b8dd90b2e15a48188dcf00aa211c3ad87630ec2215c3e488110fb620f43ca902f1ba600446ea83d50b7a192432e8ddf1ba2162c29882390c4140d61ea85bca063409c80b8dd9205f15a436d8de50e12378280fc373006a0e2a80bc59707ae15a4808501382de3cba3e0cddb0f82003a808c47f0b793fd604880ea9d9f0dec80f47c19bae015c3e08dd303ca373c0d185911fea40740e682b1200e40847fd85951bca198c8088ecea00f16447ba4ff580ae0dd43cb878d0f9221543f48759074e020403e848f180f40846ec47c180ae401c6ec902100fa1d8c3e487e91eca015c8038dd9204201f43b088110f521f043b187c90fd21d6c42b87db06ea15a40d48599180e0ac417a81df04663744133826b041219247b18dd507120fcc30485490b8e377c2c483a71bca1abc80b8de2980f166481083750ad211fc7b18dd507120fcc6038de30d9e37846f287051f673fd43024c078b3211fc6e8902106ea3ecc603814902ae058c6d68d7d08d63cba603c3750ad23d8c6ea8c0707153ece81085690b323d8c6ea838b1ba20b846d68157180f37943848de10d1e0c02384c6770e0a1a5a23fc6631bc908ee36382e11b59003e6ed8ddd08fe404c6ec800f1b9e015411d8dd30e12211a30ec61d0472377a384c76110221e543ad88570fb61c2460383d51baa0dcc01a838b07123fcc21e801107ee37846be8de31a8a0a7c15d80411b5a05bc7d94c0780aa068c2cb8c071bc6163c7bdc1cd0c3a3b3e6ef82391ba1301e02a81a3002237542b685bd1ba237943308ddf0b163fe2311c6490e3218cc6ef85c10472188a008c3730021211e1be807d0e4b00b401a8dd507aa15b41cc470980aa068c3b088110f2a1b260e781cb0b1618746ef4011806a0e2c7f9843d0022378414f8d7c8c3b10846ad82371ba108ee8098dd900aa05b4040875b10ae1f6c3b088110f2a015436a86db1bca378c6f086770ad608ec15882b50b7e11d46d6423b8346165c0e7858b1bbe198439185bd07561b02007d02703523774007823b1e1d174606380e88b7f165c1be83b70d8e0f5433b8dd501da378211dcddd202637642cb837d18121b5436d8de51bc637842b586771f3a154410183ed0ba504b621080e881e73dec3ed40ed806a3fca008c0351fe637842b586c8801f0ac48098dd902da06a42cb837d0daa1b6c6f28de31bc20b8416c82dd0ad619dc6d6855100a63744040875b0ec61d6442b87c910aa208c3ed883d0ee2003c29980110256113481883b7006a40ba008c6771812301407680ef1afa40dc008846d08e6138c2e8833505421c2434c40118cee0df4360872507da3b3a007c5bf1bc6378433b856b1bca165c6048c05206a11342368473025a04ac00780f301e240dc27185cd1bbe00443268c070a6e19d4423885d10d6188430e823b0a0a1c7a81bc7070d2d40d636087190e46377c819c64d0c3940c62cb837d089a121c1db838b205f0f546ea50138b2e0df41eb83b708d2119c6d68de300a6408c3ad87630ec21d6442b87c910222154411883d0f2a1dc48098dcf205b068c2c782bb039d404e2cb837d07ae0edc2338de308d236b480982b9204d404e2cb837d07ae0edc2338de308d236b42269013204f07946e9501380a6055c367812b1bc23794008800f0ad616f432486611bbe17042c3861d0d4614da23fcddd1bb6375c8098ddb00ae408403e876110221e5423f82b1203a373c2cc87630f921fa41ba90271b5a3f946f1902d0b12377c6f287230cc207441ba86470a920e8c22686c0a05b376c815d0211ee90c061b78300a03f012480f502780ae408403e876110221e5423f82b1203a373c3b187c9107a40946f1858d1ee940760d18591039d11fe02b902100fa1d8c3e4883d0fd20dd423f8dad1fca378c8138f6488ff1d8440887a90ec61f2441e875b10ae1f6c411875910aa11fc6e9900d20393d9674e8dce88ff0dd48158de30b1a3d943678dcf1bc215ac6e8836f0b3206a46e881df046609ac13386490bc216f423f83891ba940ae1ba8595204a11ac6e786c50d8e068c2c886710a6e17046ef90298e463792813c59903520dd40ef82331ba2379481385891bbe1c8c362844d0745409e1ba83a7089a1b1438c87231bbe1704326861ea04b16640d482e108d6077c36282330e3237446f287231bbe170432685890c3d408e03e9021805a00d46ea837b0ada407e1ec83989f03068c0ab82b51f020202809cdd71bb2401c6e99013203b07946e750139bb2404c6eb501b8cc2379280cc2370399401e02b837502da1b5436d80811bca378c6f087630ec2165433b87c910221fa43ca90151b9e405c17090071b59405e1ba86c71f3a11346ef8589074d40561ba81a30b22073c1d382b1089a1b1a809c05702d2403a7fdcdd71bb2015c6f1844f0fc221543ac8ffaa0231c8c2c881a306ea3e743628549089a191c1d382330fce3ffc0e6500f810240363b1900b8f921fa474e50099bae37641ba900788a20e8a227c3750b1a113c1d350059e0a1f8a7f8cff10f2d400e00a8021053e045a800c0ef1af93ffe40887949f23134c20644658a92191a230c06b1b9e) (ReplayFast.packedGroup 6 0x341a04dc005001f0f0c68340079ba2376c6e98007001e378c04d844f8ad640f204dcddb1ba6001468383bf1baa026c0b18ecf1af9026e1bd8ddb000a0ee42cc8d07204216f41cc8f3d008a0fcc6a280dd00f21d6c42b87651bca198c6ee82130135067e43487c30629003e6ed8599000a0ee423582e10d8e14f42de8d0720420384007807900230524255400f8ec61f2441e902508e5001e6e88dad1bb616640d48dd3000a0ee468383bf2042055c6ea837b0ada3d8c32480e100f21d843ac881110aa1ea43b883991d9e01146a280070562077c119847f208a09a2003cdad1afa03bc6e98d0702ae00141dc812b089a05dc25540059bb6003c002819f00d2356c683806d1b5a01bc6e7804f1ba2113c6ec815901ae001c04082bb0eb61d846f1885710221f6c3ca84610a52162c0088ddf1baa406c05b444f9ba20f5c0d1859701ae08dc811876110221e5423081cb0b1e162c1588de31bbe119c36286c70c6614f42de419f80da01bc683804f00d2356c6e78dd31b5a055c15a80071ba102de2cb855c800f068c06b823701023dfc0e540059bb6003c0028d07016e373c6eb8591033e113c6e880651ab6013c06b84610f1a21543ac807d2042001c6ec49cd9bbe224e2e08ddc88c3068c80c444f9a0e36b40a880b71b5a375c6e785911a0e013c2278dd908a211823bfc5090a391d76070808088c30dd41d387e110aa1d64230444f9a0e4084027807f0ec61f243f4844e8a6b19dc360444f809e375c05b8f64833f05246eb8d07000a013c0cf806502e604d4099816f1ab637646be80d5006201ec3b187c90fd2113c11d8de31bbe40a4362419f9bae02dc6e785911a0e0dd40278dad033e376422883a70fc221543ac814908c314d4040419f8292408480640b783ca00166e98dd7009e341c0cf80b71bb200146e7875d1b5a11846ec475d88a21dfa002cd072092375c683819f016e37640358dad08a2019c6ad8dd302da1d7400280590eea20ec3af80808ebb375c683819f016e37640358dad1ba605b4027807b0ec61f243f49008816f374c02780b700d6373c8108167201902de8108dd3009e36b43ae80b71b9d1d760ab904c816f374c6d681572042013c00a802100ce356c06a807b022602da1d1c5690b8e197430440b78b320dd4027875b0ec61d6442b87c910aa1f6c3a687e90ee23f946f180b707b237541d1844d0eb90e8e3b187c90fd204a61ba83a2816f35f407780671ab616640278893139a004c33b81d703a61b1c4e3844d016e04a20cfcdd7009e067c03580651b9e341c6ad814901aa403a3bfc3752081067e0cf8dd68ebb35f43ae8de10ac611041c5475d8ad619dc34e86970d8e09dc1a382a4833f36b40a48d071ba60dd4027819f2092373c2c890470f2e1e343e488550fd21d641d3807f08a2301a0cfcdad1a0e374c027904b1b9e019c683814901021d74425877f1ba2356c6e9818706de067a826c07f1efe411a825c5911f0141062c89041208d41260338d5b01ae3742823c2b52039003e0078d06a017018c80e900b0f2d27366be8dd31bc20aac14589cca08b084c6ee504386f60e62820cf37074d3f7e1d3844d09551f9605d8fdf0fc940fe26c84d308ed40f63678de08f831f6c42b80630f813dde7bb878ca06f0c6c1265035a036377a818c8550ee1003e29a800ea057136423b470d86f60114386500da01a01fa813c3e908553e3e0d18f8ea023055c0b68dad1fb637627ffc5c10bc93ff614f81149ff703bc0954fdb8b2e0df47ed472586fa1c927edc3d71fb53dee1be856d008a0f541cc4f6f86ea0aec7f2901d1e6f3ffc3f3484786fa15a402283d50e1b102c1cb45bf88121014271455d8ada40d2297c37d0b2a0f5c79b423b8b12390a007cddb0476003a296c4f51e9511ce23f8ddc85bb3dc404042d980ae113a11dc52f0a5208ec16e82d91bc6154c296823b0aba40dc6ec42d98a5208ec29782d905bb373c02a903085b3409c2a9852d047615746ec816d010211fc3ad88570fb606a42a9852d047615746ec859706fa302460285bd07aa37542b18de10cee15442e385cb0e1a0b6478785bf0d8611cc1b387090e610b6616c82dd06691c362a9870d0d2d15762cb83d7202108ee2948dd7047616548158ffa8477375c11d855d1ff5188e2948f748477375c296855d1bb208ec6ea837b00ae154c311807d005a3f9c2058ffd072d188e2948f8a8477015c01a856300fa08ec6f0455d8a5240aa296c5530a5e14a46ee855d0abe37846ea837b0a5a165c1ea83b71ede37643118de3108e015481b8dce908f211c3b088110f2a40dc7bd8dcea06f079436a8dd28c47165c1bd83d5076e14342de8ddd1812301433b847508da36b402988470ec61d843e48811107a1e5480a8dcf039e0ac436186231ba1405633b837b03523fb41f6862909c640dc3354f6f889a0f541bd8ecf08d2119c1cc8f3d1afa36b46f1804507d2014c811814d01de104c3ac84f709e6215430784af0ee20c2409582b91ba514b62948dd700ae14b42cc85951b9e378c7fd90211edd14b602b8ddd0abe37542ae8de10aa640f46ec852d0ec61f243f4844f1bc608ee33b823a8a5b05a4040423b8a5a14a43b187610f9220443f48795074e405422684510476373a81ec37b07b20e6402280eb12a540ee42b88230a6d000e00180baa0730a7c34e501782ba))) (q (q (ReplayFast.packedGroup 6 0x1d6c3b188570f921f6c417883d07120fcc16e8de308ce041a16ec00307a637542ac83b90b0216bc36586490ca2193c6f28de11bba377c2b8825b8b8e1c1430241078352000c1698fa70d8a08cc32287191bbe15fc3278624817700141dc8d0700a6000c2d381f303da375c1ee83750b0602f47f283a71bc611342d182d30d8e3c8c362853d0cfa37842ab825b0006160c1ba80bd074e11341bd8c09180a05d402484a90736142c29384e3080a100c7f38ddd00fe194402cc7631f6e16ba002cd070006169c0f981ed000a0ac40838dd706fa01bc2d28f0f076e1434119844d08ce11746f1826b017635f401880ef05ba0f2c02c8dd487333edc3b140598006119c6f1858108ba1134286837d00a6302460280e100f21d8c3ac87c910aa20f43b880591ab6106c21084e31bbe3cac32788930c410b76029807f0eb22154070877100b2356c06386ab131502ee0018c09180a05d405d86ab13b509ae3228f3e820f014c00183750b060f1405e8fe5074e378c22685a31e461b146f08557020e096e6be803100fe1d8c3e48de5105e1c8c2d7864f1bbd041e0ba84aa817b000c1e287e110aa1d643ae40078ca216ba002c053000e35f401880ef000a375c1be806f0b4a0edc226812b0eea20ec3af842c800b001c6be80ef0062014c00183750b060f14002807f06120c1c3ad876315f2215c3e4876d0fd23f941d38de3089a168c79181070d1e3782003c175000a375c03785a506fa05d40018c09180a0edc286846708ba378c00380bb879637547a184af09e610a2003c1750006274418181d10d96274c4e38de11bca09744ec84af0e76183a002c05300060dd41e289d105a607446f189d3138e3f9412d82dc8007341c22780550346376c003859706fa00141dc80031b5a01b43b483b70e4a3f6c6f1850d08de37642c783c91baa15b47b08d7d1ba2059405e826b039a00367bf80788007000c2278ddb000e0df400283b90576378c0068dd9079237542b683991bb6001c0028003089e0aec6f1800d1bb20f246ea8dd10ada056402a81a30b2e0df41dc83b70e4a14342368f611afa03bc05e826b00f21d6c3b0885710221d343ca81cd0a66162c6ef84211ab63f8405d426b9bb615b4003837d000a0ee46048c050cf502f6227861d000d003600182b1089e01540d18ddb000e165c00283b90a5e119c03486c70d8a356c29e85bd0c9218cc6e880bd1bbe08dc2c581cc8007001c0028ddb1ba2000c2b68dd5079237640068dad03bf01b47ed400d9bb63744001856d1baa00d422780550346001c00680691ab6035c11b81cb0f1a21543ac815100f100360028ddb000615b46ea83c91bb2113c02a81a3000e14bc6f1858f03be073a001c44f00aa068c6ed80070b2e0df400283b9181230140018de30b1e073c3c688550eb200346ec83c91baa09ac6d6806d076e1c94286846f1ec235f40b280790cf7035c06e8d5b1a8a106c02284e308120e5a135c0050792375422781a300aa163c0e7879310761dd4003837d0772114c0ac826a883f107c271400d889e068c02a80031bc6163c0e7878d10aa1d643c78857104600141dc8ddb000e165c2de800d204219ec03680691b5a356c06b8079029205346be900308fe37846ea86730ac60dcc41a467b889e068c02a80031bc6163c0e78ddb000e3f6c6d681df82a2376c810878d10aa1d6422780550859000e00283b91bb6001c2cb85bd0c92113c02a81a30ed236b40ef8dd9079205646ea867b00d2356c11b81cb0f1a1e443c98855109620ec3ac876b0eea000a33dc0050772001c6ed85970ed236b422781a30cf61dd441d87930d91077e22780550346001c6ed852f017a01a40ef81ca8ed30df40368475076d000e00283c91baa113c02a800702b219ec0348d5b01ae08dc00180788cf7376c003859706fa00141dc83b7089a09ae0958f61200102f63c8884b0ed61e3442a87a30eb2113c02a8ddb000e14bc81080691ab6035c11b826b00f2063405e444f9bb6373c0f2800c83bf08dc6ad400d801a07a205dcf7b1a8900366e98d07001a341c6ec902f1bb2001c1be8ddb000a0f246ea83b9180a30242cb806f076e143405b846d1fde15b40d490151fda17ac79e400d9ba2376c003806f1ba614bc6f1844f000a0ee46ed80070b2e16f46e9806f1fb636b4029852f1bc60ae4392901106fa0edc22681df1ab6035c03c875910aa1da43b8812b001a02ec11e903483bf00141dc8ddb000e165c6e9806f1fb614bc6f1837d076e11742868c09180a106c21084e3207a06a433d81df1e7e379428d87070e8119ee6f2851b0e0e19ec17383650e81001e0038d06906b14dc6f286610cc62732003c007000a375c1df8dd51bb60ee42b68025073300541cc455d90ae20d2216c0e100f110a61f484e2801f10a4269842c800f375c00280070aba003c6ec4ecf90aa1da2603c2130abe0fdc7ff455d9ba200146ed8d0700ae0efc8108dd508fe35f42ae857d0b32164c6e78ddf034608e40e6878d10aa1d64070815d00f10abe02b814d01de0aba2aecd071ba203846e88d071bb600141dc83bf1baa15b40f28dcf0b22068c2de847f1afa408402b815d0ab91f0e7bb8268855f0aec22a82af2039157603c876110221e540e682392069001e0038dd688ff15b4767447386f601141cc409b8e72142c291400783d2026c6ec800700ae) (ReplayFast.packedGroup 6 0x173c1034fdf806a01fa7eec0f908713f6e2ad857f0c9e3cec01b40d1805e01440684fd588d20f4c42b405980b201f27e1c57b0096410a7dbc46308ba138a084c10903693e9e0b680809f17159c797458b87e620d220fc41b083d12a62c584a89eef0a247bb4f838ad616f27bdc3f31ef3159c7ad4f778aca06d2788c27705cd042678881089edf01146d64f6580fa3dfc0e64efd9eb63bf42d74037806e083c7aa4f63807a0a1c0da4f6184ee0d8c1734f45898e11ea7a1c0a508213cf609881009e773c9441585ae8fbf00fc2b38f2f050e1f7c3a881b49e6f018c2c884a89e5f10f41c54f2b87723ca26ecc5931bb13ca62b38f551dfe0e2a08fc11f00253c9e28690269e47143423b4f118ede1e1a20bc7b70581104620884cb082d3c3e2c8806304722762786c24b0b3e3c6a3f2c4370cfe04022e5c21f0b963ae202ec05d047608f43f24efb84ee0a92101c2030aa1134626884d908553b9e26b84e1084d3b6e1ce800e9db3150c3024eb98116081a757c36506693a7627a870e9bcb15cc1cd4de38cfa041a425cf5910953786279840c9bbf158c1c54ddd8ada0e5a6edc4d30a45376633085bc8a6b165429a4dd7835200aa6eac27d0201374e80283a69ba3134c28f4dcf8ae61d826d6c56d2085300e6008c0309c512b628484ac889f016c2274d7d8b0a07326adc5590b5d35162ce83b69a0f3cdc4c54c0980ba276a4ecc9d91095301e2b98396980b13cc29149db9096164411b89d98fd21db40e649d79e9614243f048698a121a6a42ec5690b79215e2d283b690ab165c1db47759e9614243ba48518b463d12424c0531f05211602a8fd490671ba475c475f8b0a1d7a003c555000d14ae2cd852a90631bdc757482786863b6a412c051089d20763268c0690370154230481180c63dba407c1a11e7510063748400896b140425a480d8ada3d8a381c6e90e0506c60d081b0836b06840da438d86e60e32405c2f11dcd06260c081888397068c0e543a786ea0e9a0e6c1a303991c76375871c8e3f1bac38f47d78dd23bea37fc6e90dfd0ea61ba83a88e031ba438047218dd61c8230fc3c70c3d1ef63eb87bc8f5720743d547f7903a206a3e4c81d0fed1d3e3e4874e8ec71f243b143e790220f9a3f3c8110fcd1fd642287f48fdb21143f647b190a21ec2404c85d10111d2642e8748862b217418a47f390ba1fca2e2c8690b891f1643487c48f6b21a43da427590ae09d23b2c8570ec9004e42a80128ceb212433a45c590621712404c8330b8914de41385368fdf209429b44c5901a13123e2c80909891eae40784c48e93202c26243e78fde0f9a18ac7c5062909d63d5827480271d24009474f8e9e004a4e6c7050ae23fda11dc05d0475271e0368fdc9317018c80e42d987860b624bec1a71f8506ce2b081b287030e044be48938de63c42425c0631d391c563788714907b0dec7a1483b86f63ca241ac37b1e7920be2798f0c8203060c08046818dea1a02103c1ab040d1cae379872a8e5f1bcc39747318de61cc20e3c1a7038d0e561bd839487370dec1cd45d38dee174a389c6f10e251c4637887108e1f1bc438743b786fa0eda21cc38108711c5e3788716872f0dec1cb426b8a2209aa3b4c5a10ed11c6e1b2871a904701bc78747fb86f63c9a14bc32906460b92118c297066908ae115831b04611f86265842a8fb718dc33447a3844a0cd230fc03d0c3d1e5e06380e68f27171c302478d898e1dd626584268e1b15cc386477186c63b623b6c7c90f2d1dae16383348ec30fa420941078b36041a3afc1a30472193c7bc475d8b8e3ab23a6c5831fe11c962c18fb48e13136424046c987d21092312c4690955188642e87fa8c3f0dcc2ac8fea8c3b03e4271452b88ca1b021c5c3730715073e0d181ce8713160c7c541078e461b02068c0d100f902f603581a905c23e9a001c0031ba1020e2b88708800b160c72140038c3a341c0028083089a02f46eb80030b4e07b40838dad08ea1884001410780060f340ac875d0006188422680bd1bae01bc00183cd0ec61f240838f0f046620f441785a500061b5c6f08de50cee3e743618ddf0e3215fc327861f0a5616ba083c107000502f600183cd06ea160c02b83a702d202f2083c2d30c41020e30e83890006341c00283cd0b4e07b403786251b5a0b4408387c90ec6404c6be803102ca0384041467b8062059403f4107820e000a312c06f00060f340ac875d0ec61f24083c1070c431b446f14107907a041a064c0c900550e260018d07000a120c2d38dd707be18740f680570006160c1ba83cd0c4235f40b283888c43000c1e6862113ae36b403582d11e5d188602b80030b060dd41e6814902de02f46d68451074d187600180050dba374a254c1a31ff1113e2c28460885b15642bf864f0b5d00160028dd8874b037403e42dd8cee15dc81c40058006169c0f981ed000a36b40b982d105ba11a40a042dd8006169c0f980051b5a05cc0f68d071bae0b741ee83a502ba35f402480b2874b015c00183c50b060dd41c4c0bd07490b7602b8003078a160c1ba82d102e601ac16e8389089a0e9c3f088550eb205746be80e100fa00b4059438982e6050c07a901685bb015c00183c50b060dd40b980bd1fbd00166838151000902ee070807c800b341c02980030b4e07cc0f68005077202ec03783d31baa0dcc2ac803500fe)) (q (ReplayFast.packedGroup 6 0x3ffe1848ffea1cf0dc487387cca20b13d484350838a060d4c841510389ea42f27ffc3071ffe279a86ac5df1da5414634585e321aa3b4c42c885f033e1ec48654fff85de426c07480b5148e289c51c82711ffe41443bd8a5714b63f3e2798fcea20313ac3eb4b498d162d2287fd00901d143f621a8100a1f714341d9869aa1f31da442b82e4a17342e442f50f78c3243ca87ac13705cd43ce1b085050e4143c613882bca1df169c0f844658a8a1192876c4f10e013e7e37586ab04e23e7c38f50eb8cfa10e278bc2d100d63c5a830c25920c143a643590e790b643968258a58a1c71b8c820871ea1c313cc7e644bb89e6026a1ffc3ff0976145a86fc6190e39437613882f3051d436e27384930a2d436627a8fcca1af07dc12c821aa1ab178c2788702a1a713c420050d19d8e433e1f4840ca19b0c1c0f450cb8626082c14750c98c6e031c21550c7861205fa862c11d02ed430e24386890dc54306217848708b142fe2838522a17b1cec7e6508386e21f2c7599082a177142c39950b98ffa111a1f7c11d08b1023e1f7808ea16f076c7df50b58d6a1aec2f6c5f70bda1542859c501210542c61aa871ea15f1a2c84948bb9176279a856d02308b1427630c8832a13306dc13c82a4a11f13f481448bb9176291a845c42f090e1aa422388670e3d421e28587370a4541fe1a2907ea0fb0d248434ed789e6147a4a9c0a112a5380e0fd80c70c8a0d9c12948bba116268445d90811c06296434490989c071a0c1a984830942296c52c8503085e1a3c3448a2714c20d1427a87130e6e298c354871f10da201422c8127147209dc83848bba10226841a9908b211e289c1a288bb0906128452d8a59085e380c1b6836f1dae41f452f4ed7a10e298427786ff10be1d4c37186a10d5e1aa451c8a630a161ce40a285229c070d14701908714c23b5c27786ff10be21943fe87d5088e0dc408182f5147241fe13b81b70549380e1a28e0305ea28e413b907ea11b16642de4b478c321c824a9c09d005522ee84589a1210206444a9908f144e22ec5a38353211941f60db825d03e607a450a859903f616f42b482289c0741f4701508d8a123d2c26484e509ea298476b86ff10b2219475987d506e2427484a8a630e3e40a435086a9211a28e284ed09d14bd2d1e1a9850514c642547a58a5f09ea2d1c84ec25d0ba2285245dc1911176254a047c0c1011d22fe0db81e8917722ec45f82f5147209dc0bf817d0222043c099909d00560274771508fa11e2962855c4d3082542a6292851f0a161cfa847c19112a642044d0908b2152423c1a490aaa11f0bec7ff8a3906a60bec19c909714ae13b48559087211e297c85687cf142a09741b84fff84e23ffa856c1fb06c607440f481f1049e06ec7a7508f8942296c21784830ffa1d4c223908f0dc6040c2d386a10d5e1aa40bb81f11472298c16d850b0e6e1cba855c2fb0506183c71b50a9850606444a989a1211605fc0be80f51fde03aa853c573208542963d58862a1473b9437f509d86463e4c09981d705c5422e84089a1211642741388309144d42862829028a13f120c2508a5b14b21abc344902589de1b8c81286fea13b0c2484e506386e23b443804b478a4a297c5308ed70e7e0dc428587cd0a3e216c2799063168d4276523908b05de426c513909714ae41467ff8359213a297c84a852514c61cec28286ab14c21c7c2789050a13b3ffc19c83590a5a298434584f10fae177483d88591da6040c3da825d02f2285408e82c10d421aac1358a629fff0d6424184a114b6296428181270d5e10bc7ff509b948e06444a950998a5a2982810d02107f1425e05280eaa12b1ce429245218a161cdc290509384e241ee1a0907a8ef70d6428181270d5e062416087b90ef5421e27a9086a1231aac38f90410dc1423e24186e70d1e2962846ca5b026e11ea845c9a1060e28e2844c7d510a5421e39d905ea10b1cec29250838d521c7a840ca47032a297283fd07120fb06dc0f981e90b323e0a83dc2910f6241e642f86fea0ef3adc37d5075836e41c4839c705045141c60db82a6a0df1a3c371506d836e08a25a4c68f169141ae09b84a108f641a62648f4aa0cf3744209506589423d2a831c68914b1418630c88429a1314f46844b478dfa1bfc2ee84ef168d417e2fd8f06a0bb218c82dc7f70a2d41660c480b501d1415e27787d6a0ab0a7c307484390861c82829cb7b02a22fda828c86b10b61f5a827c2ad209b0ca4114504b89de1a2437f50498bc62a1a823ceed0dfd411637190418ea621b281ec7c910e140e63fe8442a06b10bc22b502f8d621c7a814c35b0d561c7a812c75310bd408e4038870a0431f24431501d8d123a6a6d7c22703fe1812684c5490c0933ee0e8824c99ef36bc67d806300c233da67dcdaf1a12017c67d4daf80a6015402b8daea037159c01b501980a2035c03c501782c63d8c3c180809d77019475d50158b220732809c0410161404601b80dd1ef9403e29481cca01b173c19a500980ce3c32802c03301ba3df47f2500381b60202797c04301d5377e2208dde851700c41e48f2e821b1104145810ca0030a1c0d84fff85823c0678084589ff31e541dc82eb00f93fde2b2828d00f21e0c0da4ff1841203a40574fef808204627f6c4091fd701141ca4fe58ab600da7f0c57b00960e6a02cc583078a00cc2ad80588b9f) (ReplayFast.packedGroup 6 0x84c18e832f045a060c0c280031e5a133c2708415223e28022aec0f300f906ce5b681b3046600e4016855d170a000c2b08f550f0a1e9c30d82690c9a32ca2aec32f064a06cc1278039063a08b42708183099e061479684150aba186e06e8b9a8abb011c0c281831e5a08cc016861b0eca19345cd821304d21e943d4855d05d6207403c8bd3029205340b18be718a622b61688fd88ecb2e9463d821307ee06f40e881e115a22b641798c608c3706140c18f2d00162e6c659864d042609a43d28765223e02622f2c1830292058c0a68bfd17ba0b4409e41b3915a06cc0014399873201f20d9cb6d0c3622b465985c1170a19342b081b30f0a20dc2f287a701ba09a411c8c21223e2e1401c801b003a0c74197822d09c2135c0248425104628242d28bd9099e135c27084dd10620c74192832b0cd207942b685bb10aa316c1528551050e058c35b90f51375186e18e832f045a00e44568cb3170a133c26b84e109ba20c40168b8b16b215847aa87811d86186c5c688c580aa12a230dc5c10c9a2e2c2b0802d1eaa1e1441b85e51e4a20ac3c09031118a2e842cc81e51e36447c5c88b8b0342006c00e831d065601242b68b87054a1544143867111fa2b2c41085870c362eac35a8ad6918b15fc2d783b907960f141e68b9517322e7c0248fd510ae208c5c38b89089a0ac4029814d1ff522b626784e1030a060c7968415063a0cbc1168b9b115a06140c18f2d18e522b610983f7140100e618e832f045a13840c18325099e061447f88fb034e06bc79688c5005610541be8bc30072084c88e8ba5172a2e645c6911b049e193411c8ba1121e16ec5ac83bf121900e61be832f064a2e8c6678c77192a00e41278c2b047222b201cc5890072078c5ba8cc701ba0efc02b807d0c9e0e646ad4bc3863a0cbc11688fb030a060c0d388a9005523ee47f831d065e08b40c18325030a311447d824f035200ac5c288a891f72e1447d84e10306135c0c28cb3084a08e41be8dd718412e165c290e917452e1610782131815276e4ed823d046e30b24edc4e109ae133c26e8bb304722f0a47fc8ff188923165c78c4d09c2060c2678185034e3cb40158415187a0fdc46248ff863a0cbc11684e103060c942678185224232bc896824d224e069c796802b082a0df447f8b8d170a2e545cc805b13b60efc5ac48ff842623fc47d5127864a0c74197822d224244b41268caf09c2060c2678185225e084c89388fb00560dec20a88ff91fe0fdc60c8237176d44be5c68b85171608dc10888faa24f32bc109831d065e08b4657912d2242150427084d7099e104c21388ff224e447a896ccaf063a0cbc116912109c2133c2098421030606145cd821311fe447c1bd8f2d1842323401580030b22018c2a081b3072e1e043a5c3b90e9544ae2dd83dca2533dfc03e48ff8306061447f89010055447e88f8b9aa24f1384267912308260e5a891c3d503d944860c18185035200ac1bd837d22422e8c63b8c950072448c60581e316ea331c06e83cb224b160c7ba5123841e22a2890c4cf09c20dec20a912122393cee79d880ea243133c270837b082a08444808b9b06f6447a88ec37d06f644741098901223f0fdc639511d83062e545cc8b8b0abe07840f18b9116b22e8401a83cb00ae19442c185af105a0bac03f814902c6044c5c3511b974a2e8c2aa831d065e08b45c78183064a06145c6824f047223ec1088b8b034e3cb40158b9506fa2e6403183bd0ebd23ee0c1818511f623e401550e984222e2a0cec19d21d144660e89117860e07c288ac5eb0bea1542889c6f70b9a138a868c2a321a144461008252a21f0dec1bf840ca21b17cc2f48550a2171a4c34a8550a213151429c869ca20f13f427f8ab6a1f32544874c19313c9439e7258d29077e398a841c0c50766003a4d0c6e92105087610e89a0a10313bc34887031ed210bc2448446843b279c10e9080a1ab0cec130835321a94396288872ea1370cec12b909aa1a315e40e350bd83a607a212ac30703ae07a2128c2550646094284fc069076d1006274905d0801426e0fb821a9fff031c21348bb8bf2103210ecfff13ce22ec10e50878e723cfe31a8f3ea1074294380506f8d7a43d257cc2fb05ea2be252cc1d1052e093a52bc0b501c5285638f90411471087650a84f5043a42f452f4a3985f641ba10eca1509ea08748438a62843b426c52389ff06a6285413086490a5a29642508a5b085e140c24184f506761c6435490830e3e0bec17a886b10da289c51c879b100a1d4c13b834708b204740bb81111f9a295c84f82a7035e3fd410e509f8d06427c2d386de94af17542f0871721a2295a84fc693139a0a8c74681ef03b21b02835c6a921813cfe1b38730942b291c1a9909f142a298c2828f3f10b23acc38f86a10d52296c283906a9e7f291c53089ff0676439250aca4714c227fc19d90e514c21ba4523835310b2217c4318eb50ffa285417d8a2704ee296427786891e7e05fc0be8103026e3b7c52d4f3f86ca142c0c084830942296c281842f0f56111c1f1810302ee047409990f9031202d42134a1590ca1f5442f87530a16291c53089ff0676439c1b884a104c2095c52c8a5b14be285486186350d423cfa84fca4714c227fc19d835314720bd487490a114c6427c87350e9948e298419d90e8a1cf291c53089ff0676425452f826121cd)))) (q (q (q (ReplayFast.packedGroup 6 0x78c001490f843a0f5c27084cf12e6103c005881d065e0c745b28b71121e2e0436d8b7903c61c14113860a93772f6c0b68bd092e7311440e831d065e06140c18f2d044e2db430d8b9b09ae13841ea842b10ae06140c1837d035200ac0248f2d005a0c74195800317b2083c5688ca702ca2b2c0f282a518b60a1c4b989bb018e04dc4114ad183be2b2e5f680370eb63c9480081e518b525d633185bc921f198c5c0490d80fa3dfc254481d86fa24344ba890f103a32ca487c90d121e002a40ec32f030a138426b83250c2220724bac4e1065e135c19284cf030a103c4ba881d849e2074215400d80aa00342544975801615a41978183063a06142e3865d0c12089c0d38f1492c70154610490f8cba02da486c0ed195501765c68c2d183a01745d948ff805e00d45ca48fd8ad218242a185bc90f73b140e6461f806600bc5c542d9808e434208fc0571ee60b62076cb6d063a0cbc0c2818301da214479682270c3e0ee462283cd078a186c6538b9b1fce000c64681a1041e3f942108d450f021e240728bbd08d20bac43d8963010a01445f6811f2031187e0768183030a187c796885196da0f2c639461f81da311430f8b6c903b03ac066461f830606141e683cb078a186c6398ca717363f9c6598003191a0dec327820f1fca1e143c487a705d609a411c8c2103523f540158bed009200dc5ec40ed9736169c0c181850c3e3cb4076841587ba0872076c4e1099e06140c1861f1e5a103c0058575034e20741be802b01da171c20a40ed8c3e31145b6861b01da06140c18f2d194e23f4639461f988a2db430d80ed0c3e243c001885111fd20766228b6d0c92186c5cd802f103a2434892890f8b4e138426b84cf09ba300c8028fdb00aa01440298c97183a2eec5f58f0d05a207ca02ccc6f00b22ffa486c02f0c36060c0c28f2d121a4494637490d805e32342c1805707312076076881d194d23fe8028fdb00a2330c2108bc0903b31145b68b9b10a2000c2d3800b188a2db45cd881d0cda192430d837d030606140d38f2d0056011c47e8c7b17a615fc47f85af0aae31fc0058705030a060c796808319061b4c629829d0c1d23fe017882d05d6243247ec37d005e23fc41682eb11fa2436801803702921e945f648ff885a32ca40ec6490c3621441be802f030606142e3865f0b3a20743ad82eb1e0a20b460981a70aea3cb447e8551190e356c6ef8581196e19dc65d48fd830606140d3802b008e2f6240ec02f2006034403e814900a61e9440e48519fca40147ed878900a2014c175900302921e945f8881d88422eba1ccc3991ab5187e017912480b3015c02c443f89c2135c21240d380c61d7a02ec08501a60172076cc4500160cbc0c1831d030a03b421f8b5916d215cc796822716be3f6c5bb85c70dae2de45c087050cbe181a21fcc450016060c0c286dd0dae1b4421f8f2d103a187c5d38c65181e40147ed805500a2334c6188bc705a63c3240ecbab182240147ed805700a2335464f84211791187e0c281831e5a0dec0418bad182640147ed805511f910fe63f8c870106320a076c00b0dae1b440768b791702020c5be40ed8016311436886d70dba120c01a80ed087e1f647828ec31eb220ac216881d1ab623fc30f885100ae0e9c247807e90a3214464d48ff80aa073412f807c903b311400586dd01da10fc782882b085a1b4436b85831039214626b84dd192e327c6518c1d0e4619dc428481d8016187c40e40ed806a1b4436b85590eb60bac782882d071610b4243890d11fe160c2c2881d06fa03b432f8ce111fa3372076c559103a0df407648ff85d620b4216890d0eb23d646ad83a70c9223fc40e490d99aa33640418cd291ff16742e3837d05d620b421687591d861d6c782855901da209402a81cd046610843238bcb0e462f221d3c057074d187e5cd8cb301a210845de443f806a0e0c30f8ff311fe10fc5c848ff921e0374801807d029223fc02a8c311ffa2f3a47fc90f01ba01f402b900302b205240c18185035207844868bd7009a23fa487cb87174e0a7c08a814902de01fc0298b88921b3c5c08a829f17e923fe1be802a84b705b48018b9a81db00d40768f5b07e632dc2b888fd19aa096c67048fd8ae219dc0418cd9186a23ee2e38f84903b327c651808319351ea60c181128f4b060c234813e8ecf1c14197831d139a183c0e082268ecb060c0c2854d1f79162e2a1860c887f05a4801441583721822109c569036719742de409983060c94195813f028e05cc17240398f0601e2005cc45001632ba01bc053029a01e2005cb6d1736037410981b3063a0cbc116800b191a10840728948801713842678413001603741098039063a0cbc116803701d625d201bc05701ba447c655804b0ca20164001400b842606cc01c802d063a0cbc116832b0eca06bc2b0800b006e015c80883bf18e632dc02482ad17b20a344fc40378016164c06e8213063a0cbc11680371292039421080990cc2328a01bc561006e1e2417580d10f490266267831d0e2e158401b87890fba084c016832f045a326c04c84e1099e203420a8c6f07ee0e343448ae28133326c0d7831d065632441e48c6f00920ab45eb828d087e2b4a005c561006e1e143b380dd042600b42c58099001640441dc856b1bb232fa2c5c561005a447c2c583b907aa404402b8c8c8f4b2ef42108c8c8ecb) (ReplayFast.packedGroup 6 0x540058041005a016465784e109ae165c01b81c900e2077c1eb82130856186c0678cb31ea20032038c041008a31cc5ec80450ece0154021802d00e21d6c78280031f16329a038c67b194d006e00d801d0ad20c7426785c70cba15443238bb10c0a029c3034037984200dc02c80150016010c020804500e207940424399929a04144a0408598e62f640018c5b0fbe329a038c3d7043900de02c80150016010c0208045010a01c46108059002a002c0218041008a00b43b38bd90006077c0f2856717da316c01b87831ec501c66108bd900e201dc1dc8855089a1d9c001852f03be159c65d8bed01de079462d8f6305721e04818812a810b00541cc800a80b332bc042805907721c344288caa882b069c021802a80b3016465540d18ae6011405d4059810a32bc0c28059005a00d401982dd0162088c001405980b2021420a80d1170a0df42f240d1810a016420a837d01a217965af8399808a31ca068c059082a20940c1818501a23cb40018cb3188a30842ad85e481a330f460c839900aa30f45db80d700fa30f44ed80d0904b013c0378824882b016420a89bb009e20960348c45104a30824ddc41500b226ec5c2cc2100aa31142108825977a035c8948824937710542ac838300b231141cc89db1376014406880d700f903463ac82eb1d8620b46be80d093772ecc65985e580aa1d7a1ccc61b1966033c2bf864f184201541cc441580b202142f28b85019e0df45af8043195e26ec4158f051e4a10540578209101e000a5c2c421188a22b606b8bbc8bcb021402c837d16be01045ec805906fa2d7c0428041008615642f28caf115a1d6c7828f25082a26ec21080031fe2203a4ddccb3085a3112456c15d0101179600a882b105a3c1479282eb071601f40408053029217945e688ad0f4a26ea2f2c5e5121b04140da40d3844607b202cc085195e10fc6228059005a00d401980d3030a02c41118de517fd10561f98b8480b3016420a8fab195d02ee205839a80b332bc2e38015121a01641f980a301763c145c2cbad05b92436021801509c2135c26784dd0412028405d8f25101e300c0709124817724343ad80ba921b061402b805500a230745dd824b019901660218041008a02bc06780590eb601f4040805700aa014c0a48c6f17ae300460e8beb0ab2405c4568c5680b332bc792890d17a601645ff86490ab606d4304828d0ae231fa486cf251e0a32bc2ac838b224a2f5c6008ddf036a326c14181050ae2020434e860905d619dc324882d193e16046ad47a9841202c216ec40b18e5034e10e840b07b902160058ba300ce30840058ba300ce1ea40428b8b121a01940278acb0b0a2e1447f802f00622e3c5cc8b89171a2e945c380d31f02155c5c882dd174d2e162c2800b009e2b2c03e87591d8635f45c282391eea31025c2c58515963dd464b490d8016013c5658c4b174230a4664802f12191ea60058ba300ce02145658b8b0f52324c5d08c29005e401a3d4c0851716002c027801515962e143ca82eb00fa0204017803102921ea45c34b85810a2e2c5658b850b063dd40178b9a970b02145d18b8b170a32bc005806500ce30745f58fd3193e166c5ca8ca2970b002c0328067009e08cc5d58c93183a2e146be4bab8016013c5658bab174230a401785911ec92eae005804f15962eaa5c2c00b009e2b2c3ca82eb00fa02040178b8497572e6c610802f225235f25c6cba117122e345d583c510212f061ef821c97632ebc5ca811a975f135c192832b09ba1a04382872e975b15647ad4ba3810a3b9a5cac5c70e46197c3234b8b991a0f14655423b976208ec60640d1985230b42168c18810b002c00a8acb188a02141dc8caf1956429c4284085809e01bc009c06d00d22ef45f68b9b184203440178085046e004a068c08101a22e1202ec05d18292e160a88b88970315cc1c94b7d914a2de645c819511ad2dde0ce898496eb3e644a04541830606142a04b7181e619ea06dc3b900f901ee06d807a8213159414681088027004c3ac48498b1e21225b4c3cb04392d967628f548f831f047bc4b63877e08725afc183030a06a4037802a96b3159c01f8f7d1ea921ee43d8f548a6713842678185015e02a4022840c8247015403e40b980920462009c1a31d9e3b0c0e681cb017214cc091801295af15542d7439990a20e64639498595ae2612571cc45196612a46104ad98f3a1f4256bc947032a256a568c64d0f8708e43e184a895972b2c5c780db16c52b2e07080df16b1261687c89848a8314fc2a0802a92eb0df42124973820a4202311cbfb046e2ec230dc32f064a06140668421049d096e1de821c81db0e7421f400b96da096c646805712e6311430d8b9b01da32ac27084d7084a002c8038c2103c6188c001400b81da32ac00583b9103925ce0c181850c3e3cb447f490f861207a240ec5690cba3d3a311c6232021096e0768cab103a002c197831d0ad2096c2e3865d03c6089c30480b71ead096e40e81e5001615a440e85a504b60ee44ba8cbe8ecf329c1e48c7284b7002c12d8663197d096e622890f0c3625cc40e825b175a31ac3b3816701011d9e3ad8f25190e406c0f18c1284b7243c10e83d712e606140c1837d103a06a4015802d00162b2c5c88b95173e096c3ad8f051fe61d9c5d34acb921e08741eb8973103a31146398c5b194e096c3ad8f252036)) (q (ReplayFast.packedGroup 6 0xd945f8c63317ad2fb639a869e97d7044415247158bf21c525f3c38507f92f7e0d68ba297bb131c8554bdb8dee07fc19a4bd9a13e10aa5ebc5110e6108fe189823f057d032606580c897a7128c0be44998d1212648124bd185ea28fa5e7c1c11f2d2f361a285f7038608ba5e5c69705512f262dd89ba978f16ec5a34bc38af21a5a5dec35106a62a725ddc5c704512ede17a8aaa84070ca418d832f04052ece194831b054d2ec6087802a975709ec3404ae18bbe2b825d3c4f114cd2e961f685d2974709e40154b598d762d625d0c4d90849138626784e10a66104a5cfc04507c1080e775820306692e6e1a9834f15552bbe1a88aee973318cc2888365216a1cca5cac1b703d92e461cd83e095df0d3c5774b8f86ce3c4a5c6c27b06692e2e29e85390d8d276e4ed82ac97130cd477581ff0aa125d61bf8974970f01141cd4b85804e050a5bbc5110e552d7e2088ed4840f023410346418c8215425acc6b50aa12d1e0e881f0965b1e7484d4ae38bba3adc56bc5dd21d906fe0df81f29597184412249db865208ba14ac295045d2766314862f0aa126ee0db81f292fb1434215497383f608a2315c62b0c6215424b1c35f20c125061ad9090921700ec7fb45318a1214c2083c3bd020d23fe2c28ad6823f0f0c08f48ad867e432a086c03d0219215e1af8b468b1b0fa42c6448589f6121202cc059195521461b2906e90130d044b946ef868a41c2376c03f1e51118602d84608b8b1bbc2e246758dda19d213ac6ef101106960d2827487cf0ddc1f346238a0a188a30dc35b0c35211e28490268abb14242ae482589e61d8240ec51316ed1f7e01f8f788f83018c80a47a580da1e92290c4f50a411ea619e8ed28ecf38f436586d30da238ea0e6c57503991d961be8b5e8e5b01bc42b467b809625f2311c3610e3d187e0e88fbe8c37140481745e58a160d94397446d8b4211b41db458d9b9e103a2aec4f30a39153e1918317045114c621584cb0a3914a612e8f5c890b121476e445186c633ea21fc3550c3209744214415896612c41aa86a9215a1c7a208c329063241b2203c345209a0a9a1d3c33d20950b760338fa8858b3f0c20842c38c061c5211dc4931659084e1b386350e5907360218223038d06ce201840709c5041e01a85590b06041c03f875b0eb23c147ac838b090e0e9a083c583006a156424c848f1ba60e2a076c2c506220b0a05dc0410a623fba054c0551af902660c18185082902162b88fb280bb01b43b484690131004e0098b6c806f159c01b4059991a0ef4639404f80c6021201bc03f0bc9006e01f85671ea9004e657805900260ee440e843f06fa006c5af8c45065e060c1928185006e01a42108c21196600ac1278239115500de00983b9195e01642cb85690366138426b842a804705445f64013804632340098c4500360164657837d16be211c027805d0c36033c4b18c7306fa2d7c0c281830056069c01b803500fa1d6476184a9084202a201bc037183101761be801b16be017402a805117650176192837d00362d7c197824d188a22b40c28183009e00ac0d387650026016465788470176197402e8bb718322ffc11b8033121601f41d58759190e3b0c08384610b1e320a02ec1a700b232bc423837d00362d7c622803500fa1d6c3ac8f051d8600dc02e83f31ef23d6c311900e80bb006c1be8b5f00b232bc42381a7006e00d403e87591d86165c6228569030a02c410485bd16b20eac31181cd0396163c15886c7182100de0c28bfb00ba00dc5ac404f80260164657884706fa006c5af8c45009e01a405d85970ad219741d785bc817722b46398ae3006a44a2054c185181a31ec0198b5900fa08243ad80b11e0a3dea02ecbfb183200cc2ae8f788027008c622801b00162b2c0278025191a2d7c0094023803601640c18023005e00c402e88ff0c3e2e1c23f81e7173e2e4408c82a30db62e9a02eccaf00b2006c0118033006a15a402e80bb17fd017665780590036008c018803500ae0e746228183030a069c11181e303ce02c4054840b019e2f4c60c8c530b2230247c08bb717ce0194015821d02ce0f6c0b88890804703b4011839d195e01642b484d70b8e197402e86050c0e0fcc11180a500061a6c1098c210f820b72109c1850496019c066405d8036008c65780590cba164c109823b00ae033c03e875b1e4a3c141ce805d0ad2061432290071eea14a42c6910508a202c41f9840b1eb6320c5ca8c8688a332bc2e3820904463d545fd8b7d1f0908ee65785c7073a138426b8fff0c8d084e0c280ab0c0602a202ec5930cba171c2a6854f04261d92011c39d195e01642b4800b004a008c02e85c70cba164c2a8823b0427084c2e3831d099e2ebc391811a8477002c6578059073a087402e8ee700ca019c2b485c70cba015c565807d0eb23d643028057200e04a47ab8bdf08a20f64612405d80ae2b2c03e87591eb23b0c62280590cf601747ba85290b122e9480881e3047519ee565800b00ce19ea02ec39d00ba276c80a467ba00e3dd42c48c2c8427138426b82130c8d17967ad8eff1ea9084e0658426806f0fcc3d4401b988a00dc00d843e80e306544ca401b80b201c42cc8037002a002c65784e109ae006c125842680e3308402a8037002a002c657805900e210fc2c9801b04663234042c59113b101c600a800b008a31cc1df8c8c806f) (ReplayFast.packedGroup 6 0x2f2c5c0866893b7012c4ed51138d5628f2491c4e909ce248a87cc34722161c5a87ac4f7081930d613c832d04f630d205ec0bd08ed0c8619082aca13f069c84f50ed8baa19a2874cde50161437e051802aa16f09dc1b282e29e7b09e479e458b8a72162a812d025032a122c5265025891627b2066c4eb09d229aa00bc017002a03325c4c34517113fa63198511103a25d481283e9204e432421280c501823fa485b90df00e240be184902f03d2069c5d850df81d620727f4c81d0a2218cc8129027018203141f48425219225d428985bb01d619a4051840b07c23fa418481f11ec6208c5d8802b21a304bc0bb50cb82fe05f40878146a0df06544505025903a03a42888633103a25d428980c50182409403880eb061242d40d48bb102fe41bc0bb84a70e6604c419083171bca00aa5d8c041176142de8368822a16b401c48780b0a13f06a40f45025903a030406386330a2616ec3349025213e0c240f989bb037a42b605880eaa13f3fa4075909f07b940962dd902507c20f7c4118fe1060607ca855ce611ce60f14693504f949206544f4502b868a413a0cdd02b084901c603890ab13ca01c60cd8070a157063c4cf509f8ae62e1a848c279055942061b286b51f150136088804ca0e30cec19e8a0aa0df05fc0bb846b094d3abe37982771d5d276e1a280450092276a836c6330a2230941b283b70d761cca830c41106121bba826c3b70a8a10e2775c10f02220322632c06500ce31925d1ceeb17460cd2818c5450a721a5a487c1b7121d40be184817f03e2077c0bb50258b7607b47f083e0857f0d3c15f48eb91e223ac86988f6928b12f425f819e8477126c11d49438a2606644a1818f033625a24a1c943032a251280dc5a70cd12f2e2dd88348e071c0c5e5501789f6115a5c2c01f17093b9e281812703113b061aa8ec121651e6686b8ee70f31405642b8eed15ad389677687009633183c5868e24962716b410e46998af21a62586cb0d16322c4a586c68b1619404633d81c70aea103209ed00f02794036013827d20193d4e16a830a81bf3d4c67280df1a21403e01380210199401e18481bd03d140160658250a00306044f74ecf825e3b3a7ffca4f032227ba768ced11eb93ff682086e492831a2c4a04f1980d63c62148c33905213fee08e880a9fef177c3d44ff3867a1c027f8c5651ea93fbe3d788ad062908fe759823f097e40a27f3c43309c53f9621a8101065a138a7b3c5a11ecd2d5e217838508852d360fb833f06292d2e1f6860895d33be42e38f5695c32b845a68aeb0bc22d5a570cae90bba2b82574cb4b15d10b0e1a482c29fb703f42714fd5837608aa7e9c5770d393f0611385c70aea18127dec3650a222c1431c87329f673bfc5384fab8c2e16a432c4b518d5e121c3714313862609bc664824296331a3c5a84b0d8d122c32582c5110aa22d6431f873295f72c6457d8b0496330bec1798b189f1709fc1724f8584e20a3a3f0c4c70fc13e060e883631ded3dfe21b8680906709944194f7d8dea0a0419a4f7b804e0064055423f84e208fa7bcc4a31eeb0eac1ef4f7386822b5a7b2c1b903e53d8e0d381a903d5029e0dc80a7045530ae3558c2a9eaf14e43234e2784fa0b9a11fc6eb0d5608fa615cc2b1c4d3d4624686e49e9f17e43874f2d8b7619ba794c86b216530663478a708d1b0d9460c46878d0e1a3429b4f178b2e1542786c42f08893bfe2438a3895f70bd457d4ee79d66215a76ec285042d3b4e76984509dab093c1838ed38652187a767c27d0c3d173e12485ce9d7f09f419a4eb79dda42ca71ec56f0455379602180410549190619d82188c7718ec3204ddf8b7607ca6ebc0150225374e27b876097d706f45f54dcf87721f7a5a5c5e31695083610686fc9afb15242a186c68437177c10d4cfb8ae2181a3dec7bd10a5190e287873283ab0754128463d8c7a190c2a84ce18b5a29725c6c6f51719337602080430555336627b85f90ec1173e04685ce99ab16ec3364cd3a046115a667c43509c533260e482e2959707245654cc78872107a5fdc68317f5330e42c904a8e070a942bc82a884370d0c10d8fc90e0532ee1a1904a996f13bc37d4cb389ee17e438b4bfd82222ff209ec065027908fe1ab8eb30f6a08fc0cf4ca38b323c6a64fcfb1002a3f0264dc61906be3afc42b4c9786be18641234c958b5a196a22cc6af085e121c0938458992715c42b5866498af164c62b4c91886a11e263bc63918ed321e7d880151f2d312e0d78c4a990704cc85b471d86ae1c7263fc59f0c8d31ee28887310e5e18e45ac4c778c7e442a639c3450d2a18043884c6f8bda2e942a84c6b877a3482632c27705c531867b486fa83870d140e14c578b2a1cca629c3ab0a1a1092626c329044d2e862868ba08387070c2b582a69897040c1524c418b2a1b0a605c611181530f62d68658986b10e42714c3186be42ca616c439222530ae2cd84650d8503b63dc80ec880f070c2034c298a02215a612c50d06ca1af460a40f584f203d41524c2186520ab260ec33d0dfd306635e8732982b18cc3994c138676281a38ec6ab21bd08fe11f871c88b70e7422d4c118a1a1cb2607c5fd04552e865d08478981b16b43734c0b8d421cca604c3ed0c72174a56ccad92135300e1d583da87df1a841f74c018e0e3b848854bff9dc2046a5fec1bd05552fee0d782a697eb))) (q (q (ReplayFast.packedGroup 6 0x32e436582e5006a0dcc054825f04ba08d402a84a90b0a073c0d181230eb60bac7828bad04ea407a172c6f50de632147778c7c84eb1bc437986890d0a1fbc1f2827510d61c745a2429d8dea1bc415b402f989201542548cb502e2455402a80610dea1bc42cd82e5071200bc65e84db05721b2c14e8703039a1a645d447038dea1bc434c8cd0853b15ec37b86f1053a06dc6688ba90816183226dc17100c2015439282e5a2aa166c2ce86f50de2328436582b719390ae632888fe856f0a7434c417180c2079c656406183e20ae403084d5064e0cb426d81a70ade2f9415b85b10b2a16cc1728811122211dc42288950dea0c7c378832d02e21c0a488c6f3123224445908b1f0d52338a488c6f305ea2cc43558ce2912b3d7c4e882f513a5211657c8b1505e62bf2408c1a70ade2f947e189191022329215bc1a70ade2f945b782b900c21bdc37a91550aa2323c193832d18ea00d41df889505ca2114196832705ca1bcc15b89130b76247c35589109227246461b42b7856e24543548bf2908b313c6198591108a16ec4898f0f19ad21162de891105ee211467182390cc2335a44acc75077e1bd437886f30d821b0c226846b026e0ac45f98c2702da22542dd873f186d2fce6838f8897cb1bdc37a837d1e2d2f8e1be8f6697c31b6465c4b838af61bd4378869696ff1b645bd4b618b2e07c2594c6f10d9640c463342b9857231548aa90ef18be16c4576c91918d90ae60f88b67057231641df8c1718762bb42c98b2895db30ec60b8aed16533c3c6314aed9226198463649138dee1bcc3238233009d0ae637b86f5034e0df48778c5f0ade3c5a15ac3cb1fbd0186196832705c6135426d81f118820ad42be85b10b26165c24080611232338a030ccf7064e0cb4171891300c20cc4193824f0de6310c60f8c99056e08e4576406186620c9c12786f300c22f8461782b908aa2bb45948619164d01863798f8f056e1e543f3806117e62bb411c8be295db2bb43548af292270cc4193824f065a0b8c61d8c1717ca316463182bb08aa458a408cc8b077e2e0a15ac1a7065a0c9c17181f10ade310437b86f522aa15440f884d509b60df4240832d064e0b8c40882b516c2244c5bf8ca1077e3212489c6f312260adc15d8be496c32d8460f83bf183520461be832d064e0b8c1dc85bb1022246461b84d509b60df424086f319c60adc489c9150d52244a48cc6f10de61cfa408cc1717ca31644088c68856b135426d837d09020cb419382e30de6244448c891f0d6231a461982b517f1310637a86f31881458e11c8aeca2c332f43698c5ca2bf20747ff895aa2bb01c44d4915b93de06345275159991e0ef463a51579846018c64751558dee1bd40d3837b0af615422abc5590aae32028a9c59108c23b16762801a9eab08447aa51518b26167c0f6406180c211541d44fe3806a160c7f18d5a8f87018c3e143a59d86262a017c02f074901ee017807a9f1316447c4514f851a36226ebc0031d260a2471c46fb8042375a1fac84f18390c3e249868909e21ba421784fb21b6204c40a862110b6110c37f86fb061e0fd43e2514d8eaa20628a5c26106e145262d88668a28f18fc2888424a28b0bec760514386c242ca85cd0570d2242e27bfc361031111662818458978f0c1c5e3410780ae041a773c3591dcd3b3e1838ece97fb0c245fe4ba789d62e9a140c2811efd450619780130baa0c74116508b8066000a828c34320a1268619e89a09f3f1404845435b86b63e7a83ac34520e928561aa8a14835706ac0384f7d83063df20c7c8a5031e2242203c56b080d23b61af88eca23b11a489c419b8a1a066a7b1cf630161432e1be81a9223942d61a186fe9ec7009c08941ab835618a431786610cbe20747f4851316f2030420e83091ec626ec0f981bd0e8203ac05890f509ee0dec87c4f3da1a627f266ec9e30c3627d2554caa90c362ada600d06f11692de6074881c809b070402648ef803e005405844a7892627aa0d5c5131fd21d041a3881d094e03ac6008277060a05fc0be8de5021e04dc0d583e90bf2337487a41ab84ee207407480c501d602242898fe90e820d1c87485fb0356254c8128b791c1e23bc1b78e30980320742898fe90e8203ac60083e90bf243d40518cdd8cd215b42dd90429803207407480c501d6144c7f48741068e3004286870712ea33742fd81ab12a53376253881d01d603a404480b10082431a600c4a7103a03a4062830921951c1e0878f3c894f144c7f48741068e3ebc40e80eb01d202248a08cdd04ee0c1487485fb035619a42d885bb20ea1bbc253832f03fe1c1c2868c0099bb144c7f48741103a450407480eb011242d438285fb01620c2466e50b5903a03a40638fe90a261d048a080c501d6022433485b11e3642d28a0c3e90bf243d427b87610cd23dbc1f4866907b20f5c7d0840ca27f232c34488e2a27b13f427f84fb158544ee2868478a27301b41db51378b4a15421cbc045072d081610285d293b7276c1ca4c6f8aa207fc63751358a720eda899c3470e2d30061a38c010e2d44c607c81128357069c0d54bcf868a08a45e7822ca25f0f741bd838f0aa144b67f083dca25333747cb512789aa137c2125125879639220d5c1ab0451448627484e71665447e2ea80129e7b10d479e511d8b4a44526a7c211041e353a88dc7fb072620f42bb82aa9797) (ReplayFast.packedGroup 6 0x198c28f873c878b0f1410e471d8a721b02381c01d045a08a40448f148db30ca418d82a48da7151c5034653803a027c86f463b9ae633b40a58cf88af300742ba88fa8133007404c800a8ab700647eb4557803a420431d454da09e299a2a5ca070bc22a022a3c9dd032a27f229fc3051ec1148e22a8e4689b71aa450a401d803a136c2ab88d689b7144c5be44238d1213bc7cf440d8e8a0b0a1bfc4cd09aa148a1bec3650e610dee27e885685cb1c9484742cb8fae122c82e42b9a0ba066215bcb631a55092e10a820f1c25063e003800304223122014c33111950096052840e803b063c46b801d09e600942ad865f1f99007645c86d30496063c46b80250c22007401480eb016241f441688591d6623a487988a4849718cc01242499c720dbc70d418f831e248c0128637049213f430882b710e21fdc28b824b09061b6215bd0f311da1c82125c517056e0872124c24905ca0092124c0250572247c012837d06f621143308e551cda0efc69941938ab200fc77e418f804a0dfc1bd871d031e10344488f4311c622a41a188e3004a0ae447484e50c222294879886b10b644fc37f418f804a17f42ea871d0572184447488e31152229427580ad8686016671290f2804b2df401285790de6151c29f837d06f602b425285bd043a016416540ad8e062292027c0a51e3d009646e80250a8e152c32382330a7e0df41bf804f0a1213cc2ad84270baa092c0098ee10de2181c104800706fa0dec611915718ea323c0018591007e159c43d404f809e064c46b404f804a151c2a586470af2151c29f837d06f6013c2e8889111ae142427984a50b7a21fc02c85ad195a3b82027c37d06fe21e406384270a12063a012c5470a96191c11985790c2214fc1be837f0a9a009430288950a12109c1258249018e194c21183b9094a127c3608809009e222c05684db1109013e29f854b0c0a013c47b818b1139013e1be88750bba39940278df490eb23c40c58896901323d4443818b1135108e422821c85970b2c21146538b4e14fc2a385bd094a127c329854b0a7e181400e8f97179e037c4438889110a21d443e8883015a2022465c007045122562a3854b0c8e235c2e8889088470df41bd83bd9caa39b41de8e86804b009444a842301d1225601285091129009637885470a96191c1be837f084e031c0128ee109ea225245dc00706620c7c11445798db215e244ac8d7112321e40c9c1931149220619e8ad6908b0df41bd884521ce0ef4425c3c51a3921161be837b1c8e12a4731425386ce094a41fc73517e920b647183a711950ae61be837f0a220ae2408c68f1dbd1fd61a485fb0e211fa61a4905e8e3b13dc38e42538c6a094a3f3c5fb12e51e5684486e68f17411485843fd95ae177443087f507f91dae1a382a88ec71a243afc33d21451d361a08ee520ad104620886ee8e4b3d0428b471d86fe0dec45d47039172063444846d986fa0dec1ed465391c61b64381865311b91c0e41f88411d66216c38190f311d50096012801d1f2a002a381c92921a62412380ceed074d1b6636c89250bc6240a36cc5dd0bbe24022bcc57904391b4e43c819111491b0e27a85070a391a661089152831f063c46b457b8a1e138a2bcc2b71a4e0df41bd8e49077e39822adc4f3221d155e284897489b71aa4746444f8a12138a15bc2b706fa0dec22744a9879631aa227cd1d0776348215bc3c9056d0e263aa8652866706dc11542e586fa0dec89542cb8a36146477042b98c66109215bc37d06f60f0c72342a388820e3214ec2cb0ed509d629c85430c1107862ad85ae83330d0c2ef84eb0e0105c62b08f5482c7171c7ab8604820f02947f040dd8d961b5c65e80611951035e37a86f30b460b4c36140ad91121774440407f96de0efc63a407d8332250c4ad402f96de0f146474007800e323c0d3802f006215e40f081e3195a2f8462e40318dee1bd41be9136800f001c01781e316e607845b386f50de200c436c869716f500c601781e3000e2dcc0f08b670af22dfa003c02f03c632b4017800722aa168c01886d90da62e0c66d4031805e001c8aa85a303c22ca46344007878a160c02b802f03c20a740038c3b18aa319c01881bd036e01f413a8d5a80fb00d4415882d1e0a0bac5d6807d07e6033c06e80d7172602b45da4007853a00bc003810700fe33140b1815717ee1b4c66d846b02e1058e1e280571fc6192448c8cde80ff1bd43788bc280631bd43788698800f0a7464080070292058c0ab8bd50f162fa2003c29d190230fc1e2858300ae390c3f487e70ec620b403f9003000e00c45cb8c7917aa0a8c0e6429d805e078414e86d918a90a7601781e1078a160c02b8fb5053905c637a86f302e10a762c18d5b0db209d63248aec82e3168c36040618dea1bcc030402f805e308a091c1cd01d500be0178b6e80c3168423386c0805f05c40178061078a01543a6406182e201840d3829d02460dec2bd86f709be0ccc26a84cd191e32e47b38f6c8247018414e802f0f2a0bac0b8855702460f2c63a412398ea015401a807d1892323c3af80d7024632d2017c05502e200bc1e281a39892113c2548cb5191e048e2108bbe805f018437a86f1056e05c40178c49034620b4175812300aa05c40178c49105212a42278c7d177210844258c70824700d407081228347155c02a84a90b0a073c15882b90b5e)) (q (ReplayFast.packedGroup 6 0x13dc7a7410980760422450d05d0fad21de1af8ebc848316ec0f641a984ae1d320d3c8b5048222940d481a7114222e443b890309ea07a418488b105de22bc83280e904e2233405a877a920706a40d390cd10ed24060fb8c9691ff0c9426b87308797395474383cb1a6523ee1a28eae91f3411c8a148f785f61d7a47ac1bb12e5074e0e9900491e313dc38b48ed8d5242cc2478ffc8383070436e48eb85b60b5c19a40858e0a0212474c27d21f923962a48608909f44247c1410981de0422387c4eb0d16213c3eb467f8ad615a43874143803200540a142c785a20b1c080457993e6415c4f542a38306064c8a0424d86c607ec12681db0de20d24151819303063afa151c3490de20d8c0fd91411e6a15e2125c24b1a8d00f601e82a289a71cd426941ad835a19fa445c36711150c8e2828f7e84070c8c10148e38de22ffa189c6e920a10c46188831291bf060c80648dd9702276a3ecc5510fb1235e1958c3491a709847fb458586ca1612203c569080d06760ce8ffe899b0c245f5433186ca1332101c33104051a0613f868091971cd438a48758e6e21d2463c0a5181d22ae2528f4a90ef21dc45a48a7894a1492148c2f104e20a423f3c3490fcd226e24f8f4a911b0e04271488986062222120c24110ef22340c688a08ba7142c843422f868a08ba120d09f11be232c45882f50482233435788c7051f13bc344848707e9090646f824111be0cf446588b1069e0bd42e9811d114206043748877118e0e9c344830910b2217c3af88af1d661ed43d882712142067c15e828f11ca082c11a88a71c0622aa2e9c5d320de234a2e9c8df0942174c278889a8ba7128418488cb11620bd446f88af0ba609c483d810302f1232e183909e848313bc463423d848208f46f548c189fa1c8245ccc0111a505ae45c816102d205ac67648b99172345c0af8cf09173059c0ae8d8a915322a445c815102ba35e245cc8a919e2052c67f48a982c205a40aa8cea914b21dc450489d89e6419a44dcfa51181225e6778d95077e364243bc8b5032221da2f4c7451e0d174e345868f125d134e2f488970e62131c2698f070636174a44bc31706463c1c26585d2912b10b479c46b98d721caa448c1b903d1222e31a873291130744799401f803e005405544c18a1a0eac34d4445824e0bcc35783591d950aa613b830505510fee1fd84c10889221e19c9144910b095c7ae48838ad63c2a43fc6b90d6600da43ec3ab227515e60fd8f13049a3ba42bc822690f719145c7472b8a1e1caa43cc3470e2521d628584f50e5e069439848458d160bec1fa482d8c7e18e401b4773806601545b281ce8cff165433f803680a3014406a816700f1166e044804100390ace1e48fa6834b166c78385c701ad04ae2e3859d006d03c607882b3034a1dcc095482b825e04cc329480f8a220fb431c842a803b007475d47df803a2e223ecc01d18dd1cf600e90f88dbb00745ef463d803a40ba315c01d1dd5181e00e8ba28bdb00745d84585803a2c122c0c01d1f7915fe00e863c8abf007463b4551803a2762266c01d18f5032600e80c884070074101442d803a2d62193c01d17310a2e00e85ec841f007431541e1803a44320dac01d2229068e00e910a832700744a9411b803a3e4a06bc01d023500de00e855080570074015403180a6055c03c402f96e20a2a000c001006200bc003803681533b34523402f843a000401880a901ae00ba0c7ceb7074d037627790b881af1cb42339160815332a40008c5d0dba00c2030ceed0c4500de2d381ea806332b43788cc100021bcc01885b70e7d00c600e80070dee1bd484f85510b3207a2014c5690c0900060008c48800b2dbc1e68ca8800300dc0308cc1000e00c40548029000632b401780d7105620a47928f59101e0004019800516d5035e6588c8f0ca2160c0f0402980521bdc37885730c0e197c89340a9800e035c3868003041e2e72018c061006e02a401880d7831e32c2018c39d000e32b40018b6f0066203c3c08ec301ae308c0d480310aee133206bc055034502a601480070dee1bd437885730c0e183486581ec8053001c198831f044e1c34014403780c200dc656407f8cbe2ba201bc07f1982001c37b86f1000631d401f8567006e32d42bf864f0152035c216819310560fcc792860d036a15c45a48cb881af456437a86f101ba3d3465c40a9800e000c63a803f0412203c792882b064e10b201bcc75000e000c37b86f10de6197c5b783cb006e08243058ae919f60fcc1198cb90fbe1f6476180a901ad00de1e5865f000e000c01f86f70de21bcc01b880f07e61e040b186051d8608cc2b880a9099b32e406bc6cb01ad01fe63a8cb1099a01fc2c0858501af32f406b8c22899b0184656407f80fe0c9e1e58b6e80ff001c00186510abe00fc1088f3a80c3079466086f706620c9c379807f099a0182309c055101113561e4821c899b165c2108661049a191a030c061000e0cc418f84d5064e133437886f30e7a093c1148c49196a001c0018c231962084411c864d159a23e4416406186620c9c030824f18920cb419381df05da211461188750c2632f243ac1df17dd184e0d08cb50b1e017c15d81cf0eda1bcc11c8909120e2bcc5f286a30aa616dc29b861315e121160038002905b16dc5f2480984222b4203fccc1191e137c26a84251bb215b403f821c8e7b) (ReplayFast.packedGroup 6 0x223e287888e964313ac5294b1f89ce292a58bcfc304552c562b785bc883310647db4b07867a257a582ce931c721b3c74a4afd8306333a57cc4c90ec10e661cc895695ef0c245e449c987be0f6c2b6839a85fb163c2b3892285ef0bf417b89c8827704ec09c802a939f128c2dd8f7493930bfc17d89c885fb0bdc4e782fd15ed2bce7e38b070d122c02576c4c91e890a56194829495d310cc240484b8d12111a254d0e70952212c7234ad1883e44ea566c41f090114fe09b853e95870c240db90bc92b704d44ad4ab98c6e3e024e8c4e709d22ae24d0c7f721b627aa4adc13100551d463a8853692a7436c52546d9884219a2155c6d920e60aaa4a1c1b71dc608ac3828bb291cb14f4472493f885a084a023c047038d24f624a868f0dcd1e5624a868f0b5a1e5249dc021076d24de3cd833906a207dc76e8b4c8cfb19f407e8438926b18042f8803692670d2418182770dde2f6c34a86930b09176e2d585db0cb524c659e86ab162d24be5aa86ab164d24b639c86331f9a19b43f08fa10b762412076c0ed10d924ae2528ed6922329344888958924f1f54490c2f50a51209e2db91188fdf3f2441343e787ce1fba48ed11314fd246e1c790ce922f1bd479a468786aa0d4c561437386e61a1a3a7c3730e9d1fbe1b987ee92270dcc81d453786e614da410c373104124460c889ec8dcb16b437248f7904a429c78f48f386ca239e39c8bf091c339d45c08e4891b70e0c22148d58d1623da467c4f107e9232614589129187412c776908e90eb0d2443a48bd920a1992149c1af052522de1b286bd0f890b0e1a482c307262e042bb8710916315dc1c948a38d061daa44cc0910baa1d82398c3650d6a1cca313c43317551726379873111fe0c5c45884e30b923c1a269c62709a5223e35e888a8f8b14443e241a58e4606923f8c1f710ed1fae2d386e48f8b1cbc39986330e8d1a4686982571da1192e30880c71e4d0dce45b837311aa065445144c58e6e1a7a1bbc5ad0dbd0dce45b84c506e60ddc7d2848311ce2744467437792863e94250888e86e70dcc1bb864b220a249a325c37706e622f44908495125d13161b988c286ef0ddc2418fa486ef254c1bb43f998ae16f21bbd10511c10dd60228ec686e70dcc348892d098a0fe41ba864b0a420dda348c3f906ea4252259c6911ed50fe61fc84b30f8a23cc1b9892d06ea131448b848d1256127444c8505210a419449884e512b51f1626287ab892a0872325c495123512ce1b988db119224bc1ba908511c10fe61ba8373127a24cc1fc908509650fe6262849512390dd61ba837307f224f42418933125e440c49f43f98c960fe427a809a87f3120c1fc88c88c970dcc46d44b3925e24fa1bac48306ea12842598899031a23ca259c3730a0e236c7e583f9925e23821bac48306e6274449a8375125e440c49b437589060dd21bcc3950726005489a4377925a24bc49d4373914606042598505134223841b984ed09ea06347a58899090612841bac9d112550dce45181810966141437583f3098a0dcc1bc837506ee1f1448887eb0fe221ac87983f90c9608741e784830f5526861bc8377134122f6262821c8967228c1f987ab09060604262837306f20dd41bb88bd11ce250c44784a11192233c2768503096616b447083cf0e6e1fac3e28ccd106a32224a1c18d11451eae4a188c30f561414470852111cd1eae3d5852111c11eae0c084c506e60de41ba8377117a232447384ed0dd61eac3e288710fd61fc487983f90c9612541e7494392860cf41b9837711862b5c2ee902094b3127c44d852513b713d439f49d9900e1f4a4e8c35506f20dd44e849d38d52334c85949d18d5242cc2808cd2927309dc18288508e931d247944925899221f2262c4c5114512ce27784870965131626284f51249131645b84c5127214924d0c4f10bba26824bac7c51985256e374818106f20ddc3e2874910b221ac60e86cd0c4524e6470897512b613147a584e509961cfc49c89cb8756314c33083de92731ba40c0837906ee24ac49c83a70a0a42924bac95b098a3d2c26584c9119e25ce62987231fa1256e2628f4b09ca1ba40c0837906ee140c3e28859183a1a244644953925e23224a1c4f1118524be1b9837912531a242778f6b074d24967a584c5894a223c0c688b689670dcc1bc83770dd21a2481c84c488931124259844a92470aec3b9491f8a22305248ac1bb0b6e07ca489c1fb063209f41148ee9008600aa2bcc57913c11dae13b876a92230ddc1bc874892130d8c52c49078bde00da17bc2f505ee0bcc4e5490580d22152481c4f50e2d092e6a7824a91c70cec8a543898c6617ec335424d871221820e5c5090d91016e11b805b0395069e0d3824c8547069c151459b834e166a44ac1a7112920ae0d3882a8257069c095482d834e20b243fc1a710fd06960d381a490eb069c43a4703834e1c0a329c1a70ca5155e0d38556803b069c00e48cd834e2f923ecc1a70fb11cf60d3873c9173069c897462b834e18aa2f6c1a70bd922d60d38be28b0b069c2c24581834e16022bfc1a70afd157e0d3855e8aa3069c2a84331834e0cc2064c1a7019110b60d3842c9163069c4714327834e0c9a145c1a70515083e0d3820e83c3069c0f041b5834e06d20d1c1a70345064e0d3819281af069c06b4037834e00da015c1a7005522be02f902c914b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c7a540ad935202b42bb80e68ccb0e9c78190c08aef03d44d7835520fa26b427889a50d120e9c42c885f1d661ff485989a70aee127c241821d070a110c22484b9020640a4390899d0c2204e484186908aef03d44d7907d135a0d544d283a710b23acc85989a710be1d4c3fe86890aee0dbc7c68665043a12541c286e308921aac081899d02721a460c980ea8aef199410e8495070a387470485770c1d19961d5843f91d203aa07ac7390136425431988930fc23e8433680c50a5d039e05680e7135103c62f180f121a5039e4ea80f5220626bc83880e7135903c6596886081cf1bac1a88995132e060428285e303ee095c34890d30f5221644308eb51d661e7c0cf879d228642c484d86a30122039c05a83230486017c07840f5a2061ce404d909511ce18cc44987e106ca3e8406284670a5e35f45c5860d0cc902b64d480f501590cce8598867172503d607a8b748623450c354848d10da1d4c1bb40f5935603d44cf41f59136127c26484cb12e6149207ac311134603d437c873f067a2b5c430875510be1d4c42c8eb30bba13c47e685250996120c0fa89b713660d548598689136a296410e85ad192a0dbc37341f5867a0d4c4d790b300b243dc4d386111332031c4be40f58a160cf456b88650faa21643cf85dd09e21be4701899904ba0d4429488d505de0bd44ce8f8d002603ac0c9899b04fa0d1447d81b70dde26ec07a81f511062b2a188c99f135a44144ea83110baa13d47a5848306923c1c481868306a209744ca89af21ee1864436886f0ea61e8421f82ef05ea0bec4ce899b04ee06dc152833320ea153c02081f501663324122443f8dc61b9c5d885ad17ed0c464ca89af0a0a10fa056cb751346258c4ea8311135613c437c8a970c321f1c4de80ad13611f1e30c86f9152e13c419e805913290c464e089ab133e13c45dc88610f3a21643cf8eb510ca0cf437c8a970dd226543ea8f5d05de0d440c089af132e07dc86b82f50f8e02444ce836501c602d47e283110c22047434681890a06269a4b1c96316e92fce276874892c726a44b189d58ba226624b1c9a317e6258c4ca49c197ea27044ea4bf584ba09644de496397ea26ac2828963132d2fde44d821c97530ce417d8ba897eb26ac2f0899697e726bc5f990d913592fce39b89ac97df1ee415f47018e024282189c353030209c41894ba9975221ca5ddc90508552ec635489a683c31a4c0f047498dd610bc3a446678e6a199a5c9c4871e192d9e1a486010ad61c5a1e4ce4b1ce60f24694432996ce0ca45c94b43868a2d0a387c6af0e1d18b639a84d3177614e43164acb86ca1ccc56582ec912b1ad421681e1176118b63168894965301047b1493f8f961e7c7e2467f868a2ca2333c4d30c6a3cfc49f84c70be619fc333493386ca24ca5e2c25d1411076613b836506060762187ca53061e292a0ecc6ef03461aec0ec8f32923f0d9448f4b43836e2f1216cc2d903e5078e06386370fb6078c12846318bc22d0a0dec1bd03e5075631881d495932a542f18ac897d702fc061802a83b7001c0ed4be993e217744f94be5867a27ca5a4c73516912f8e06381a697c3325410e47c984b221da1ffc4e90fee1f241ff4bdf8eba18225edc49b0a2d2f562f090488d6731cc34985510cd5081e2e78ead040d086e0fb8259043508f617382e9065209f413f81d903ae0a2c3594237846e08f46af82391ab92a5e2ee85e1138508b62ee85e1152d07160c98935045a08ac0ff811b038a00da5e6cfb91bb108de70a8df7046e35ba5e4c1831fc9195e39a8656825711940954295868a0a525e1c3452131240612c890087131cd41c442d785ae3c62556c353155922260fd84508ac70d8c444403d8ac600f2189c2fb062500be1e4802e953f0d441aa8353153d2eae39a84d3068e2eec0d184c90e2217cc0f0887f17552efe3448a4a97770d1c0d18712977317747f949c184ae27025dacf3d14a52ec61a386950e210fc62f083f087a316b41c283d0975b0bd48478eb1110b0cec4424691867a1a425d4c7d50a512d560c98ee28d67064c116465791261acc5aa43f184b2195a172c4fd05c908161f8820482573ee409541db83f6076a05ec823017a44ea5d1c59708ed2e863b38e969217014c0a6890a817b208c05e4b8f836e2d9463f42979f160a5c5c749238b1e248a5cecd330d7f37240a68da28d6f1bd414588ba85931adc35f82c895e30aec578487d92b621f25ccc11b044d2e5e2db80368b8f171c2c9865d0c8d2e4e2b882ac96cb07fc5dd48c98512453a0edc1db1192026419a48c984fe07744644ac18d1e2b02164c2c916c915ee379857a971f24d4116415782ae36fa5c4c5691c792e0e2638f9082030ca4080811a8d1b143c3464b7f886606ca5bec53d1de109560db8254855706dc1554b6190462d82474c3db07be01142dc839a827304e44744b6196c22c560f88b1503d12dee0f691511e351bb61e486ec96e7019c0f84b718a723b625b7cfad16de39fc3278e8896df19343288e8096d7060c7904b679b5e08aa26fc4df18a600025b2cbdb006d2d6608d88ea96ab134c43f80370c5a1caa43ec4a310f90f1e1e683c71a391ae631f86b89693143c79f4b459fb202ca46ec5a10b2a0f7a2bbc3930aee2372598c3ab17412ab61aa834f15592ca66108bcc88fb165c23e4b2789ee1cf2445c50f1115) (ReplayFast.packedGroup 6 0x8663549045186107564f782fb1436075453885fb060e3cb452e82c3070a38b20eac735150a141417d8339069217ec18381d5026e05f40bb84830946040c52e8a71070a1a3c50a84490d42200411e87570526153a0eac735150a29e43548c3110da1d4c7d94047815a016410c804703aa094a15fc17708d605fa129c9ef147e094c517834717a21aac311886d0f721d4c18482bf04de116a15fc34f05820afc08e81c902fa07c424187ea84a72fb454241d5940e0a0c57d81d5147e27bc109c6ab06aa0ce40c085050c460d6c43588730f5e1f541b88c19115907564f7828315f6035e51f8a8504e22d2439a84d3042629e479f877b098e02d412981d50636035a023c0ad00b2011c10c42ab860e074488c81e90b6e3cbc0e34047855627bc2828047145e29c42e48a790d52450c217848710da201422b80c70c6e3b6a2e4c30504ee04dc30f404785560a0c2e48a79026e0c1c0e8911902ee07a42db80468b930bec4f786a9228621b43a98bc7223229742d38f508557199c54242199436016410c8a07147e0aac5428bd10d5622143e58eb30c4627ba2a5c30504ee116e07580e9018243a210cc9ef015a01641558219015a2a1422d8a2e89a3030404b445b94e20c1428284d114f204dc182845a89a330c4354886d100a430408e845b82ee03ac0748f8d018217b210cca0704322a12225c50506a20bec44287cb0f9e3acc3a987210c220a4452e8a71127a169c33642198a0a1bac0fb8257067206041a882fb110a3b043e587cd0f9e29e4759819f0f3618843a981370e4218441488a5d14e212542768385127a1a3c22585a7050a43b410c436d8e6a144444984d10fc2003c2d085c885e30cec0fb8a3f05e20db453c873517e20c5c1b9c7350c66195c64985f30e210db60c08271024e1abc28184450ef61edc3dd80b50c660c54403800f0986116a155c9ef143620fc1558a2f140e058c51f8bd114e229e444289d908b1058e39a8162855720fc5778c1303021cd43698a3f04ae07dc17882711eba1f2c628819e82c71ae45d5405f89a61cd431681450d76225202cc54d149e174402c8ac500b2017c38c854b0e862b1c2ee8a9d0e32097415581631c41016602f854b015a0dcc540836d00b1043e184810e86db2a0c2788bb910b23acc31183e50d5628fa02cc7190e86182c57085051c4209841b7836d0c2a2bac183830909e2016456d8ad50c9e25021b9c05f0a960dcc5404617818a00aa1b9c5050c2d043e1b9810f1785185e5418a1b067a40522a5ca4f00be02b42e88a810a960d2431c87190e8a2a7438c825d0556185c1838c2b1555185e70282fb0c2e2a9231cca1b21ee21cc3ea8a1b04ba1c643a282ab0c720bbc1848529067228ba31cce0505f628bc30bcb8f117d152e4f78a810a0a304c50d86d30a96097430c81f70f3221dc0488a56880f1c1c1b942ab8c320974711405f80be293a0ffc1f3055607a20e2c1ff1811017e056805f038a101c54085dd1505101e2038a8487cb07447678889060e0f92203ca811c06101c30b87471c42097454e46178e8e2a7412e8ac709e20cf430b8aef176e418a30bc307153a2b1c1a883310f5215a44dd8aa4880f2a0c203825d1435101e1a984f1067a418c1778ad710ca1f543a38a1b0f5228bc4dd840712420cc451f461586de39020e2c05f15c2182c3a38e8e80bf2a0402f81c515090f9606180bf112200aa0e2ce0303890dce0fd8614855716647c68f1a8523128c59841c5815a071451f82f5143609741488a2f06920c241f282ab128602747c685ec852328fc50d833901161f2c3e687cf0f6a1ebc3a98a7113de111453c82f50d1e0a44081837302f204d609881350d210dce24184a319c21b9a0e2c365143614440e2871b06621cbc53c8c730d4228bc53883390116422477f41c5838a28bc18281d8838b286c12e83490de20ce417d808b0f9a1f3c310875306e618fc5388617038a29e230bc4ed0d1e121c40886e70206169c1838c3910ce05da1b9c51106ca1a343998a79030b1a847d9405f80be2a02092c2fb11c5017e2e88a8500be27ba045c2fb0a51017e056805f147e286c369854b0a22098419d835305ea14a43e587cd0fa23ad43cf879b0eaa435c64a809114ba038c05a8fc51dce184453c83ab0946314c75683db07be40fc2b6887e80bf0d4c369854b1436017c048909b0f361f3447182ef05f628bc1a3827721d206140458eae80bf07dc1a98125145e0bec02f8ad911c504961308939068e09dc1828a7914e2140c2768487085e04943cd809318961902092c3530ef2038c05a80c1018a06248628097821e044401540938f3618843208bfb088d017e04980970a2207dc13088d106ca0d4c17d88e30f961f343e78eb50f3e07e43cd87530c8206bc0718307016a3f1412186110c2e0724346873303de29e435085a70a061b840c48373024a017c3a7461595862d522e2c3071da507f631c855f105a21fc313408f83fa023a14bc3ed1061071635e8137060e2144174827d03ae064c35e836506920c1c14b885103ae09fc0e243e5861238120fcc3e50c2a175c0fc85c483b3076413b81ff20e9219e09781331eca2d640f844538dce114c370484b8a021aa48608f0320951f1e345834111f11e764858d2a8d4710bc4254577885e25d2056c99f015a2dd20c7c355031d02b605689a281cf)) (q (ReplayFast.packedGroup 6 0xf4412e81950a2601c444f89eb09ce124c025854d0256145c25e84bf09fa27d449c89e3048a07fc4ee424585ea09741a881f7067622143e587d103f2067c3f6875504e60e82095c493113e204c1e78eb313c60dec301404b8a2604ac0258245016a27d44ee84fd09810f465288a4d07a21544289807113ca13fc52984eb0bb61534200851713fa204c759837b14aa22dc0ff45db80e215ee3838246830b128c0c244d1818a13421e8c55100e22c7c28989e509fe22cc52583d10a9a145c4098eb306f6295449c8a37079e09640ff89fc87a304ac0258245016a29542bd89fc879f204c40c87f703f21fb43aa8431074107fe18481b703fd0e862ed8fab12261f8c1e7821d07420eac2518e60879f16b41c283d1079e015c1d444318d0a10c435382730ce9130630c87f0830b1c1c1d584c107b6031406085f28257143437884f7030a04aa301c93913e9091602582448bf717ec12e8257152917ee5598259151917ce1c8802a857313ac15c45ef93be065450945ed82063bea2f4c7252285172613089b88b1b27dc1308a1c8aff0d1c38a457b8c3207dc3e445378eda14da26bc6a912610d7e1af8a5113fa292412c84d68ac71abc4c045518926292a266c2f50999135e27e86190bc2210a162c0a50bfa0b1446344d384ae2f12122c4f70c060912266c6af051d112e34188da8867283430d89fa884f41745dc441784e20d5c5a68416841b09c419f87cd041a1ebc7c24415888a1ef45a8420d8dd21f2c3e6819f10b60832207c12f1c4d10361e08d2687df006400a8146878f34640ae8d8c87830f1c1e442bb9a5242ac1e08d2085272c3472242539a1a05746c141a78de2069c3b880c30545078e26784d704a623fa02cc0c70afe0942023c293008e01642fd82bb03c50db62fd8707032603141d990830f1a18a4317873c846b05f414f817883c7011c02c85fb046a078c3f342d986721aac7c287ad216104ce09982d885e304bc76442d9825e064a11aca4f046a1532155c5bb0db20f72037c1d7032501660378719008e103402c406f80de0aac02c8b410712011a15dc0a51ba50aae02380d7008e01645428a670e6a08d43f484c71e7d035e05286031ba501be27b8047014a180c3b04047949e01bc02380d7068e232c542900122ba32cc349869513de0aac15d8a788557141406b8347008e01bc2fc8a7106aa32cc34186a9090e42cc155886d082a1d4c08e86e30dbe0bbc2d382d902ed0aee3838cd90aa2420c32942ab890e10bc859874910d60f8c31088db21e9011e0238a4e847b08fc05a863306d9084e217848708ad011e8ae8149008d035e06b86d283ab02fc88840d7945e293c06b81d515f628fc4f782131509035e11e81d500de1c6457d89ef01ae286a11ec1d500de293c5cd82f113dd075651781d522ba01bc1558a1a83ab075415d915d00de2a145278257110e29e409b844b13dd075615d915d00de0754542823d149d0c8657e8652847b400412b86eb0bf213dc19f8a7105f63b0434783e919b2433c4428a79047a02441c187cd14ba24dc310849508910756119814903a9011e023854c83ab15340ea8a4e857720fc037427f87d243d2037c06f149d08662478218848f03ac7c6865280df2a04369915b00dd09161a385e8842f190444c821682570fa409541fd891a1b920d1c3650f3e200c12281c9216e0fbc799406f93de01641308c1306a601bc0fe915d150a14140d1824710e61f541b8827f0b922f4213fc353024a28ba123c64b0e41068e5428261182629e41238347150a13dc3a28f070e263b042f781a305de2f440ee84d30ac5091e53c8261110e28ba0fec06f00b213dc13086f103fa2a1450d85050c3207dc43b80b507d21434095cafd0a1a3c9c34d812b076609fa0fec06f04c22a1453c8a1b0a0a18640fb885710ee21b40c3880520d629c2037c059182601bc1618a1b03fa012c51741fd884e07dc1a9826103fa28fc138915d06a6060449087cb0f9e3ad43cf819f0ea6091c12184bd0c22062408e82bb052229c410e8495147107f6130868d0c2224fc045404b868e143c27b86f107d2061457e80c1018a194c0158761081e163402485ef009607f443f872b0e661c141904427816a061628784f70de20fa4813869b15fa203c1d9865308261634416887f08662ebc2bd406f86a6016453c850300de28fc0938bd10d5e238c3e58803218229c2037c2c322ba0614517834704ee1334182836500de3194060802b012e43420c2ca1b06ca29e41a982611826022c3e587cf0f3e1d4c2138fc50c2214440c28732884f457405a806f860e038c415842700dd134e2ca81f08587144406382c2884f0fa42888427101e0c1c28883e9063a0c641b284f705c60b9c396845b123622d222dc5ef0bfe10b213fc6530ec101be28883e906ca13dc3789027084e069446f82e905ce01bc13f86530b1a160218dc5ff164d0b0e3229026852705248ae4253834a1cba11ac059008e07540568a2f13de17ec11a86b30fe908fe22c8f491dcd08d639a8a85046a28fc5e886ab0c4621b43a985fb047e1a0c34a86930dc2154480d423f8bf6418211ec4a3139508d613b83050bf61bbc34a86930fb215448a441d5808e01640ea828315f60e244f7818115de0ce451f8a1b150a09c411f86ab0a0a1f2c858835b06e221b411a8bee83ab016402381d50159) (ReplayFast.packedGroup 6 0x17c51289fd067e2de405a8199018a031c509835d03ee038c28886330d920b0c5908a530dd21f5c42c8eb5033e06241378271023a28dc836830706ca1cc42dd83d105c5038e0f789fd16f2031c50981f70332279427f818100be289452a80e31642294c0e987d681c703ac05183e9144a27f419f84f70bf2404413f835b146e0c1c41580e302ed06660f78b1f0331049e0c08127047906660f789e516f213fc4fe805f0332205410bc5510a2d066605a89e509fe031c5098a5104b207dc64d8a5507d2289419f885b033213dc10b8a37060e0d9428886f303ee0d7427f80b51496436c4098eb50f3e06241218fc5023a0724308908105c61094346832b04fa331a10bc9e5018e284c1ae8181144a09c4623831481873b3c06141ef903a06540f7821713a2017c4f089dd16f20a4406389df06a2095c17d88d5110a27cc3e987350fee2fc418b83730636409427d85168523085c4e8805f13c227745bc80b5040227d420089df04ae07dc43b861105f62eb4443888513c60c6c3e981370fee0a445ed821c8803031c5bc41ef842e27a44f889dd0bc2098419d89d100be27845bc80b5018e277c1a881f701161f2c3e687d10f3e1e6c3aa82430c82196c0e481af0b4e07bc18389e304e225141f8c08b0fa61fdc2538516842f085c40e42859486415c51d4217832a085c100828513e9085e10b85130da60cec0ca805f05822de405a82fb018e277c1a882571eba1f2c3e6879f10b63f14880861113e60b0e2fc87350cd50a1610b85130da60cec0ca805f05822de405a80c507d2031c4ef825703ee21dc30882fb110e3d7418d87cd0a1a137c42d857909ee0c8466c42178a261b4c19d819500be0b044f8826107e212c425c84bd097e080428a82c313be27ac1a881f711a6022c34789f30f961f3427b819f0f36188410b8285088d0fc628986d3032a27c419d805f05822de406389df011626843e9436da04a0db21afca1306be295215cc4450f7a0ae21f5c51710321d5464a436d8a2e207c3ea808a85830b0451243578232060c30e431b93da065452642c1832a278215cc2f30d5e07f214bce350422380211ec35704e213ec179848b0d5e105c16084c31e01069682d87ba82c7122c0b141858d521abc522416385e61c3a071c3071d9211fc0f9409389a6163202fc05f09ce27ac0ca8b1e80bf01c41b68fe90896017c2288163057e13ec2f785130da627c42fd8093209e038c10e82b90a2e27cc40a8819068e18843aa89eb0b5a10bc11e865a81c7017c28986d308a217bc0b1881d057e112c4f885fb0126413c1b681a513e6061404880e30e8e0d941988bd70a7a14e429d85b9084222e20d2c45102c6017c40e844b0a261b4c2f782bf13e217ec049904f06da113418d84f7068e14441f8842d034a1ad422d8ead07d60a5c1e9843901f2431a049c30504ee13ec0fb85e1080227944f98517068e20544f5879b085e190404981af0bd9112e2258fe906d9112e02f85130da611442f78163057e278c4f884fb13ca145c19d8927103d0db602f845102c613ec15f89f50bde1c9461842bf889a4092076c0ed0c3508f62ea844a840313f44fa405f80be144c369819514a60d0c525819509fe412c0e9c8630fee254a094c20121b5017e0ca8a4b092604a40ca81d300be08f451b41d383a617bc24985130da604a42178195091620748ae834714a2075482782bf146e0c141b687f90896116c1f8444b89ee1c5c225827e87e30d94182840f048d0db61b2825903ee0d7427f88030346184428883e90e661094350839d202d0afe27b831b103a0d1c11f80b50a220fa434d80e30856203c75c855f0b3a0694416873d0e262ebc3938b8c83ab09640fb835d085e122c0ca84ff0bc2436c40988190a221e7c401875508b20fc464a8a370c220d9439986a1090a405c0c3836c83a7124c094881d0a2645740ca84ff21b6204c05f880308b228da094c195103a144c8ae8129149a0c241b3864504d607540e98097057d124e0ca8a5509fe15442f48195025211462e8881c8333294c0cc8a508403453432d40bf861209dc0e88ecf1906401c01580bf04021142248c0c70c8a1f82214c68914750a86574869684630a8411843d1a19619a2061c0e901d6030c329431b8a7214ec18d43cf8b6616e401b43a18de61444214436da016090a139c65518161b7a122c5bb07bd06ae2cd817c830b07dc12c87ef0331058e03d8129032a27b2094ca4d00f7058c0ca8185009601ec7f48a5480f7292c249904f224201c403d821d05ca0e1451b8305223606ac72a407b80e205241dc84a3075606ac73882451a76015c0948f7100f5058e4f28185009617bc0b1833d06a201c44f583a710b2218c75987f71fd227d427e88c3118212444f18611043a04dc14840f19fea03c20b1c9f300e20d1c0b1881d13ea09cc1b680ea84e701c42a38bad0a96278a122c3ab09460f7c6ab8c030b6a2e1a0c2c245032a29342f7824506ba012c2898195103a457438382731642294c84b8a4b0a8e1a2485a88591d663fa40c28a5484e706ac2bf424593da144c40e857b22b9061646086112106194c075404b8bde20741e8819513da0f440ca89f107a2012c0ca85130e8e27cc19e84eb00e209741a881850a9a177484e906313ea0bd445b89e2830b27cc0c2821d0b5a3a1c4f586891d2604ae8188f828097))) (q (q (ReplayFast.packedGroup 6 0xf8c3fe842f090e110c1c1802514520e1473c84a5144d0096279802486bb012c517431580be0c5451687190d5228cc4f0833d00c10c5602f831506ba0bec30789ed14de29f43448701147a0c1c71b435da12e0d54859886b10b6140418d857914ea299419fc4f10f8d0c9e280831b14e5017e19f832700be0d741af8a3486bb017c516804b008e13d451888ab0ba20d54859886f0eaa283c513825d0c3230f202fc35d06be2a2453f805f144208ee4fa8a7704760f94522405f8096011c27a86f901161f344558f4b0c42120c53b805f14c613b40f7435f80964414023435d8096011c27a835f06ba22ac52d435d86be29ec2e885ad06da0d7430c8a1886db16b417d8abf153624f4844808a86bb0bec879886d0ea60d721afc04b05f60d5402384f50d521404859831b10da1d4c53981fd115608721aec93d14dd0c9e19389f88683012c2968046864f0c540258047220a283218ac3150a0a0c9c50143159526140418a433f8096440c023432b8bf222945c1837517b90c9e18d8a04862b2a4c18d8a90861f0c3c5518689154d0c3e3458ac085e7344c06a8d6085cb2e843b38e3f0daa3a8a165c21d05871034161912507910a4e025860f05250b060258b2f05f62c2a15fc0e101b233a2145c04b1631049e2778126849f140c0c086e909de15da106c34106e21d7c25b820c840718d41b381d1060e2424840824f0d76209c101426f83a23b52100c48704020e9a10bc48704033da416741f980962cd20f1c8e5087107762468c0c83b71aa42b141d98bbe177456e40dd885e121c06e41d5890e0b3a0d3c679087106960fd8363122e083c0fd8363122e3bdc0ee81db051608a209dc13b08f5012e025881c822f03e408b41958b320ba20c2c1851239058e86781cd1e39049e1c2812682671aa43578b1c80e30e1410e404b809601c2066c6810b09009e0138132813b18cc28883270e62071433485b50b0902063a98c0c80bf29b406b8a8a8097017c025808101d602940d28389019a028404e81e300de058c0ea8a4d14a6065416582c0832b2bdc02f4163832a017c4f689f3034e122c0b1884513c61a8448f41a580be03ac052904f0102017c02580eb014202740f1806f034a27942748a5504de29320d2c05f034a06540d3caf713c1069689e819513ea27b4071c31b13d5020602f9097209e087402f804b212e02041c480cd0c66023c7c680eb0122064c099849b01c627945298a2509fe2282071c19513e6038c4f041338612025c5e140e385f61f5c345885f10c61d4c1ff86e70baa406a040c21d00be425c827808113ea065452a408181d203ac05a8091026613a40ca84fd0936020428b8813102a3ad4191811d146e0c1c0bb80e3149504ce04884fd09d2017c24d80810a2e278c40a8307026605dc4f580e382060e14071408189d2126c172407b811e185a037c43510f9012e03d804b067e413c0d3805f034a29342a8808106ca04dc34686bd0c7e0c1c0758bd3162a103c0374081809601ec51b833f209e29444f282171426069452684ff09d2145c40988170fee07e43a98a4b05e622cc0a480cf0d1e10c437385ab0b5a16a44108a470eb2128c0408d26834b017c4f284ff09d2122c0d28517146e2054310830703b2292a0f1c0eb1f1a064a0ecc811020605dc09980ea834b13fc24581a50889012e03d833f209e069c02f8a25042e012c0ff8305061e0d940ec81e3126501ee19f904f09d206544f8820100f6085c4ef89ed04ba022c15f85150f9e1d4c17d831513ce128c70743158b5a24f44f542bf832a0ce41f842178656069a03dc19513da017c03d89e084030cfc827819513e2069c274805f089a13ec70189df04020b0419c836c840306544f881a700be0cfc8278e0313be097427d82bf062a27cc0ff8c451265069e19f904f09d2069c528910714aa1744509837b10e21fdc10b41a7867e413c0ca89f113ea08040d3835d13be2ea41bd435d832a129c02f8355032a13a428b8315102627cc7598be30e3e1aac4f141a780be06544f8833f209e27840d389ed00f7101c03d41a7832a08044fa84e900be0afc28b8315102627cc7598cdd10ae069c4ef433fa12e017a195ce0300bd03b635880ec8637121c26d431589e2109a171c71909ad0b3e27786a28593140483542c389060f02045c33901150a4606290fa83c70c740f1408f813a023a13fc50d159909f616782c88497092c001426f89fe122c2f441ab81d603a40d5817e84b303a42cd80ea84871a3c53a4061945628d4030904a847b29f453a8a4304771a3c179841483df1a3c5ab41d589f613fc55841d38bc618c20cfc1371d9104a606385c4824f12cc86940e38fe618841fd405f903a074c09481ef01c6292427489e509fe060402f8a2513fa0cfc5bc812714a62ed43748859018e284c1ae81f7033e09c451b8c2505960c6a093c1ef03a604a44f289fd00be28945bc8735018e2fc4509831706ca0dcc51b81270635074e0f78a5503de27f45bc80c7142607dc06080e3149213a44f284ff0302017c512833f016a0d6c51b80eb060e02c4020817f02ee120c08e85170eee0c8a0ccce7f1c960fdc6a6412983de038c5248a5113ca2de40638a1313fa09640cc85e103a6292c12c85e109fe0754094831b0b4e3de20e9c4e913ca13fc10e823b07d50666063835e81c707bc4f284ff0302) (ReplayFast.packedGroup 6 0x8360258a3e8417012c53c41eb809627ba0e8c04b167d06ee02589a88373012c575418b80962b9209dc04b149d04a60258a708193012c54040ab80962642054c13b045501f60558f81157204a40fd8ee3111201f42c98b8901ce08ac0dc81e70b7a074418c8fbf0aae03ac05480c91d9e062a054ca59026e457203ec0ab1f022ae40fd8ee303d606ec0dc820b01d6446403e80a90316127c5c8418b8c222444322818a841707ac7c08ab911120ee43fd84210c8a1cfc1de41eb81563e0455c81fb1dc6222411587930ae2031c0f5420394a207be0c689f083d707440f583070c8a1cfc7cc897b022a0e646d541dd822a04e425541a98bee3f520c5c04b015a062c0d48979031a25920d4c1a9031a0be44b8896b12de123c34586a9119d06a64b48989130e0cfc4c1418b809602b40cb818b1e8e2ad45508aaf156e3dcc77684b48157222406388891f0202ac1a2822103a207b40f48ab903520c1c17785a7009602b40ee819712bd07760258611066e07bc056868b03ba080c0cb895c8407012c05685dd032e25520f7c94d145220cc51841dd80963e5c02280ad066e1bf442f87530dce120c24e848f12221914601873f0a4a29720d4c5a70c22294c5288a49144a13c42ee824d0fad0696529818d13e502ae44480891f0207ec1b181a9034a08a447a8043041e02ac7be8bea834b17542fb8013034906a67c0888903a207ec063801f1ef63e5c38181b902771e4c2b481ec825307ec7e08ee8824f1af409d4125893e3f3a07ac41d0e65039e2b4879281c70c140be40378dea1bdc01b40a78bfa029a061c04b150902e615f82f2813b012c50d409b88363eda040c04b149e0096025808114f20204012809b220a28b453e89ed06a6234c15c8a7b04ae174c50c409b81020094516809b05f61a1c29684a514de296c8818a7b0f2a049204dc025010228b417d8687067629fc53e89ed0a0a1a2c0c0809b1432027451e835b041a082c16c409d860e03a476781d101d607a40218bea8137095c15c4081804a017c040804b008e0d7404d804b17360bec800833b150627bc51f86e90d161114138820d1fde1eda04dc04b008e0d7404d804b150627bc1a988d304062a0204dc04b008e012c5de804b05f62a0c53881a91435020602f804b06ba2a14280831b14e1017e012805f0136027417d850b017224ac882860f0186279c2bc830f0101030e1a988d3024a08f453a87cf0ea608ea05cc02500be026c04e82610c92082406189e913d613b42f08487017212944f381ef192a1d543ff40c381364414012805f013602741a981250f9e1d4c469860f018608ec11e40c391a629d205cc5210c16183c1878e9a813b142c1308a2b090e02744959105144e28cc2d685df0d1232ec266885f10c2288c3a9875506ca09ca04eca2b0c92082451485e1013a12945138c951082216c65d91051465027651585211466182c307901c8137009402f809b04c2221c17d89f506a604943e587cf0f6a1d4c2228a4514ee121c34786e703ba169c5318307094a05fc1f082f10171026e02f802504c20cec51a89e106aa42cc760886d10de0bd440287a1144628ac164811d030e24040948a0e80bf009404e805f0186026c8828a868137142c39c909501363f2c453848309ca20bc4f98a7514c207bc3fc87b5088a23cc52140c380be0bec10480e313e20d4c0738483094a0db45398a5f085e1d340938093018629a2073c05f0d161be417d836d14e6183c24383071c75038e17d85d30e72425404d848309ca1f5c42288650d421abc3ea85e5110a284204ec02500be027407380f513ea140407140f581ea440c54540f58a06221c18d82570ba2285a04ec025013a017a073c3271511027604e89f5031e27aa04ec33b06a6027407385d11441039e17d82570e9a29da04ec50306a61a2c17d86a911f2438c27280e680bf017c285809d14663f2c518409d8df228c439c860f145601863448e9280bf017c51991031461017e19d8a3513c21aa4030402581ea0274012831500be29f453f8a0513da0d4c15c825d1c06286215cc2fb0e9a29ba07ac04b00be03d454180f5013a009402f8a0b13e6183c53a823d0476214c3ea808b07ca287a11dc68f090e0bec0ee8eff0dce298435085a7094a0c1c17240f5813a192402f80f50e8e012c5038a710516133412e8a3f07ca286a07ac0f5004a027402f823a850b280c26689fa8477183c11d857913ba27ac43284cd0faa278c04583e513bd08ee285828504760872142c50306a61a2c17d84a50a3e13943eb88d510b2217c75a875301d203ac05a818908a6169c32883e101a23a2a11dc68b05f612342d682b90dce2134429885b0faa415c7b98285011629940618a168103217c246808081eb0c54506809d004a27d41a982fb14ee08ec3a6825d1441027618a809d009629e453f80f514f50276025805f013a2a0c04e831500be2a1c07a8a8a813b009418a805f00960d7c5408a07150a012c4f7804b212e2e9c3eb88590f6a111451f83650f8a02743508a5d091a21121b6ca73099a29021afc60f0d160d7c5068a090e723a4a1afc2fb06be03d453984cd051e29043508365060e03a4075840f014201ea1afc68b14ee425c2778487074e29b442f8e790ffa12940f78a62804b017c5198a2d009628bc02f89f913c20cf43078a2b0d1213bc825824f10be)) (q (ReplayFast.packedGroup 6 0x9be1b1826e870b34c40708e1886f71cec3614339867228c21bbc069012e40aa1b9c4a102f10206151808086e30674107804713090cee19d80ac86db000419741e983e642340f4436b82a205746ba435f8d16090a1adc15119e50cfe29e871c867704540b543398d161a3c5a94337894a06aa19ac4f5008d0cce82b8128865f13cc1f4844e85bb07b40f982d305b90cb62d88b96865338a471783bf1a29025604a81d4864f17fc4834227868a08ac1948226863b0c0c83f431b869a21d454f43199b6a34540ac8e3085770aec85583cd0786398a18ac30f031a2bca15cc2b913d10c4644d904285f313d45b342f387660ebc25542f18f4a2d6a10cca4d1426086452a42e7956223b455b42e5831a27b447689f485c73edc82642b9831a292202fc05f169d0a3e3478310849f132c6ed41f7804a2bca0f7c4cb1ba1068e250818994a229ec02fc05f03de26aa02fc9f10292017a049c2b92165021e243842f13a5017e064805f09ea3d2c241805f0192140c1a99105010e28c44d58a731512129421786a92166297c435886d0c42201422c82c908ae290408e839d060a14240498a690d3613440bb4093885e13b41c283330886040c4514087889a0a0c01289aa80bf2a1c06489ab051e0bbc17a8a4114e6113401280bf143a236419e850306a610bc24384ef0d120e9c0c7824f10b2217c5448eb50ffa0b3c221810320fe05fc0bb805f0126129408e81f714be19940c481a3070a0e1c35286ad010e170c1f3428f889a0094281835306da0c1413b8a73074e063c147885915121a8475a836505ce047482c410594620414539425d89ea21e2110c193171107460e8825d04410b660228ddc85830b8c0998b3c855314944ed851e850b2e0458b41fd8d1213bc1fa41d593ba017c16c894880bf280c369805f03aa282439d8a0b0e7228344fe82c1132e1c041d3818f13f6216450281371d66128483286230d422bb20eac9fd00be07541428a0d061a0ce44fc82a910da1d4c0fe42a98a0a0b044cb88570c4642cc4fb86a10d56281429f89fa83fb0aa44ff81d50da6017c1428a0d0582265c17284a1140a1aa41b581fc85cb0754369852d20e10aa60ea833913f21b4c02f8285141a0c3432482c1132e129452c8a05216621b450188050592116408e80e313f50a16369873720e227f20eac2c1132e1b4c02f8285141a142c39b89fd14160aa44ff84a51256147c5008a031102217c43287fd0faa075424889f683ab017c3698737141627f41608997124214a404589fb05de27e449c817f140a040c0ea42a980be1b4c39b8a0b13fa142c32482c1132e16b45018495074e1a2442f88610ea61d5436f86e70d420bec17a89f913f60d9405f87330126184432c4285850a2804172836113fe19241608997140613b41c282f1140a42cc188833310da1a0c3478689020620144fc8a0b08b20d1c15489fa85e31b4c16089970e32017c4ed906485cb1c6432482c1132e1b4c2528a0314b20bc2142c2c1132e1b4c2799065050a0b944ff84a514060bc61b08a05216621b440282c1132e116416489fb023a05f44fe830500490b961b086d309e60b044cb9065140a42cc43688050d52141424680c714060bc4434428580be0d8436984f30582265c8328a05216621b43a9880510d6216c35487190c920a142848fb908ca14ac76b892b1bb20fa424189ff0002280c1bb85ad03fa1164825868f0d06332c17789fb141627e42718fdd0ed50a161b086d309e60b044cb9065140a42cc43688050d52141414280b505ca27fc24681cb14060bc61ce903485cb0d8485988710efa3b9c4fd85050312047416089970da612947644285908e1b4a02fc9fd0582265c369828505ca281402f819112910a1614282e58da60b044cb84a10a4a1b4a142c9fd0582265c3698a0514060b944fd828508b2282c402910510da10ca172c30504910b660c889fc858306344fe41218242450c15cd02305910a9627990ce852728042ef8a6a845b08b454785df15790a2e5648aba845328245ea8a688133002c04c832f063a004c2ea82290a65001e1968007054909561f082ca83ff34b40a88dc483f30f1c0e0c16702be33ca0d6c7410515043e2b685730cdd02061a283350c0e070405082b880df01bc0878080826b03a47c6802700f5043e7c681ac809b0284026406f811e01bc09a850d212e011c0bb84f9021e03a407580c50142064c04b82a3086a09343078e931f5e1d041ab827f07da245443f410f80de04d45e9909702ee20f40238747021e0934307828b0526397c1b782c10a9a0e140fc410f80de04d40bb808f012e043c12a81fe835b009c3484139877e37ba037c309010204d42869097008e03ac074806f0142031c0628691054610d416c817521fa04e427c832d179209fc1f6841d1f5206b433481e7020106b62fb8223035a07b216cc0e9018a01bc34884350546425c023817922760b641d886b6857f000457e406fa12e023c02380eb01d20284062802b054601bc15f88bb05b204047e1874703ce0f2c10e42d9886a05d427c8ad0820310d487e8101063208a215fc0eb0142023c07480c5005601bc0639097008e2dc411183071e3621740f642b986323132139c33d20c5012e2778128808f012c02340ad809602b2126c04b161908f60258ae08477012c4bf422180962bd2107c04b1505) (ReplayFast.packedGroup 6 0x318422143dd8a4a04ea1e8c4a100490f364928f4a87971ce445343c9949627ac0c8895687870f0c3d589ea87871eac4ab819114950f064aa807112d90efe1de8191177e294a1dec9570d12257a1ddcaf3061e06444bd43b984b639421dac3b90b5d0e2e1dc838a875f0ee47ad421d8772390a03ac07504390e7e24e821c80e701cc10e4389891a08721aac3c304390d361dd821c866b0e7c10e4329879a0872140c4870501021e1aa8086863f19845e641278a1e049a066c42d0199066e1ec8834832f065c0cd42859fd60a12049c35501250c6e0a481dc81cf197407340278042009a18ccfcb008d0c461cc873c85ef421402342e788e219f2003c31f000d097612e83a685cb0e6489942df806e1f7a167cfc30195055e0ab8318855b125c10e42a79462104456f428f9ad60354694428b83222fa44f4407780ee0872140c423059e1a24277830d0ffa41e2116c22d051509fe4e085c884fb149c188417b82f602b213dc2230c1105ae2cd816a84f3032c210866c843f165c10cc09b076d07767cc819b12a105b60be86fa82b7064c5cc415982b21bb46db415782b605b40ab41a78b4a1664065413986520872087c177015a0bdc31d400f801e028407540f7883e026c0d340d7883e020604d904c80bf017c59b400f81d60ef4023907d066a0d2400789031e0e1cdc04080e9018e043c455889b0272032c5b380d70b261194323869d036e2d9206bc0cb0b4e035c056804720fa080c0c080f7038334b40ae8d9c81ef011c19a83491e0e1cdc48186830c9a070407b41819a2205746c24139866a011c44d8f4b20fa0f5c210811396de0622087c047066a03a47a580c50546020400783bd01ae1bc408780ad022604d604d84aa82270874023833506923c1c83e80cb112e2d9c6ec820307120574688864d1a5903de02380f70431043e023833501d203141a4800f12060ef483e9065026a44241db8f83019502060748047066a0d240078903077a023c83e86f1018a01ec15180f9083e032c04088ab012e213a040c081008e0cd41a4800f12060ef406282a30de201ec07c841f0196142427183ed1e9604542558693079d03de18d82e4810303a419a804720ca003c1de85090de2031403d859b054603e457e841f04fe0fb408a80cb0b2a1cf2007c3c70e0a011c39b800f01ae0244111827b051e1754009821f0c020ef4047907d066a0d243788081021e03dc1d7802b01f2107c07440f7815a004c28480cb1f1a169c0158115226203dc5b582a709c60d3417783e305720b9417381811496293452a850317e5043e104821d01d2031c03d859b01f22dac20f8369021e032c15885bd0b3215f467b80030aca044c6f681391a15044e3b981cf1d8a3472040c0470e0a1cdc2ea80130c02023c19a83490de20454059811322621bec13c8081054e03a4063827f04fa0da2007c047066a3f34111808f06921c140ee82ad21221b7403d800e83bb1bc419a8047077a1cdc3828091044609ec14785d50026087c2f88349076a03a47a581dd11360a0416f893483bb087425581dd01360c2c17b8328876b01ec07442df875a0f3c065428f8baa1804023808f01ae41f419a8349115641941e090d9220a3e3410e870500564244012828f16062c045508aff1612450c81e8be6851f08745258a4d13ca0a3c52a427b808e41f419a82df03463d2a007c70506920ab413d8935076a454400742df81ae011c83e83be85030a047be87e505be1b121e3d0d9008d0f064558f4b02ea07a21dfc20301590ef606b83bd0c020e6a0adcd2702b633f21dec349008e035c7cd8902874f011c8af4399866a13d48af438982ba34aa165cd8f02ba346a161c6890d162c420edc1db12b10aee2fa81b5006e3f9a11dcb7f0369043e7348e51077e34ba076c10f2085032e1ee84a9043902f61f485090c8a09ac0e5842b019611b2055c0bd1d4a02ac75540bd817a1b2c36b8ea0817b3a9c3668e9881571b4474f406b915202b2002c06b03ca02ac0028131017a03ac0748089058600aa05ec0ab000a03b40f282d10392047417780bd0476419427284f506120aec4a8897b155a0db442c8eb30f6a0e2416589608713259c878896485971414814894e8577037c0688254847702ac00281e5130a0b2c06f823b12b502f60558005026203b40f282d100d60aec01582cb0a0e41a41c480bc8597261406f82c3973e0114165423b811208ea15dc0ab01da0794168806b058603b405581e505a24024044866901be0aec4c242c3858608ec28383898fb60aa21b6cc1d12bd0b0e78d859f047619a415dc5070551001605581e51eea00120cdc18d128d00160cd82d100d63c6c05581e5043a0aec1618c1108de0db47ec8765000a0e542df879701be2612002c00519590db60f2821d057602ac23782c305a23f643b2836d0729066e05585a50b46167c0cd436385762f0211dc0e922bd03b605582d100d603b478d8fa9104640fc8a340ed83ca02ac7ba826b08ea0aec10e40ab83ca0b441b188230e5a0f84055826b1716174411d915e815702ac29680ab0a4a0d8c0f2872d07c202ac076873e8477142476b823a81db142439682d1104607943ed857301da24ac11dc3ef073503b6168814081570d8c168882305a20724177819d0ba2256408e80ab01da08ea1b1c1e507be0d8c10e438786ce42ea1b1c1e50575)))) (q (q (q (ReplayFast.packedGroup 6 0xf2210fc14d1b8d083e69784d51cf1074603b83dd1a2105be0b78d211a163cdc696416f96c60d444628dee825b34445b18e0c823316e408c812d07e60c2405685690862087c2ee856b0ad20b940d2412d8b7216dc08c80010ad615a417284310ade1d1c1f98e8f197e386c2ee823d03a2153c5af4119886216e42b685690ad60464023824d1c2e3a2c189864d025a3a4208cc56f0006083c21885b900e215b42b4856b0a0e0dcc15b831307ee17742f0844708a60d6c0208115023212840b78c908177003c05d4453961e003c569435b86b60a345b18cee86e7083c21885b900e20fcc2b4821f07ee17742f080e9084203046a88373022a419427a8a7486e70c5c056906506e613d44ad80a115cd0c5e0e0864d0301083e21881e50ad216e41078047062e087e69582b709aa087a18bc5390a7a15ac2b48047086a1b0400783f30ada0fdc2f085d7062e09746a988ef10a90c5e2b58569008e10d44818e9d0ade15b4229864d062e000c2c785390aa6068400d87811d8622bc41086731b8e44e418943179bee0c7c063831688a7000c0d0801b0f0237ac2a9858f104219cc70b420f841e15a42dc844b056f0adc732420f841e10c41f980ad08a317740d2444f96c6262c685444799ca2d8c6a4420f886216e42b7856d0ad215ac225820f0bba0094529420f819e083c0b98175088e366c001879d0625083e1078d23069a34da225cf8d10a9111e6808b631b79110e6e181511a5510d639b8e9c88670ce418944318b6e16e40388a72843f32bc0008e8f1cea146c0748f8d043d0ea61d485911a162d8c6f6442b9b92054469943af8842032a1b8ca4d031a27b21aec2b90bc207521adcd95051a39a21abc0711c950d465b18e66869f2d8c6dd43339462178457f43139cd234bc5b18e50833f12840cf42939ada061c0b2427396d234aa137c6a92166410436f425786120092121c243146508a60c38db4841f13545b18e6e841b01a4060841b012e0d5a105c5610ace39320f5c003211600fc68e41d3875e24ba0a1cb85028602c20ddc22903aa1784149419794a607640cb8ade835b06b40ae814b1a0106b61ad8d7a832f177c0e98a6882cb39d4732911d1b85027604e8115015a05940ae8d9682cb059426a83291b2220d46cc41299cfa395426a8d32813b012c279809d015a04a40cb8129013a06767cc89508253012c279809d015a030c28d80e30572395403880f193d6063452540e39fd603aa061c4c70992030c02584f3013a02b40718477060604b44eb816b01d5038e0258525098e1af43b482a91f4619841b140c3809613cc04e84c7099211e423d86bd055203a42108bcb060602b415c839f018601c44f5818d0819030e6dc81531c5502fe19b8e0e813b012c250813701c5012e02581d522be01bc8ae404ba2be012c1ae8129041a457405f804b06ba04a4106915d013a030c2a68f8d01e204ee06080e881e3025c078882b01d503c6182817681870e9c09d80f1041d012e061820b019204a4106804b013a223c0f581bb22bd012e09d825706a2012c0ce8984809704ec023820f00962352061c2830276457c02380c3013a095c0d640c3a2ba04a4106915f03d606ec09b80c304e6216475990f30c2209ba139d15f008e0ccc107420ba2be04ec023820f21aa07aa0ddc283027600940c681ba825304a41b8419d832207aa094d15d0276067410584cd025106760ce813b05ea07ac13980c9069e120c094804b0ec61c040fe825701861a84445809c833b04ec17a819d130a10ac189830901d603a41ae80a30112256c0bc8103009642ba189c13b03d61534189830906b910ae0ce81ab130909ce09d82f50bbe04ec130834f009609ca213cd3316c639b2211c069043d105e27980e901d60194329850907d2060c7ed4415a23e1382207c6771fa509fe4e0827f13890c5e18b9036881b292c0388a4887f70ab41fd44078f560fc2200cd4b19ca0ca46a643fb80e2347a1f6c0411f4a3e5a1eec0d919cd0e160678385094a457a1c2c19d094203841f8838507f634cc28d83ed1a560ffc3268b131a5a34a41ee8d1d00e2433c1fa43ff94a206444f843ed81be02243868d1d00e20fd41f680cb0e5a01a431e81cd03d90fb648285691bb2072a1c2c0d901c20fb467385d30c6e0ffc88c838487ff0fc42db890503960fd41c980711a390fb6067892d07da0c1c1fd83ff16e63ec406f43ff819e005c6d680df190e327c27985fd219d0fee06c80e119cd09767298e6b16c634c20f0c1e104b90b3e0f881f30e5a0b3a1fac0cf07cf0f9c52443f1819e0f221f6c6c501c20fae0c28d30870b1b140c28384875f1abc3548b2a866f344426a8e06856b00d42ac82b5015a1d6c1f9833682b7056c06d43379e0a0eba0adc74b0eb101362338732804f0d140db8309004e0cdc88d804d02b50f9e4f4819112a90f962858ed687c70f8c6e581511a710f8e0b481551a090f86757830317650f7e2f08be0824f10d40934217842e412a1a1c34303a90f762b68dd8861b292c0388a53177e13bc241844d085e12ac22187f90ffa3acc42f830d14aa0f7452584ef177e10bc22187f91d661ff442f830d14aa04ec39c83df0bba2942186d0b3061a1bfa1eec13b07ba120c2508a4b149a01c4276842f07c2294c1ef85d50bba29447e686331f4222f43f043e1a20a04ea1efca4b177e) (ReplayFast.packedGroup 6 0x1e043c3828910721efc0288d2102ce0c02028c719021900f62b78079011e000c28d80310e3216e400080090ada15a42b58051007a0e74064807706261e0441c8109021b043408c87230d9e0972086c5c10b1240ca064c03d073a16e42b68009027100f62dc856b0ad215b4004800100f2023c28d856f000601441528031086a16dc01e8c5b1c6e38bc0ef84231b6a358c0c3822d029a36d405681511a2900f62dc856b0ad215b4004800100f2023c28d856f000601441528031086a16dc01e804d1c8e39a401f8f770f0e1dbc0648149077e04341dd822d2252049a086ce69021a3652064c0ad02ce3482026c511084624142108325009900f62dc856b0ad215b4004800100f2023c28d856f000601441528031086a16dc01e8d711ace077c6ac8153015a128442a83bb077e007c5d9822f045900f603c808f006216e42b585690ada0024000851b0ade000c02882a5086a16dc01e815701aa03220abc1df0ad215ac6978cfd02a6061c056822d029b12840bb88550776007c093c295038500f60f58077007a3482028ccaf1c6a3934745803f1eee1e2417581271cca108c6b680511a55049e1ce8072817702ec064c95d12aa17744af40bb85160fd41ff85dd14a5023e01880790ad615a4004856f0ada16dc2dc8553000602ec047814d03d604b47bb878905d6032405f821103a903267268e75056634aa047c0c9006200242b685b70b72008c1d98157011e380c1108b610032049a0abc5b90ad615b4096856f0aa600242db8569006201e405d8435082225ea064c5b90ad215b40048079054a14e406480232272055c0bd40c98ada16e406489050045032600485b90a721dd442a913902d902ee15284350176101c7248e791c62329c0648a69067201c41a283e1166e0bd459140c98006082400d87890fba1e1441b8e311cf20a2401f8e75194e03241c686cf0d1239ec2f387230b8239da064c5dd00e22ce458782f5068a0f8459240bb854a033c1ad40798b6e0dca018c56900f214e42dc80091c6a15b4726856f000615ac745803f1eee384c3c482eb0db634ac0708b630062059203cc0090ade15b42b4856b0b6e01e406480030e8a0a9439f82f9049a0b94057815903160a2414380bb1b3d062e05782e51c6e02ec464415982b20f441ae80ac82b30ccc567413d8c9a0422064c5b70e7e14b402540798ad215ac2db8079027a16dc06485b9000200242b6856902b2146c1528c5b1c5229a403881390846077c6b1822913d505662db80090ad60a0c0648f4b1c6e13d419c414d9c5238c426a8d14825b083c72840798b6e15ac2b4856d0ade0024001812d14620a247288e1700f208441b787850f4e09b40708d2e827b28c4096c2e50e7d04660e88d2c821708dc6854109825a381a077c4271ca901e601f801b052e3ddc70b82111d1501de00181eb06263ddc09c405b8b6e03242ef8689031500f63c18050807300cc01c8170801305340f2856f0ada15a42b585b9000607ac02d800900ee0c4c03981710f021e247618f590fba01e40848d211a1633bc077844f0f821a6401e8173056208cc6738119027904262dc856d03ca05342b7800300b6002403b856b062607ac2b4807302e21e047618f5900f21e243ee8b631b2a08f401e40799a3a37b4723805513160ac41d4844d17161abc12e407780b600242b78003029a07942b685690ad616e42a981df00ee393468e8ded1ca236446db82111246242c729838508ce12aa03bc05b03be0e7400484830ade000c2b4856b0b7214e407780771d1605940848d9a80ef079402d81df01de042c004856f0ada07ac001814d0ad215ac2dc855302e208443c482eb0fba01dc03c8149047a0e34255846702b2110410f41599b0235dc4918da0821701540298db080ef0e1403b82f3015903be02d80090ade15b40f58003029a15a42b58d2b1a5e33bc67e8171051a110407787870ede042a02dc56f0ada07ac001814d03ca15a42b585b90a7a154c0ac820f00b634ac693817108761e243ee823d0719016e0ac802309aa37c473a81710f023b0c4628e77084235a402d84610562163c73d8f9d025105660118e491c9a34746f6817104221e043c48ec305d6231472784211aca118480c858f055a394c3b481588047008c7248d1d06aa391a011c02309aa2d8c73040239a420d34693400982ea008c17e856f000605342b681eb0b7215a403981710f023d6476180ad095e00242554073856e3932004c44d03ca15b42dc80091a42342c03183a8801311342dc80010ada05340f28073046e23140e883a9191a39b428d81511b7611ac004825d083a163c40d8d6685fb15a42b681750b720bce15284ae846f37b45b18dee83a30d44727402382ea15b42b485b903be008c26582371bc212ba011c56d0ad2433c2dc817503be0004056802303a1094623184ac8047008c5b6423782ea02b4257851b085507460ba80ad03be15b40a681e50ad216dc2dc842305e608dc12880e90886074417e895d0c9a393a17ec5b901d2074411e8976829b07942b7856d0ad215ac2db85b90aa6000c7038e17066e383c6f58d11025a077c6d981091b0a05d40a8814c85e71064255414d83be36cc7098e07034226ac0a68e190ce6163c17e88af0bb214da0a6c2f30a5d0426220814d02110dce1d3874686b702bc126c24b03a908f608c85b900e2)) (q (ReplayFast.packedGroup 6 0x1e2a05cc17702660c1457980b882671b1409982328173032c05c81db043102e605c895083b7032c2d0827d0465034e00880ad039e0124146866303b61cb47c683b70b16034c07541db839e2e0433180ca80232e040e7865f051a198c0ec82ad04ea0c6c008825b03fa294c1028b330d12076c2b880830541081618d81cf051a076413a82ad0cc6197c5c0801103fa294c12d84830baa03c43448cb700e2217c3fe8449020608120fec25b0906063421289eb09b2120435082ff03fa069212dc5d50026000404d80e8840b08140a5825b1b31004600881d8844705740a58d02839f2e0415281cf06d2032a0e7c2a5039e23f406541db9d060ee473441cf854a0764156875d039e15d411186050602032c06f8ef500de07442cc81e704ba0ba4212870903b5073e10481d9054a0ab43ae80cb0ad23bd403781d10b32181412e84250afa33dc085870509b20c4c240835712221e0476186af039d0d5e0f58ff100050a96152823707622dc42cb85a112220c040b2827d1d090a960e882a517020f9c0b28357079108660348218854b076413a85d50002004c15280e887ab0ce40828d9e854b031410c41d99702105c21a81d90ad23bd40e88b7107ea0bac1ea82a5122107665c0843503b2105e1b48416886b198c20b42a584fa0f9c15283c900e2396a218c72d03d9109e2808c290c4642c454c441992960994509441797020952035c17900d5096e6ca825b1b210da6331823703a108b6116818d032d07760ee8b7484fb1aa4118c96113ea064452a41d9879205641f383c3162601c472b417f87ce0f24038817e82af055c1e4417f8c1e0f0c1dd8e58822310f40ec410d811a0eac13e408d84fa165c153814d03a200244668309064209fc0bf817d099e0a2c330811108ea256c15d810d011a18ac3138369046109f615390c7054e044413e841387b6008a13ec56d04f90f5615981d101ca2e8a1b6c60f15e604b2113c1d101ca11f2024c2a704fe0c841cc826d06da089c024841286db0c841138049054e0952113c2a7064209b420b8b811eea105c190883b019203441368b811fc20a9c0bf82ef04fe0e6427283f50566169c1ea866308ee182c350822701be25444bd86e1109a216c1b64417854e09fc190826d07320954209c6630ad22dc460185bc8093012441d42a587121eac537404b854a012a208cf090095102674e804a80f301e402543cb8796012a1e6c3cd00950fb61f6804a880f105c0254027804e012a1f2c3e5009502f605e804a824b049402543f99bc2012a1bdc37b00950cbe197804a87ef42fc025427d84fa012a127c24f00950fd6834804a83df07bc02542a98552012a0d1c1a300950f86453804a83eb07d402543dd9156012a1e8c92d00950ece262804a8753239c02543a791ee012a1c8ca5900950e3e481804a8397072c025438d90d2012a1c3ced700950dfe44d804a86e72274025435ba206012a1a8c5d300950d36870804a866f3014025433386fe012a196c53100950c962ae804a864341940254301a20a012a17ec4bb00950be63bf804a85e7425402542eb8a42012a15fd0a900950aee4eb804a856f149c02542b59f96012a159c50700950ab628c804a854f12840254297893e012a14ac50900950a46252804a851b1cec025428b8e72012a144c50b00950a1e39b804a84ff1494025427b8a3e012a13cc51d009509d628d804a84db13cc025404f809e26aa0bdc2ef023a040c0a7817a846f09d40078b7081e70e1c02540539b9e03cc01e404f8096014c0568279024a03ac05280e9016a14247d280c7018a072c02789a7133208dc329861101963114624826d071e16fc21b882c80a7012c056827900a60f5c7d24053809602b413c80eb01d209341e980c7046e34446248e071c22105c6d98053056909e602580ad01d603a47d280c7009e08dc5898e1082db012c1f4816d009613cc44d87b308260324853426d935e14043f881d4849b3e940254249815a08f602584f302da3c72027c0e90c92031c02580ad01d213cc06290e102da194c0c1891909560f641eb90cf039615a402785c6846f192405680a504fd08ce7298d3116d23a12117c3c51a6108ae02584f30bfe246a114c0c901950886412804a822f045c271421f9e96012a107cfcd009508166db8dbb04b637020ecc03f1e55074600485bc8247048c0f641c3811243a203bc66f01d201dc07541b987d2143415d419f90aa00546ee4195819236b20c5c1531a2905b627983e90a120a4444d82bf0ca50596589815987fe25720abc07107cd05360cf804a824f0c1c00480e5032a16f2086c06f0cc6081419640e580123bd2064c04501d5023e11581d480f700241fc4079894a127c4d384a5015a12ec88189af134a26b40c7899e80ef034413c404f905a198439b80e71df202940278391065e039421b807a80df00246ec405b81a2032a028c57504f501362048320808f01547fc88c4807b00cc06d40319c9a39fc12d8e64801315a42b68047054a00c42b58e9d007a15bc00180090b6e3a3c6eb821104920142023c03d0ade000c01885690ad6457c7478e93008e08448ae806f00b606e201ece1b006300242b7856d0ad215ac2db85b90a7200c403c808f0a36013401e405194a60a9c2ee81d908222bfa026cf8d000600040748b15018e013478d8073021201dc18981390562) (ReplayFast.packedGroup 6 0x100c5c0412d808a410c29e83811fd603a400080650a820cba026c405056603a400080650099045e7438e6d078a34ca082c669003903d6145833e81ab03540d1407781d2032c03b8421002219a2079c291054e10c406540678a722e2c0f6806720121cb478d866901ea03cc0e940f5819e02746e68da51d4634fc4858de680bf017c58d8b3b047e2aca06ac03b01aa2dbc074842101963f0c07a81ed03e612ac07fc30721fd03d60b680e281ab00ec324808303a2165c0ca80d2818b05b4255403d8066000a01dc291022a0a4406a803d018a03d4074804f020a3444001831719de02e407f803b084207940b88d211a161e042c880630e9504161488105009d03d6027811501ea344407f8105820a33ba07fc6511a5103d60f380b981723452062c291007a013c062811501ea079c09940f585220314797811501d203ac01e80ff01ea032a07fc0890522013c2108b6f022e003c0e3822b01610316148803d009e03fc062818081ff0314148803d009e035414b815d01fe062208bc60f07a903fe07480cf00060c5c019842100ae365201ec0d5052203fc09680eb01d201e4044813d07a60f64064866f0cd20ab413a828d0c1e03d46ef82410616075c168802b0306107401e8117062a414a01ec60f019e0dac02b8033062a05aa019c03302e21e0c01e416b82ba35fa09ec2ab01d104ce0ae81671b1104b614881151e5a0a3409680790c1e0c54165815f19e904b607480790c920354148830b0b763cb41588669051a108430780c5062a349469e812d0b06155416883b51a1e0e94414412d844633d207fc291022a03fc6c240f581ea44b207fcf2d051a01e430780ff062a344a07fc15d00f103d684b867a81ab0a4408a807901d603fc09680d5195e0a4407481f9035a02241858f5300ca00ac16680fd026609d439f82ad123203d427141339a8605746d4412d852203a40fc81ad06160b442dd82410cd21084065912d014a19ea07fc2970522156c0d640d5852e0a4403c80c5035a156c0748079018a06b403280eb0112003c3788caf005602c407e832e818b0a4408a4079852201e4027407381aa031407f807281ab03146958e7f078a3992062c0d5018a09cc73f40d581aa34aa087c0b5030e043a06ac0c51962035426a8e7504ea3a3a06acd2b195e087c21180c51ada120c1c1804b0b2e0e7414980d5021f03a41e040c5818a043c110804b008a36b473f411380960fa41368fb70185043e72680c5106a39fa07fc56d072615b42398220818b34ac726810f01fe0de465780c481ff03fc2348442821f0ca473a40ff865239d465780bf196203fc080c45d065d03fe65780bf018b32c4061c221065e0114821853d0a7224ec21c40bf815a0a9c1bc409d845e39aa01fc295007e0e1c071409b9cfa34cc1aa8e6c80eb033c7328d211cce184c6f7403f807e095401180718b2e074201fc25503de09fc33183f9007e02b41cf80230896087c07882b907f601c40ae8151013a364c5a28db8807f07bc13f866307f20bdc1798023089600fc046814d025a0db418782430d160b0c2148701145500fe13f866105660dec441856b0d2e19e423d806d0c1e023405682830c92087c26587e10186432407580c1168a3f64651816b0162079c104839f04a6000c05f80cf007e06c43c287a704d208e473b403f80ea00fc68f40838b260742028c2b908a2080a018c0eb01d2022400780e301960144058804300620a9c21840318956020401840518112003c809403187321bc404d401d81d20074028808301c600c2041c08301923772041c01d037601440088072806300440184051803a09d40008051083e06ec009408185e202b2028c01d0182014400c90ac80a309d400084dd018a0202018c1bb0061007606080c504ea004400082a300a200ac00e8083107a03e420f80cb03a2034c07f8097206210ca07fc83d055a03e406580e516b9034e08c813d00e5020e00880c500a20074060802b05460ab413a80010106034c7f08135084a032c26c8dd5036e079c08740d3820212aa041c01100a20a8c156827500020a9c0bb83950106153c0698b6f01961cb420f846d01fe08cc39982ed03a5034e156807b0e7d020e0f380110225014600c8690803b031415180c104ea0044000801d005603f420f805103a203942cc8ddd00e6034c04181090c9a0462069c90f063a06dc0a0873f0a9e190a041cef30865014614280ca80230764008808301a6301c028823706d24474065405181a6301c041801103b2014488e81df08d21da45b88185122101460698083180e032c03788fd03a2166408c82090a862dc408587050626042411c81330f1e1e4479287a706ae01440f380df02720dbc1334133821604640b788c51a39034e041801103b204cc1538b8101a624440e780cb0ad23bd40e8825d02ea2dc20e7cb81223a077c3b48b71030b08cc0bac30104f9034e041801101a60762099c083002207640ee80d3846e0da488e82288173057c67740838cc6020c5c080ca8107076400886250cc600440ec804902e62e04065872d03e100460e781d9002202b402480d317020a341458663019604cc0bb80b90106183c1198305030904ce396817503e102e6024866312221754009828d051609d4241800102ee02e409983050d8a0614119413385de0124488828d05160eec13e82310a02))) (q (q (ReplayFast.packedGroup 6 0xa440118015024e074404180e5001201c42a28599039620d4010823702120164069825d030a042c08c823915e1008614880150046020c03881cb106a0394153891104ba06140ab8522802f039412e82a70059005614882a700460054065801701d60344167830901a9005e00b82910046059200ac0170522008c0b2801505220a9c0118f8d076e351411b8b6f0345005600b829100460594136829100020a9c14a80170042005478e81130e5a027c7c6863d0245008614880230306091c0b24017852200041538149195634a400b8dc10e5a37cc0108e850072023c14a8015109200d4725408f807209b40a482a70522000400b80211d0a32ac067828f122209f403480d704d6403a01cc1490522005c05f8e4b0072033c0ab40398522005c1538149017e392c694803500020084742872d1be621246e040219b8232ac2d08021076e0cbc03480bf051e35ac0878e4a802f005c7318291054e00e448883351a52032c7e18feb17020e4c0018d4d00e6154c10a808f1d0a2e2c15887731be60b4c00b829101960e4c153808f1d0a2e2c01c8b8100e63f0c0018feb1a9a08546948e6312220cd42a982b10ee637cc170883d02ed023e14880cb002e22c474180391cc60a9c48884551b8205cc3678e328073398c1488149019e384469480cb01d6015c7e180d10072000a00bc2a7195a32ac19781cb002e378c1a640179cc60a440a48d290196015c7e18003002e34a406780eb1c22034401cc03900e5005e14882a712220e346558cad065e398c065809d04fa115405e8dc1002e05bc1d3402188da0084875408d81ca020c5bb407f895600fa037c07f001e0e8c03786610046164c06182f7007612aa03fc39900de19841fb406f801e0e8c1cc859303a201bc1a08291052e00ec05682e50622104414f83030d260ab407580e9011202c40a1801916b630b2037c59303a20e641bf8593001e0e8c037831108221734143807f010f0a54154407f868e003c1cc82ad01d603a446b81c280df003c1d1859303a200ec1a04045816223bc7984007809a0a5c01d806f008a0e6c05981410606001c203406f837e0c0c0a0404d895611a4065804d1fd5019e0e6803b04aa041c33d4027851618cc66a402380460f2c01389e5012a009c011806f00ce0a4452a86a904fe0a343118a5310da20143a983f105020b240bd90c2804f01bc033819100de019c0678027073a27d42808087079101be046806f1221019e033806f804603ac14880e90b76009c12a842101a219a2033c0230796019c03780230b760a4412a838300fd01be0378027073a023c28086a9228621b440282130791023e4b4818f12d901be013839d00ce294c03789930a02021c4c6406f8796008a033c023051a0f82013c02305220912011c02700ce09fc037802306c6198c1b987fb011d01be013808d014609fc482806f0575028e046802704aa09341bc4095804e0932047c24b011d019e013808d012a028c1b1806704fd028e01182d906c50256046824d007e007c1db88550a720e5c12a408d85660a9c1c3808d139e22c41538835012a0a2c01f839506a2005c05583a90e520cb204ac9cf011a0e4c7f581a9011a273c4588835054e05341c98b7d01560a345c080731fd600fc05183e7012a1002051c95503aa178c4af408d854e0954153804900960dec4e7803f011a05fa03fc98f1312264c243842f1251009e153829100fe03cc12780ed01460d6c01340ed852a224c31985a117b1009e148839d054e009c076891081e701fc14880a3073a0a9c013835b12220a2c076c3e7079208c428080870619028e03f82a7004e244414882fd069a09f403383e904da0a54051804b046617ac2fa85fd082a22d2051c72d1f8607b203fc2a7004e2444148807f04da0bf41a680770396032c32f876104fa011404e833f208501fe153802706b62444148807f033604241c280a3051609f412e8535077a0c4a051c29100fe066c077407f8522032c1c98b81116220f47f580730522032c7e1835b004e000c03f8d291d0635347c3821512f619fc0ea407f85220a9c05183c51a5e1b2c03f811681470a441538e690d9639b403fc0f50139019e0378186805b09f448840278522009c016828d06560c62016c0eb004e028c148826d01d20004153802d0842241414a824707d219a410681830816138c07e817701e60c240b1402d805a03ac01380a305220b1413680e900020a9c324807f1f86065407690430816101409682ad0cd2173c7c682470a82138c07c817706120d2c033829d222d01fe1488027019601de1a6806f039500b61488027058a0bf413680e901d60a9c1ba90311f1a0d3406390cf07d20edc03f816a804f03a414882a701c601dc225813d062615ac1ad88830d2e3e3406383d104ba1524338860f0522038c153844b021203a4075808901de009c18f860d01620464039802d008617042c380030342082c3a88170827b04f414880e3054e01dc22580ef051a07da09ec2a70522038c03b844b01de1a0c14880e300ee03a407580890cc62ff483080b081870784208401584da030c0d990a7027a006400a82e2830f0fa414a8bbb039506166db834f19f906066c88cef16c636520bac35f14561a24519416f9fd63fb414a838d00ca011420290430a8214f444640b9826602e20b5c2950849027604e8e84827b) (ReplayFast.packedGroup 6 0x6e00d800519f9006e00180051a4e00e40b0800501d203ac2cd8cee800f0fd47914003804a00140018cfd0036001c68a800d029633bc181811480370bbc0c58024800f009468a8001052e001c36283ea800f33f40a58cef0602415469783010059000e001802504b202e2001c0050042001c07580010b76079c0f28d0b001a013c00083d903d6000c03185911a3a03a42cd8cef00361f8c10e401b8ace3c14792890d0715001e00680cb000e03aa002c021001a012c01c800501d6006c01880cb000f0344003403183ca079c07580e90b3600cc2c880570002033c845815a80370014025803f0042015c000803107b2079c001908b03ca006a018c03f007200140ae8d771b6603ac025802100ae0004067805b0076370c14d803c800b00e401f800502d236fa002c04b06c600840008005006209b421f4031800200341bf8140800b001415882d50062079c8454031819e00c46f8811f1bf500c602b8001019e00c2019c15d1b01006e00080cf01b61d6c7928db31b6e36c401980530036011c6e183f304120e8c6e2404b80960154012836280ab0034025804f0b760002025c167009501360078b4b05c9012e01f8db501d203ac2cd8132807f054401cc02504fe003402780ad06c619840e540319ff2262a012c079000100866908001001a03a4075802100f20914027402182a205746dd859b1b29000601280e900d2000401f800d004209b40058134804300e401280e9084200fc0188021041e00440824021807203ac01f800d04ea01340104039804a03a4000803f0096108c13a80388097009422580e900d205b401f80eb001a0a8c59480808073009401f81df00410096025803903a2009411b800d009e014403940258096009401c404b809600e601c80ca8097003403f804b00aa0ae401c823c80ab00e40068248809703a40758039001a0fcc056804b03ca04e40a9815f030a166c0c0404b801a0fcc056804b0cc601cc01c81090cc2033c02a818519ee054c09c81e703fe042c404800280ab03a4075859b00aa00341f980ad05de02e202ac0eb01d2166c00683f3015a00e409c81e70072042402586630cc2033c001805500e9012e077803981c600fc00680c4805b03c434481a48043016401085a7022e34cc00a800116d2395465f802d002a0172016c1010955008669980590002372465f8e87009611fc6d18b9d0336017c73680211d2a00b42cc82af1bf900b602f880d005a0acc11d8039090100860008cbf0336017c736856d002a1654072802d056608ec22f85bf1b5a3f0c74780211aaa029c00182151e16270c03089be80bf09b400a859700be094410c9026809701640778071002a094465f804b085602b2025c59704da012c1f4865d03722eea02fc07104da19747b7876080bb02b441e86be80b3026c09480591cfa3a1c1948d3280b30164159827904da20d202cc325033d0146101835d001e0142016c39d00b201dc1ce805d005a104a02ec83500b30e74016836280ab0e7432486610cc6070405c807303ce0794001810b04221f0a024c33d13da1aa44258281029e126201ccf6f15f100d60788a4d14aa04844f2402f868641c4529402d802a12aa005c1830016194c04c4029852a1d7401480ca8057039c1d740258106072a00ec0150499003600a802b1d92005401581790206008c00e82bf04da009400682551fc2139401f80eb06c603440d582ef224603fc5b78a31067229048498a868057008c00a801d057e09b400682551fc206ac00281ec804b005401f80eb01d200341b18255173e04ec0588f9b1fc203441bb401d802a0d02006c015007e04ec07481ab01d6008c00681790082007411a8097053201a41ed89c901a209b447882be803b005401f800d02f20074081802507ba0e645298a4b144a0374526401d802a00fc0f783f504fe008c4b98390801b005401f813b01d206ac07580230b360014032800d064204940248131021a256c1cc819301923cbc307801d15e6065c6a08de91d3639746ff8da700aa159c017401d8c1e05d400a80230376075474d8e5d1b4e10f453982611c3d003600a81ab000a00fc07580e90b3602d404880cf00460524183830903ce005c14483e505d609ec474860f03ee139412b80b70842294c2e88a1300be086c00680031b0e38740888e0a801b07ac6fc8e91001a34ba00bc0150046021a00ac023054e0a4400a8173003a005c07580e9060204b40448065059e0394004807103d20974084813900860dbc015812f0581005e1538911003a00b41438023002a005c13e8173023a05641e4823101260b24402886d2286109c5a38aa8805b00741cc820e802f008c1488071002e01dc41a401780460a4400e802d00e2005a016c2870119007600a817305220a9c011802d0072007402c803507de36b201ac015005a0a9c148802302e6007401a8058803b0b3c041807100ee007202cc023002a0a440b9805901ca01c4095825d02721b3c189405980460054148803900020a9c065872d00ba01b44e3911d070214e42a1814702ca0cbc3028f7b03320f9a01cc023005a1cfc156801505220d9403d80390196271c88e87690a72160201cc01502e60a44011802d0e7e0ab41b2807b006b3f0c0f9402d849e00b41488023052a10940418116805b00540b98291223a1da48188b0480431024208840e802b)) (q (ReplayFast.packedGroup 6 0x27940018001003600144f98007001a2f9457189950b4e005412a838307fa02440114007800600044ca8015049a27a2002c3010052005400c400382920062000c02b0012007c0008027006200541268003000a2c4c1c4800707320ecc17c8a5500220d848a1826f10de1a0c3aa838f006a004c1ef40078006294c2ee8031002a10344704005803e00c400a824d00060f741cc8a530bba001a000c00b00122c4c00f8031002a05341268a3700060d6400b85050d561c7c436886f10e21d4c3aa877d000a0f7c5f085d5005e00d41c7868300021b7a002c01f0062005400780210646047400280011a69005e00f8031002a0934001803307661a7c52980110bba01ca004c01f1426002400b802d00162c4c00f803100660054175801d14a6000c2ee84f1004900b600f8a13002e0024013803100660054175824d14a6000c2ee84f1000e2c4c012c02d20ed001e00f8031002a09341f08007005a121c73c80251ce9005e00f8719002e00c201ac34903a9002e0fa800a800300041e14005800a089a019c001046100c6000819c805f000400280ba800f0fc4003402d80020efa015c007000a0ffa014c005010d009e0008910804b0014042402381be001a010c0e1000d007e0c88006803700144f8401384c6001a007c0d9000d003613280068013097c003c00112a2006414a8005003e0004002895d001e255400a82eb12be220443287d510be1ec442c87b509e2004c003894706a600244a688d305f61a2c46a808b03aa10641b3807d129e09c4222909321ba244408181af02f2047440582bd0d420724054864280130014000894706a625740078955002a0bac4af888110be1ff4278801307920ef4006894f1272256476f810300110036002800112ba003c4aa888110ca1f5400382f51242238c4a58b4303a9001e0028001002a25740078955015e005c175801312be220443287d5001a253400383c9129e13344908911129607d40fd869f10f600445e7400d800a00044ae800f12aa006c00a801705d6257c44088650faa21643da84f106a602bc46a808b083209ac43d807d0d420fb40068ffb129d007e00a82a8803700044a340078002003c05783451ef6007c13b8305079237940038f950236047409b88fb12b2024c118401980020772009c001160d003e000801d03b9003600a8178801700141c84009802a431a003c01502f90016000802303b9000e1f38001800a0a5400182b5001a002c05680070002000c013800d001600d405640078002009c0c689eb034a01244fa4003801600040028007000609fc34f820f01d2003c0a2800907b23f8416e4009852a0014003800301d2003c1be842106620024065400f800603ac0748005000e0c04005800f16e23424068802b0d8e2dda007c00b000a001c180800301d609fc000803b001a050434f80ad1f1a003c0d68b29036e153c5eb90e516f6220c0168ea8801f003402880ac8007003c07480c701d6001400383010de6002c7c6800d0012000c0a0855b1f7604fc07e804506ca060c07d831d0042183c0e280cc8007000400785b3001203ac0748005000e002c14a800d00060d94009827b00d623a426781151652108413b873105bd004e1b280090602002c14a800107ae0f64014802506063c443918ead0859000e0758005000e0c04006800b015a000c02080a10c1608b40d6400381d2031c0008f8d001e16cc78d80eb018200140038301001a002c05680b100060f5c0358103022a22fc14f80131a121b1c1f18371034a03c43578201146d004e00280070602002c00680ad005a0dc402880f109123a6a007c0e9018e03040758005000e1bcc0058f8d0026003c00c8f1b104614e40d382290735006607480c101d6002c00c8303137606f405840198002002c18080eb01d2030400980c70de600340568115004a019c5ad860b044a172c14e81f2801f03a406380eb001600047c6800d0282156c7dd813f01fa011416b82db063a0b1c0c1802100760cea002c001052e0eac00283cc800f003400580ad000e03a407580c1001e006459480b10ab62e7200cc001001603ac07480c10026031c10784cf0666093c13f800d015a3e3400c811500762e7411285cb11d6050200cc9bb036e0c0c5bd882302d5004e00081ed0086006c033400f8016001c07480c7078e083c13f800d015a00041eb83d900123e8401484650d2e00b40288ea8800f03a406380c101d61cfc00783990de20a54154800d001602b40008013165202c400c855b16b6001c172869301ee08a4103806f174a0f3a003c00b001a0a54075800f165202b407480c10162156c5ad801907320214003841b009a15a411440138e7e003c3788295000200ec2ea870b039a172c009802f0ad20f5c5ef402f801a07cc0f6829d061500960058001001a045401d806a8017000414a8033070e0cdc0128f8d04da03ac32980fd00060f4c86780a5075a002c01881b5139a0c9c092802f005a03c41b881a50446085a019c00100060eb41368295070e0f4c8678f8d001603ac3298031064e06d419b83a10e7d00c637a8437065d00862e587a280372e5405840078c161bc40f184e2800b001c1b184130ada001406482b6800b001400d837f0001006e000800d0ab62722002c0e906c6104c2b6800111ba00dc173806500160cba001c003000a349c00d81550071) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29417 : (runProg 6 (evenMask 217) (s29417,get4 s29417 0) p29417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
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
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h64 h68 h78 h79 h80 h84 h88 h96 h103 h104 h106 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1950 u40 40),Z6366,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2778,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R Z166 u20 20),Z4016,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1299 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,Z6560,Z2241,Z2241⟩,⟨Z2942,(R (R Z7804 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨(R Z1434 u20 20),(R (R Z5601 u96 96) u106 106),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2394 45),(R Z6774 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4848,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6026 u64 64) u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z7219 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,(R (R Z5114 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u103 Z2022 103),(R (R Z6418 u40 40) u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2810 u39 39),(R (R Z7681 u64 64) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z285,(R (R (R Z4122 u14 14) u78 78) u79 79),Z285,Z285⟩,⟨Z1352,(R (R Z5236 u79 79) u96 96),Z1352,Z1352⟩,⟨Z2275,Z6596,Z2275,Z2275⟩,⟨Z2999,(R Z7832 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z519,(R Z4595 u106 106),Z519,Z519⟩,⟨(R u93 Z1489 93),Z5671,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2484 u80 80),(R (R (R Z6848 u40 40) u68 68) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4911 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u39 39),Z6078,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z7270 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,(R (R Z5134 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2156,(R Z6458 u88 88),Z2156,Z2156⟩,⟨Z2831,(R Z7726 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4154 u14 14) u78 78),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1383,(R (R Z5296 u79 79) u106 106),Z1383,Z1383⟩,⟨(R u45 Z2306 45),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3046 u124 124)⟩,⟨⟨(R Z561 u79 79),(R (R Z4733 u14 14) u78 78),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1507 29),(R Z5746 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),(R Z6875 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z926,Z4962,Z926,Z926⟩,⟨Z1826,Z6142,Z1826,Z1826⟩,⟨(R u49 Z2682 49),(R (R Z7371 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1216,(R (R Z5155 u14 14) u78 78),Z1216,Z1216⟩,⟨Z2219,Z6518,Z2219,Z2219⟩,⟨Z2871,(R (R Z7769 u40 40) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4183 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1406,Z5476,Z1406,Z1406⟩,⟨(R u109 Z2326 109),(R Z6710 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u16 Z578 16),(R (R Z4767 u14 14) u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1569 29),(R Z5980 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2529 49),(R Z7115 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3357⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5060 u14 14) u78 78) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6244,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2750,(R (R Z7543 u40 40) u104 104),Z2750,Z2750⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,(R (R Z5098 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1968,(R (R Z6372 u40 40) u104 104),Z1968,Z1968⟩,⟨Z2783,(R Z7645 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z221 65),Z4044,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,(R (R Z5189 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2246,(R Z6567 u64 64),Z2246,Z2246⟩,⟨(R u60 Z2958 60),(R (R Z7808 u40 40) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z483,Z4375,Z483,Z483⟩,⟨(R u84 Z1453 84),(R Z5607 u96 96),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6809 u68 68),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3197⟩,⟨⟨Z750,(R Z4858 u96 96),Z750,Z750⟩,⟨Z1735,Z6038,Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R (R Z7240 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1143 u88 88),(R (R Z5118 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6426,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z7689 u40 40) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4132 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1356,(R (R Z5247 u79 79) u96 96),Z1356,Z1356⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6604 u40 40) u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u60 Z3005 60),(R Z7847 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z534,Z4620,Z534,Z534⟩,⟨(R u93 Z1493 93),Z5697,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6857 u40 40) u68 68) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3255⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4916 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1791 u39 39),Z6092,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u60 Z2633 60),(R Z7286 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,(R (R (R Z5139 u14 14) u78 78) u96 96),Z1190,Z1190⟩,⟨Z2160,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2160,Z2160⟩,⟨Z2840,(R (R Z7741 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4163 u14 14) u78 78) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1390,(R Z5308 u79 79),Z1390,Z1390⟩,⟨(R u109 Z2314 109),Z6658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3050 u124 124)⟩,⟨⟨Z565,(R (R Z4753 u14 14) u78 78),Z565,Z565⟩,⟨(R u93 Z1535 93),(R Z5772 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3317⟩,⟨⟨Z936,Z4979,Z936,Z936⟩,⟨Z1833,Z6162,Z1833,Z1833⟩,⟨(R u113 Z2713 113),(R (R (R Z7376 u40 40) u64 64) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1224 u20 20),(R (R Z5161 u14 14) u78 78),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2224,Z6528,Z2224,Z2224⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7773 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z4188 u14 14) u78 78),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1410,Z5499,Z1410,Z1410⟩,⟨(R u45 Z2331 45),(R Z6745 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u16 Z583 16),(R (R Z4773 u79 79) u96 96),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5990 u68 68),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2549 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3382⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R (R Z5064 u14 14) u78 78) u79 79),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6256,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2762,Z7558,Z2762,Z2762⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R (R Z5103 u14 14) u78 78),Z1108,Z1108⟩,⟨(R Z1973 u104 104),Z6394,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,(R (R (R Z7661 u40 40) u88 88) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z247,(R (R Z4052 u14 14) u78 78),Z247,Z247⟩,⟨Z1330,(R (R Z5215 u79 79) u106 106),Z1330,Z1330⟩,⟨Z2253,Z6574,Z2253,Z2253⟩,⟨Z2965,(R (R Z7812 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z499,Z4476,Z499,Z499⟩,⟨(R u29 Z1473 29),(R Z5637 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R (R Z6821 u40 40) u68 68) u88 88) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3206⟩,⟨⟨(R u16 Z785 16),Z4897,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1751,Z6058,Z1751,Z1751⟩,⟨(R u49 Z2591 49),(R (R Z7249 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),(R (R Z5123 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2089 45),Z6438,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2820,(R (R Z7705 u40 40) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4142 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1360,(R (R Z5262 u79 79) u96 96),Z1360,Z1360⟩,⟨(R u45 Z2297 45),(R (R Z6612 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3018⟩,⟨⟨Z542,(R Z4667 u106 106),Z542,Z542⟩,⟨(R u93 Z1497 93),(R Z5716 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z6861 u40 40) u68 68) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3261⟩,⟨⟨(R Z904 u20 20),(R (R Z4926 u79 79) u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1808 103),Z6114,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u84 Z2661 84),(R (R Z7324 u40 40) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z5144 u14 14) u78 78) u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2198,(R (R Z6491 u64 64) u88 88),Z2198,Z2198⟩,⟨Z2853,(R (R Z7745 u40 40) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z354,(R (R Z4169 u14 14) u78 78),Z354,Z354⟩,⟨Z1394,Z5434,Z1394,Z1394⟩,⟨(R u109 Z2318 109),Z6680,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u16 Z570 16),(R (R (R Z4757 u14 14) u78 78) u96 96),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1555 29),(R Z5845 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R (R Z7012 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3328⟩,⟨⟨(R u84 Z967 84),Z4992,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1844 u40 40),Z6190,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2726 113),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3617⟩⟩,⟨⟨⟨Z148,Z3885,Z148,Z148⟩,⟨(R u29 Z1255 29),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2231,Z6536,Z2231,Z2231⟩,⟨Z2893,(R Z7781 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z420 1),(R Z4220 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1414,Z5528,Z1414,Z1414⟩,⟨(R u45 Z2337 45),(R Z6757 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z595,(R Z4783 u79 79),Z595,Z595⟩,⟨(R Z1628 u64 64),(R Z6002 u68 68),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7149 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3422⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R (R Z5069 u14 14) u78 78) u79 79),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R u109 Z1917 109),Z6278,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,(R (R Z7605 u40 40) u104 104),Z2769,Z2769⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1117,(R (R Z5109 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u103 Z2015 103),Z6410,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,(R (R (R Z7665 u40 40) u88 88) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z270,(R Z4095 u106 106),Z270,Z270⟩,⟨Z1345,(R (R Z5224 u79 79) u96 96),Z1345,Z1345⟩,⟨(R u60 Z2258 60),Z6588,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z2994 u124 124),(R Z7822 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4568,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1485 93),(R Z5658 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2467,(R Z6834 u68 68),Z2467,Z2467⟩,Z3211⟩,⟨⟨(R u16 Z795 16),(R (R Z4907 u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1762 u106 106),Z6066,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2605 113),(R (R Z7266 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,(R (R Z5128 u14 14) u78 78),Z1155,Z1155⟩,⟨(R Z2133 u106 106),(R Z6450 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2827 103),(R (R (R Z7711 u40 40) u64 64) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z321,(R (R (R Z4148 u14 14) u78 78) u96 96),Z321,Z321⟩,⟨Z1370,(R (R Z5278 u79 79) u106 106),Z1370,Z1370⟩,⟨(R u45 Z2302 45),(R (R Z6620 u40 40) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3042⟩,⟨⟨Z554,Z4691,Z554,Z554⟩,⟨(R u29 Z1501 29),(R (R Z5736 u96 96) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R Z6867 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3298⟩,⟨⟨(R u84 Z921 84),Z4952,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1818,Z6132,Z1818,Z1818⟩,⟨(R u84 Z2670 84),Z7355,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1205,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1205,Z1205⟩,⟨Z2212,Z6500,Z2212,Z2212⟩,⟨(R (R Z2865 u40 40) u64 64),Z7751,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4173 u14 14) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1401,Z5445,Z1401,Z1401⟩,⟨(R u109 Z2322 109),(R Z6698 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u60 Z3067 60)⟩,⟨⟨Z574,(R (R Z4762 u14 14) u78 78),Z574,Z574⟩,⟨(R u29 Z1565 29),(R Z5954 u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R (R Z7060 u40 40) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3351⟩,⟨⟨(R u84 Z971 84),Z5017,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1858,(R (R Z6202 u40 40) u104 104),Z1858,Z1858⟩,⟨Z2738,(R (R Z7539 u40 40) u104 104),Z2738,Z2738⟩,Z3632⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z3980 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1286 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2237,Z6552,Z2237,Z2237⟩,⟨(R u113 Z2927 113),(R (R Z7800 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,Z5588,Z1425,Z1425⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6768 u68 68),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3158⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4827 u96 96),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6018 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z7181,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3462⟩,⟨⟨(R u29 Z1057 29),(R (R Z5089 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1945 u40 40),Z6288,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2774,(R (R Z7609 u40 40) u104 104),Z2774,Z2774⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,Z6368,Z1956,Z1956⟩,⟨Z2780,(R Z7640 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z167 u20 20),(R Z4024 u106 106),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1307,(R (R Z5185 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2242,Z6562,Z2242,Z2242⟩,⟨Z2946,(R (R Z7805 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨(R u84 Z1441 84),(R Z5602 u96 96),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2395 45),(R Z6776 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3183⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4850 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,(R (R Z6028 u64 64) u68 68),Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z7220,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R (R Z5115 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u103 Z2023 103),(R (R Z6420 u40 40) u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2811 u39 39),(R (R Z7684 u64 64) u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z286,(R (R (R Z4123 u14 14) u78 78) u79 79),Z286,Z286⟩,⟨Z1353,(R (R Z5240 u79 79) u106 106),Z1353,Z1353⟩,⟨Z2277,(R Z6598 u64 64),Z2277,Z2277⟩,⟨(R u60 Z3000 60),Z7840,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z524,(R Z4596 u106 106),Z524,Z524⟩,⟨(R u93 Z1490 93),(R Z5689 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6851 u68 68),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4912 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u39 39),Z6082,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2616 113),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1169,(R (R Z5136 u14 14) u78 78),Z1169,Z1169⟩,⟨Z2157,(R Z6460 u88 88),Z2157,Z2157⟩,⟨(R u103 Z2832 103),Z7730,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z332,(R (R Z4155 u14 14) u78 78),Z332,Z332⟩,⟨Z1384,(R Z5302 u79 79),Z1384,Z1384⟩,⟨(R u45 Z2307 45),Z6638,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3047 u124 124)⟩,⟨⟨Z562,(R Z4734 u79 79),Z562,Z562⟩,⟨(R u29 Z1509 29),(R Z5748 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3314 u96 96)⟩,⟨⟨Z927,Z4964,Z927,Z927⟩,⟨Z1827,Z6154,Z1827,Z1827⟩,⟨(R u49 Z2693 49),(R (R Z7372 u40 40) u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1217,(R (R Z5156 u14 14) u78 78),Z1217,Z1217⟩,⟨Z2220,Z6520,Z2220,Z2220⟩,⟨Z2877,(R (R Z7770 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z4184 u14 14) u78 78),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1407,Z5479,Z1407,Z1407⟩,⟨(R u109 Z2328 109),(R Z6712 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z579,(R Z4769 u79 79),Z579,Z579⟩,⟨(R u93 Z1590 93),(R (R Z5982 u68 68) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R (R Z7120 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3359⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z5061 u14 14) u78 78) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1871,(R Z6248 u88 88),Z1871,Z1871⟩,⟨Z2754,(R (R Z7544 u40 40) u104 104),Z2754,Z2754⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,(R (R Z5100 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1969,Z6382,Z1969,Z1969⟩,⟨Z2784,(R Z7649 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,(R (R Z5192 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u60 Z2248 60),(R Z6568 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2959 60),(R (R Z7809 u40 40) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z484 u14 14),Z4382,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R Z1462 u96 96) u124 124),Z5612,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2411 109),(R (R (R Z6810 u40 40) u68 68) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3199⟩,⟨⟨(R u16 Z782 16),Z4867,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨(R u49 Z2588 49),Z7241,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5120 u14 14) u78 78) u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6430,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2817,Z7690,Z2817,Z2817⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4134 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1357,(R Z5253 u79 79),Z1357,Z1357⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6606 u40 40) u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u60 Z3006 60),(R Z7852 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z536,(R Z4651 u106 106),Z536,Z536⟩,⟨(R u93 Z1494 93),Z5704,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z6858 u40 40) u68 68) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4917 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1796 103),Z6094,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2639 60),(R Z7291 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R (R (R (R Z5141 u14 14) u78 78) u96 96) u106 106),Z1193,Z1193⟩,⟨Z2162,(R Z6470 u88 88),Z2162,Z2162⟩,⟨Z2841,(R (R Z7742 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4164 u14 14) u78 78) u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1391,Z5418,Z1391,Z1391⟩,⟨(R u109 Z2315 109),Z6666,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u16 Z566 16),(R (R Z4754 u14 14) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5807,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2516 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3318⟩,⟨⟨(R Z957 u20 20),(R Z4980 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1834,(R Z6166 u64 64),Z1834,Z1834⟩,⟨(R u113 Z2714 113),Z7381,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1226 u20 20),(R (R Z5163 u14 14) u78 78),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2225,(R Z6530 u64 64),Z2225,Z2225⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7774 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z4196 u79 79),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1411,Z5501,Z1411,Z1411⟩,⟨(R u45 Z2332 45),(R Z6748 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u16 Z584 16),(R Z4775 u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u16 Z1618 16),(R Z5996 u68 68),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2550 113),(R (R Z7146 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3385⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R (R (R Z5066 u14 14) u78 78) u79 79) u106 106),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z1905 109),Z6258,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,(R (R (R Z7570 u40 40) u88 88) u104 104),Z2763,Z2763⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1111,(R (R (R Z5104 u14 14) u78 78) u96 96),Z1111,Z1111⟩,⟨(R Z1974 u104 104),(R Z6398 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2789,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2789,Z2789⟩⟩,⟨⟨Z257,Z4081,Z257,Z257⟩,⟨Z1333,(R Z5216 u79 79),Z1333,Z1333⟩,⟨(R u60 Z2254 60),Z6578,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2979,(R (R (R Z7816 u40 40) u64 64) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4492,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1477 29),Z5645,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R (R Z6826 u68 68) u88 88),Z2435,Z2435⟩,Z3207⟩,⟨⟨(R u16 Z786 16),Z4903,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1759 u106 106),Z6060,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2602 113),Z7250,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R (R Z5125 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z6444,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2821 103),(R (R Z7706 u40 40) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4145 u14 14) u78 78) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1363,(R (R Z5264 u79 79) u96 96),Z1363,Z1363⟩,⟨(R u45 Z2298 45),(R (R Z6614 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3037⟩,⟨⟨Z546,(R Z4671 u106 106),Z546,Z546⟩,⟨(R u93 Z1498 93),(R (R Z5718 u96 96) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2497 49),(R (R (R (R Z6862 u40 40) u64 64) u68 68) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3263⟩,⟨⟨(R Z906 u20 20),(R (R Z4930 u79 79) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1809 103),Z6118,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u84 Z2664 84),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),(R (R (R Z5146 u14 14) u78 78) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,Z6494,Z2199,Z2199⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7746 u40 40) u104 104),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z356,(R (R Z4170 u14 14) u78 78),Z356,Z356⟩,⟨Z1395,(R Z5436 u106 106),Z1395,Z1395⟩,⟨(R u109 Z2319 109),Z6690,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u16 Z571 16),(R (R Z4758 u14 14) u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1556 29),(R Z5848 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,(R (R Z7014 u40 40) u104 104),Z2522,Z2522⟩,Z3333⟩,⟨⟨(R u84 Z968 84),(R Z5002 u96 96),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1846,Z6194,Z1846,Z1846⟩,⟨Z2731,(R (R Z7514 u40 40) u104 104),Z2731,Z2731⟩,Z3618⟩⟩,⟨⟨⟨Z150,Z3886,Z150,Z150⟩,⟨(R u29 Z1267 29),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2232,(R (R Z6538 u40 40) u104 104),Z2232,Z2232⟩,⟨(R u49 Z2895 49),(R (R Z7797 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4227 u79 79) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 Z1417 60),Z5531,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2357 109),(R Z6759 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z601,Z4800,Z601,Z601⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6008 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z7177,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3424⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R (R Z5071 u14 14) u78 78) u79 79),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1924,Z6280,Z1924,Z1924⟩,⟨Z2771,(R (R Z7606 u40 40) u104 104),Z2771,Z2771⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,(R (R Z5110 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u103 Z2016 103),Z6412,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2805,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R Z273 u14 14),Z4108,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1347,(R Z5229 u79 79),Z1347,Z1347⟩,⟨(R u60 Z2259 60),Z6590,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7824,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4575,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u93 Z1486 93),(R Z5659 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2473,(R Z6836 u68 68),Z2473,Z2473⟩,(R Z3232 u64 64)⟩,⟨⟨(R u16 Z796 16),(R (R Z4908 u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1763 u106 106),(R (R Z6070 u40 40) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2612 113),(R (R Z7267 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1157,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1157,Z1157⟩,⟨Z2150,(R Z6452 u88 88),Z2150,Z2150⟩,⟨Z2828,Z7715,Z2828,Z2828⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4150 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1380,(R Z5281 u79 79),Z1380,Z1380⟩,⟨(R u45 Z2303 45),(R (R Z6622 u40 40) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3043⟩,⟨⟨Z558,Z4715,Z558,Z558⟩,⟨(R u29 Z1502 29),(R Z5739 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R (R Z6868 u64 64) u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3304⟩,⟨⟨(R u84 Z922 84),Z4953,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1820,Z6134,Z1820,Z1820⟩,⟨(R u84 Z2673 84),(R (R Z7362 u40 40) u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1209,(R (R Z5151 u14 14) u78 78),Z1209,Z1209⟩,⟨Z2215,(R (R Z6502 u40 40) u104 104),Z2215,Z2215⟩,⟨(R (R Z2866 u40 40) u64 64),Z7752,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4175 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1403,Z5449,Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z6704,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u60 Z3068 60)⟩,⟨⟨Z575,(R (R Z4763 u14 14) u78 78),Z575,Z575⟩,⟨(R u29 Z1566 29),(R Z5962 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),(R (R Z7087 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3352⟩,⟨⟨Z979,Z5020,Z979,Z979⟩,⟨(R (R Z1866 u68 68) u104 104),Z6206,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2746,(R (R Z7540 u40 40) u104 104),Z2746,Z2746⟩,Z3633⟩⟩,⟨⟨⟨Z163,Z3991,Z163,Z163⟩,⟨(R u93 Z1287 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,Z6554,Z2238,Z2238⟩,⟨(R u113 Z2928 113),(R (R Z7801 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4316,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),Z5593,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2383 45),(R Z6770 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z615 u68 68),(R Z4831 u106 106),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6020 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z7183,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3463⟩,⟨⟨(R u93 Z1070 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1946 u40 40),Z6350,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2775,(R (R Z7610 u40 40) u104 104),Z2775,Z2775⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1088 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1957,(R (R Z6370 u40 40) u104 104),Z1957,Z1957⟩,⟨Z2781,(R (R Z7642 u64 64) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z195 1),Z4028,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,(R (R Z5186 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2243,Z6564,Z2243,Z2243⟩,⟨(R u60 Z2949 60),(R (R Z7806 u40 40) u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z475,Z4368,Z475,Z475⟩,⟨Z1442,(R Z5603 u96 96),Z1442,Z1442⟩,⟨(R u45 Z2398 45),(R Z6777 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3195⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4854 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1723,Z6030,Z1723,Z1723⟩,⟨(R u49 Z2579 49),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1141,(R (R (R Z5116 u14 14) u78 78) u96 96),Z1141,Z1141⟩,⟨(R (R u103 Z2024 103) u104 104),Z6422,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2812 u39 39),(R (R Z7686 u64 64) u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z289,(R (R (R Z4124 u14 14) u78 78) u79 79),Z289,Z289⟩,⟨Z1354,(R Z5242 u79 79),Z1354,Z1354⟩,⟨Z2286,(R Z6600 u64 64),Z2286,Z2286⟩,⟨(R u60 Z3002 60),(R Z7841 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z525,Z4608,Z525,Z525⟩,⟨(R u93 Z1491 93),(R Z5691 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6853 u68 68),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3243⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4914 u14 14) u78 78) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1788 u39 39),Z6086,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),Z7281,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1170,(R (R Z5137 u14 14) u78 78),Z1170,Z1170⟩,⟨Z2158,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2158,Z2158⟩,⟨(R u103 Z2833 103),(R Z7731 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4156 u14 14) u78 78),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1385,(R Z5303 u79 79),Z1385,Z1385⟩,⟨(R u45 Z2312 45),Z6644,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z563 u79 79),(R Z4740 u96 96),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1531 93),(R Z5752 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R (R Z6951 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z928,(R Z4968 u96 96),Z928,Z928⟩,⟨Z1828,Z6156,Z1828,Z1828⟩,⟨Z2705,(R (R Z7373 u40 40) u104 104),Z2705,Z2705⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1221,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1221,Z1221⟩,⟨Z2222,Z6522,Z2222,Z2222⟩,⟨(R Z2887 u104 104),(R (R Z7771 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z4186 u14 14) u78 78),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1408,(R Z5489 u106 106),Z1408,Z1408⟩,⟨Z2329,(R (R (R Z6723 u40 40) u68 68) u104 104),Z2329,Z2329⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z580,(R Z4771 u79 79),Z580,Z580⟩,⟨(R u93 Z1592 93),(R Z5986 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),(R (R Z7129 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3373⟩,⟨⟨(R u84 Z1024 84),(R (R (R (R Z5062 u14 14) u78 78) u79 79) u96 96),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u45 Z1879 45),Z6252,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2757,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2757,Z2757⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1102,(R (R Z5101 u14 14) u78 78),Z1102,Z1102⟩,⟨(R Z1971 u104 104),Z6386,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2785,(R (R (R Z7652 u40 40) u88 88) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4050 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R (R Z5211 u79 79) u96 96),Z1327,Z1327⟩,⟨(R u60 Z2250 60),(R (R Z6570 u40 40) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2961 60),(R (R Z7810 u40 40) u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z485 u14 14),Z4384,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u29 Z1468 29),(R Z5633 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6811 u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3202⟩,⟨⟨(R u16 Z783 16),(R Z4887 u106 106),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1737,Z6050,Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z7243,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R Z1145 u88 88),(R (R Z5121 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6434,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2818,(R Z7696 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z296,(R (R Z4136 u14 14) u78 78),Z296,Z296⟩,⟨Z1358,(R Z5257 u79 79),Z1358,Z1358⟩,⟨(R Z2293 u124 124),(R (R Z6608 u40 40) u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u60 Z3007 60)⟩,⟨⟨Z537,(R Z4659 u106 106),Z537,Z537⟩,⟨(R u93 Z1495 93),(R (R Z5710 u96 96) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2493 49),(R (R (R Z6859 u40 40) u68 68) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3259⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4919 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1797 103),(R Z6098 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u60 Z2645 60),(R (R Z7312 u40 40) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3563⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3859,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1195 u88 88),(R (R (R Z5142 u14 14) u78 78) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,(R Z6474 u88 88),Z2189,Z2189⟩,⟨Z2844,(R (R Z7743 u40 40) u104 104),Z2844,Z2844⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4166 u14 14) u78 78),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1392,Z5427,Z1392,Z1392⟩,⟨(R u109 Z2316 109),(R Z6671 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u60 Z3055 60)⟩,⟨⟨Z567,(R (R Z4755 u14 14) u78 78),Z567,Z567⟩,⟨Z1553,Z5809,Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R (R Z7010 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3319⟩,⟨⟨(R Z959 u20 20),Z4981,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1838,Z6170,Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z7386,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1227 u20 20),(R (R Z5164 u14 14) u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2229,(R Z6532 u64 64),Z2229,Z2229⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7775 u40 40) u64 64) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z406,(R Z4200 u79 79),Z406,Z406⟩,⟨Z1412,Z5526,Z1412,Z1412⟩,⟨(R u45 Z2334 45),(R Z6753 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z585,(R (R Z4777 u79 79) u106 106),Z585,Z585⟩,⟨(R u16 Z1620 16),(R (R (R Z5998 u40 40) u68 68) u104 104),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2551 113),(R (R Z7147 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3413⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R (R Z5067 u14 14) u78 78) u79 79),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6262 u40 40) u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2764,(R (R Z7589 u40 40) u104 104),Z2764,Z2764⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R (R Z5105 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1975,(R Z6402 u88 88),Z1975,Z1975⟩,⟨Z2791,(R (R (R Z7663 u40 40) u88 88) u104 104),Z2791,Z2791⟩⟩,⟨⟨Z263,Z4084,Z263,Z263⟩,⟨Z1341,(R Z5218 u79 79),Z1341,Z1341⟩,⟨(R u60 Z2256 60),Z6582,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2990,(R (R (R Z7817 u40 40) u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4512,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u29 Z1483 29),(R Z5653 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u16 Z2442 16),(R (R (R Z6831 u40 40) u68 68) u104 104),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3208⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4904 u14 14) u78 78) u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1760 u106 106),Z6062,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2603 113),(R (R Z7257 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1149,(R (R Z5126 u14 14) u78 78),Z1149,Z1149⟩,⟨(R u109 Z2122 109),(R Z6446 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2822,(R (R Z7707 u40 40) u104 104),Z2822,Z2822⟩⟩,⟨⟨Z300,(R (R (R Z4146 u14 14) u78 78) u96 96),Z300,Z300⟩,⟨Z1368,(R (R Z5266 u79 79) u96 96),Z1368,Z1368⟩,⟨(R u45 Z2299 45),(R (R Z6616 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3038⟩,⟨⟨Z547,Z4679,Z547,Z547⟩,⟨(R u93 Z1499 93),(R (R Z5733 u96 96) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2501 49),(R Z6863 u68 68),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3292⟩,⟨⟨(R Z907 u20 20),(R Z4931 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1810 103),Z6128,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2666,(R (R Z7345 u40 40) u104 104),Z2666,Z2666⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),(R (R (R Z5147 u14 14) u78 78) u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2209,Z6496,Z2209,Z2209⟩,⟨(R Z2862 u64 64),(R (R (R Z7747 u40 40) u64 64) u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4171 u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1396,Z5438,Z1396,Z1396⟩,⟨(R u109 Z2320 109),Z6694,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u16 Z572 16),(R (R Z4759 u14 14) u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1557 29),Z5859,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3335⟩,⟨⟨(R u84 Z969 84),(R Z5008 u96 96),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1847,Z6196,Z1847,Z1847⟩,⟨Z2734,(R (R Z7523 u40 40) u104 104),Z2734,Z2734⟩,Z3619⟩⟩,⟨⟨⟨Z156,Z3976,Z156,Z156⟩,⟨Z1278,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1278,Z1278⟩,⟨Z2235,(R (R Z6540 u40 40) u104 104),Z2235,Z2235⟩,⟨Z2916,(R (R Z7798 u40 40) u104 104),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z434 65),(R Z4240 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1420 60),Z5579,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2358 109),(R Z6761 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z607,Z4804,Z607,Z607⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6010 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z7179,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3427⟩,⟨⟨Z1042,(R (R (R Z5072 u14 14) u78 78) u79 79),Z1042,Z1042⟩,⟨Z1930,Z6282,Z1930,Z1930⟩,⟨Z2772,(R (R Z7607 u40 40) u104 104),Z2772,Z2772⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,(R (R Z5111 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u103 Z2019 103),Z6414,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2808 u39 39),(R Z7670 u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z276,Z4116,Z276,Z276⟩,⟨Z1348,(R Z5230 u79 79),Z1348,Z1348⟩,⟨(R u60 Z2262 60),Z6592,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7830,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z512,Z4587,Z512,Z512⟩,⟨(R u93 Z1487 93),(R Z5662 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2482 u104 104),(R (R (R Z6840 u40 40) u68 68) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 Z797 16),(R (R Z4909 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1765,(R (R Z6072 u40 40) u104 104),Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R (R Z7268 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,(R (R Z5132 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2151,(R Z6454 u88 88),Z2151,Z2151⟩,⟨(R u103 Z2829 103),Z7716,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4151 u14 14) u78 78),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1381,(R Z5283 u79 79),Z1381,Z1381⟩,⟨(R u45 Z2304 45),(R (R Z6624 u40 40) u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3044⟩,⟨⟨(R Z559 u79 79),Z4719,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1504 29),(R Z5742 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),(R Z6871 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u84 Z923 84),(R Z4955 u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1821,(R (R Z6138 u40 40) u104 104),Z1821,Z1821⟩,⟨(R Z2675 u124 124),Z7365,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1210,(R (R Z5152 u14 14) u78 78),Z1210,Z1210⟩,⟨Z2217,(R (R Z6504 u40 40) u104 104),Z2217,Z2217⟩,⟨Z2867,Z7760,Z2867,Z2867⟩⟩,⟨⟨Z365,(R (R Z4176 u14 14) u78 78),Z365,Z365⟩,⟨Z1404,(R Z5455 u96 96),Z1404,Z1404⟩,⟨(R u109 Z2324 109),(R Z6706 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u16 Z576 16),(R (R Z4764 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1567 29),(R Z5966 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),(R (R Z7099 u40 40) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3353⟩,⟨⟨Z980,(R (R (R Z5058 u14 14) u78 78) u79 79),Z980,Z980⟩,⟨(R (R Z1867 u68 68) u104 104),Z6238,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2748,(R (R Z7541 u40 40) u104 104),Z2748,Z2748⟩,Z3639⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4000,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1292 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2239,Z6556,Z2239,Z2239⟩,⟨(R u113 Z2933 113),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4319,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1429 60),(R Z5598 u96 96),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2385 45),(R (R (R Z6771 u40 40) u68 68) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4836,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6022 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R (R Z7207 u40 40) u104 104),Z2575,Z2575⟩,Z3465⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5091 u14 14) u78 78) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1947 u40 40),Z6358,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2776,(R (R (R Z7611 u40 40) u64 64) u104 104),Z2776,Z2776⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1091,(R (R Z5097 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1967,(R (R Z6371 u40 40) u104 104),Z1967,Z1967⟩,⟨Z2782,(R (R (R Z7644 u40 40) u88 88) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z207 1),Z4036,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1321,(R (R Z5188 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u60 Z2245 60),(R Z6566 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2950 60),(R (R (R Z7807 u40 40) u64 64) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z481 u14 14),Z4374,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u84 Z1447 84),(R Z5606 u96 96),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2409 109),(R (R (R Z6798 u40 40) u68 68) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3196⟩,⟨⟨(R u16 Z729 16),(R Z4857 u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1726,Z6034,Z1726,Z1726⟩,⟨(R u49 Z2586 49),(R Z7235 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),(R (R Z5117 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6424,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2815,(R (R Z7687 u64 64) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z292,(R (R Z4130 u14 14) u78 78),Z292,Z292⟩,⟨Z1355,(R Z5245 u79 79),Z1355,Z1355⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6602 u40 40) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u60 Z3003 60),(R Z7842 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z531,Z4615,Z531,Z531⟩,⟨(R u93 Z1492 93),Z5694,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z6856 u40 40) u68 68) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3246⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4915 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,Z6090,Z1789,Z1789⟩,⟨Z2628,Z7284,Z2628,Z2628⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1172,(R (R (R Z5138 u14 14) u78 78) u96 96),Z1172,Z1172⟩,⟨Z2159,(R (R (R Z6463 u40 40) u88 88) u104 104),Z2159,Z2159⟩,⟨Z2835,(R (R Z7733 u40 40) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4162 u14 14) u78 78) u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1388,(R Z5305 u79 79),Z1388,Z1388⟩,⟨(R u109 Z2313 109),Z6654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z564 u79 79),(R (R (R Z4751 u14 14) u78 78) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1533 93),(R Z5754 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z934,Z4969,Z934,Z934⟩,⟨Z1832,Z6158,Z1832,Z1832⟩,⟨(R u113 Z2708 113),(R (R Z7374 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1222 u20 20),(R (R Z5160 u14 14) u78 78),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2223,Z6524,Z2223,Z2223⟩,⟨(R Z2888 u88 88),(R (R Z7772 u40 40) u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4187 u14 14) u78 78),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1409,(R Z5492 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2330 45),(R (R (R Z6740 u40 40) u68 68) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u16 Z582 16),(R Z4772 u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1594 93),(R Z5988 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R (R Z7137 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3375⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z5063 u14 14) u78 78) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1894 u39 39),Z6254,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2759,Z7555,Z2759,Z2759⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,(R (R Z5102 u14 14) u78 78),Z1107,Z1107⟩,⟨(R Z1972 u104 104),Z6390,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2786,(R (R (R Z7660 u40 40) u88 88) u104 104),Z2786,Z2786⟩⟩,⟨⟨Z244,(R (R Z4051 u14 14) u78 78),Z244,Z244⟩,⟨Z1329,(R Z5213 u79 79),Z1329,Z1329⟩,⟨(R u60 Z2252 60),(R (R Z6572 u40 40) u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z2962 60),(R (R (R Z7811 u40 40) u64 64) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z488,Z4408,Z488,Z488⟩,⟨(R u29 Z1471 29),(R Z5636 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2420 109),(R Z6815 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3205⟩,⟨⟨(R u16 Z784 16),(R Z4888 u106 106),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1750,(R Z6054 u88 88),Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z7245,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,(R (R Z5122 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u45 Z2084 45),Z6436,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2819 103),(R (R Z7697 u40 40) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4138 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1359,(R (R Z5259 u79 79) u96 96),Z1359,Z1359⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6610 u40 40) u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u60 Z3009 60)⟩,⟨⟨Z541,(R Z4666 u106 106),Z541,Z541⟩,⟨(R u93 Z1496 93),(R Z5712 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2494 49),(R (R (R Z6860 u40 40) u68 68) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3260⟩,⟨⟨Z883,(R (R Z4920 u14 14) u78 78),Z883,Z883⟩,⟨(R u103 Z1798 103),Z6106,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2651 u20 20),Z7323,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R Z1196 u88 88),(R (R (R Z5143 u14 14) u78 78) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2197,(R Z6488 u88 88),Z2197,Z2197⟩,⟨Z2847,(R (R Z7744 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z353,(R (R Z4167 u14 14) u78 78),Z353,Z353⟩,⟨Z1393,(R Z5432 u96 96),Z1393,Z1393⟩,⟨(R u109 Z2317 109),Z6674,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u60 Z3056 60)⟩,⟨⟨Z568,(R (R Z4756 u14 14) u78 78),Z568,Z568⟩,⟨(R u29 Z1554 29),(R Z5839 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),(R (R Z7011 u40 40) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3327⟩,⟨⟨(R Z960 u20 20),(R Z4991 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1839 u40 40),Z6182,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z7493 u40 40) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R (R (R Z5172 u14 14) u78 78) u106 106),Z1254,Z1254⟩,⟨Z2230,Z6534,Z2230,Z2230⟩,⟨(R (R Z2892 u88 88) u104 104),Z7777,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4212 u79 79) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5527,Z1413,Z1413⟩,⟨(R u45 Z2335 45),(R (R (R Z6756 u40 40) u68 68) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z594,(R Z4782 u79 79),Z594,Z594⟩,⟨(R u16 Z1623 16),(R (R (R Z6000 u40 40) u68 68) u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2552 113),(R (R Z7148 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3417⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R (R (R Z5068 u14 14) u78 78) u79 79),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6264 u40 40) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,(R (R Z7597 u40 40) u104 104),Z2768,Z2768⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1116,(R (R (R Z5108 u14 14) u78 78) u106 106),Z1116,Z1116⟩,⟨(R Z1976 u104 104),Z6408,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2794,(R (R (R Z7664 u40 40) u88 88) u104 104),Z2794,Z2794⟩⟩,⟨⟨Z266,Z4088,Z266,Z266⟩,⟨Z1343,(R Z5220 u79 79),Z1343,Z1343⟩,⟨Z2257,Z6586,Z2257,Z2257⟩,⟨(R (R Z2993 u106 106) u124 124),Z7820,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4563 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1484 93),(R Z5657 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6832 u68 68),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3209⟩,⟨⟨(R u16 Z794 16),(R (R Z4906 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1761,Z6064,Z1761,Z1761⟩,⟨(R u113 Z2604 113),(R (R Z7265 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1154,(R (R (R Z5127 u14 14) u78 78) u96 96),Z1154,Z1154⟩,⟨(R u109 Z2128 109),(R Z6448 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2823 103),(R (R Z7709 u40 40) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z314,(R (R (R Z4147 u14 14) u78 78) u96 96),Z314,Z314⟩,⟨Z1369,(R (R Z5267 u79 79) u96 96),Z1369,Z1369⟩,⟨(R u45 Z2301 45),(R (R Z6618 u40 40) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3041⟩,⟨⟨Z548,Z4687,Z548,Z548⟩,⟨Z1500,(R (R Z5734 u96 96) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2505 49),(R Z6864 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3293⟩,⟨⟨(R u84 Z920 84),(R Z4936 u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1815,Z6130,Z1815,Z1815⟩,⟨(R u84 Z2667 84),(R (R Z7354 u40 40) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1203,(R (R Z5148 u14 14) u78 78),Z1203,Z1203⟩,⟨Z2210,Z6498,Z2210,Z2210⟩,⟨(R (R Z2864 u40 40) u64 64),Z7748,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z359,(R (R Z4172 u14 14) u78 78),Z359,Z359⟩,⟨Z1400,Z5442,Z1400,Z1400⟩,⟨(R u109 Z2321 109),Z6696,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u60 Z3066 60)⟩,⟨⟨Z573,(R (R (R Z4761 u14 14) u78 78) u106 106),Z573,Z573⟩,⟨(R u29 Z1564 29),Z5864,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),(R Z7021 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3339⟩,⟨⟨(R u84 Z970 84),Z5015,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1852,Z6198,Z1852,Z1852⟩,⟨Z2737,(R (R Z7531 u40 40) u104 104),Z2737,Z2737⟩,Z3620⟩⟩,⟨⟨⟨Z159,(R (R Z3978 u14 14) u78 78),Z159,Z159⟩,⟨(R u93 Z1281 93),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2236,Z6550,Z2236,Z2236⟩,⟨(R u113 Z2921 113),(R (R Z7799 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4248 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1423 60),(R Z5587 u96 96),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2363 109),(R Z6766 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4817,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6014 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7180 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3460⟩,⟨⟨(R u29 Z1044 29),(R (R Z5088 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6284,Z1943,Z1943⟩,⟨Z2773,(R (R Z7608 u40 40) u104 104),Z2773,Z2773⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,(R (R Z5113 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u103 Z2021 103),Z6416,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2809,(R Z7679 u88 88),Z2809,Z2809⟩⟩,⟨⟨Z277,(R (R (R Z4121 u14 14) u78 78) u79 79),Z277,Z277⟩,⟨Z1349,(R Z5234 u79 79),Z1349,Z1349⟩,⟨Z2273,Z6594,Z2273,Z2273⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7831 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z513,Z4588,Z513,Z513⟩,⟨(R u93 Z1488 93),Z5666,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6841 u68 68),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (R Z4910 u14 14) u78 78) u96 96),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1773,Z6074,Z1773,Z1773⟩,⟨(R u113 Z2614 113),(R (R Z7269 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,(R (R Z5133 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2152,(R Z6456 u88 88),Z2152,Z2152⟩,⟨(R u103 Z2830 103),Z7720,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z329,(R (R Z4152 u14 14) u78 78),Z329,Z329⟩,⟨Z1382,(R (R Z5292 u79 79) u106 106),Z1382,Z1382⟩,⟨(R u45 Z2305 45),(R (R (R Z6626 u40 40) u64 64) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3045⟩,⟨⟨(R Z560 u79 79),Z4731,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1505 29),(R Z5745 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R Z6872 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u84 Z924 84),(R Z4959 u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1822,(R (R Z6140 u40 40) u104 104),Z1822,Z1822⟩,⟨Z2681,(R (R Z7370 u40 40) u104 104),Z2681,Z2681⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1211,(R (R Z5153 u14 14) u78 78),Z1211,Z1211⟩,⟨Z2218,Z6512,Z2218,Z2218⟩,⟨Z2868,(R Z7767 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4182 u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1405,(R Z5460 u96 96),Z1405,Z1405⟩,⟨(R u109 Z2325 109),(R Z6708 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u16 Z577 16),(R (R Z4766 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1568 29),(R Z5974 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3355⟩,⟨⟨Z988,(R (R (R Z5059 u14 14) u78 78) u79 79),Z988,Z988⟩,⟨(R (R Z1869 u68 68) u104 104),Z6242,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2749,(R (R Z7542 u40 40) u104 104),Z2749,Z2749⟩,Z3641⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4012,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1293 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2240,Z6558,Z2240,Z2240⟩,⟨(R u113 Z2934 113),(R (R Z7803 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4334,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1432 60),(R Z5599 u96 96),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2386 45),(R Z6772 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4844,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6024 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z7212,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3471⟩,⟨⟨(R u93 Z1077 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u40 40),Z6362,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2777,Z7624,Z2777,Z2777⟩,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29417 ok29417)
