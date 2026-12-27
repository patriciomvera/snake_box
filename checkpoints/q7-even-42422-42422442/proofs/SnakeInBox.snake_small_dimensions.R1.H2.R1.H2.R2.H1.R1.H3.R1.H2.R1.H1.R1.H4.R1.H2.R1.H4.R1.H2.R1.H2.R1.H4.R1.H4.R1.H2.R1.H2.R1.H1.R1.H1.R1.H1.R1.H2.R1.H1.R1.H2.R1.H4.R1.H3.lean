import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s28076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014318951071772) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 954857687458938924) (lf 1417261) (lf 1417261)) (node (lf 129757137633420) (lf 16846340214) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507057823917) (lf 127556503011396) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 109960357789828) (lf 1135007172595253302) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973625493) (lf 7822320306140008218676) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 1130531064315183192) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980596) (lf 1153056756886061112) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 954862087519248530) (lf 6420241642551826022428) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548349) (lf 131954818023496) (lf 1548349) (lf 1548349)) (node (lf 1810589) (lf 8781541966586139164680) (lf 1810589) (lf 1810589)) (lf 3375389)) (node (node (lf 999903581552459926) (lf 8264952079822667284510) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 698140415144149006) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1062927584633421838) (lf 7852564517) (lf 7852564517)) (lf 3391835))) (node (node (node (lf 1597579) (lf 783720904101576748) (lf 1597579) (lf 1597579)) (node (lf 3154436111) (lf 810743598894448686) (lf 3154436111) (lf 3154436111)) (node (lf 7584096337) (lf 1130531060959739942) (lf 7584096337) (lf 7584096337)) (node (lf 132507192090799) (lf 15972810832) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988677) (lf 1080973874818842696) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407855638) (lf 131953475846196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 630578719991365640) (lf 5973385289) (lf 5973385289)) (node (lf 135805122822326) (lf 1062958370958999622) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118209782145159) (lf 8855247889082935050268) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058205) (lf 9298239994716249522262) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 8781713103371979554824) (lf 1843297) (lf 1843297)) (lf 3326245)) (node (node (lf 10773348927598900822020) (lf 954849990877544478) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874311) (lf 1130534357884059662) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 891794095449096212) (lf 7047274535) (lf 7047274535)) (lf 3178857))) (node (node (node (lf 11074084997) (lf 94568939765804) (lf 11074084997) (lf 11074084997)) (node (lf 532527) (lf 8855392014166615818286) (lf 532527) (lf 532527)) (node (lf 119311307530437) (lf 891820488761327684) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194641) (lf 135256305746036) (lf 7584194641) (lf 7584194641))) (node (node (lf 1006739465) (lf 14362894422) (lf 1006739465) (lf 1006739465)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 107761266884616) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 1071986461069115472) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5973155849) (lf 109961632350236) (lf 5973155849) (lf 5973155849)) (node (lf 12953575607) (lf 16845438984) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 747674509326467084) (lf 827459) (lf 827459)) (lf 3391803)) (node (node (lf 11745419399) (lf 7895990184446622285868) (lf 11745419399) (lf 11745419399)) (node (lf 99135754527527676485877768) (lf 1130511268676403222) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 135249997512726) (lf 15503777959) (lf 15503777959)) (lf 3449251))) (node (node (node (lf 4764917767) (lf 963869287243235380) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 1135002772065714222) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 1044943975603830854) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 8707908129171172032550) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 16912769148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558540946620442) (lf 954868682575216704) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 8707610875103090622472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195139)) (node (node (lf 103914386137229) (lf 1134992876461064220) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 1130484879725854732) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 107761669537806) (lf 1892515) (lf 1892515)) (lf 3293511)) (node (node (lf 15637717129) (lf 7896026213243641315372) (lf 15637717129) (lf 15637717129)) (node (lf 1044953874296242312) (lf 16845930564) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461640) (lf 17181212708) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 1335363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864777994370547742) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315234853) (lf 963864886713696300) (lf 7315234853) (lf 7315234853)) (node (lf 5033746447) (lf 891802896575283236) (lf 5033746447) (lf 5033746447)) (node (lf 16980484325) (lf 17181474884) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 963875879145463872) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 7896161325630509187124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 1130534363923857512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 9002902928456405270596) (lf 2023543) (lf 2023543))) (node (node (lf 2080563219) (lf 94568469331996) (lf 2080563219) (lf 2080563219)) (node (lf 8389140541) (lf 8855401042256591503444) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 1044909887320621064) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 303139) (lf 7896026205547059920926) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 738675560569667598) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 82473304375316) (lf 15638241477) (lf 15638241477)) (lf 3375457))) (node (node (node (lf 1089541) (lf 900814494413422636) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 1130537658029604902) (lf 16309199059) (lf 16309199059)) (node (lf 1080995317913796782) (lf 127557845188696) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3154370575) (lf 1135017065582231619) (lf 3154370575) (lf 3154370575)) (node (lf 105015777091735) (lf 12080627764) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509769) (lf 6789041405042750504968) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 8560262136579375169606) (lf 2072827) (lf 2072827))) (node (node (lf 963870385950048390) (lf 7084369465202851627036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091037) (lf 1135024762298269782) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457348688) (lf 1153056753664835592) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260711)) (node (node (lf 15369347237) (lf 963857190132301854) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 1130494775867523092) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 9002983966861419020308) (lf 7986798663) (lf 7986798663)) (lf 3244397))) (node (node (node (lf 13221601413) (lf 900827139535339566) (lf 13221601413) (lf 13221601413)) (node (lf 925741) (lf 8855401021365870575662) (lf 925741) (lf 925741)) (node (lf 134704738771093) (lf 972885282054144068) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363561) (lf 8707908128071660404772) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5435940873) (lf 15033720928) (lf 5435940873) (lf 5435940873)) (node (lf 4362543159) (lf 123157516910646) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 127552476479496) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 140753998102608) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1261056277933637640) (lf 9298113862040845713436) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12819292319) (lf 1130511267736879112) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 1062926485121794060) (lf 942187) (lf 942187)) (lf 3375425)) (node (node (lf 15503515783) (lf 9297942734051098345516) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906183) (lf 1130522263792844822) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551800420) (lf 972859988790345750) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391869))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864341) (lf 8264961099116549947444) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 1130534361642156102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 1153029269094957112) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5704687637) (lf 1032259) (lf 5704687637) (lf 5704687637)) (node (lf 1548443) (lf 963875881829974080) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 828737103596027912) (lf 6510321693) (lf 6510321693)) (lf 3449251)) (node (node (lf 990895282651873420) (lf 7379472335485979164702) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630403) (lf 1130494775330652172) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 127552879132686) (lf 1990851) (lf 1990851)) (lf 3375445)) (node (node (lf 127554490237064) (lf 7896071249239915102252) (lf 127554490237064) (lf 127554490237064)) (node (lf 15906463941) (lf 1269840) (lf 15906463941) (lf 15906463941)) (node (lf 16040943787) (lf 135251071254566) (lf 16040943787) (lf 16040943787)) (lf 900827138327379996)))) (node (node (node (node (lf 1335429) (lf 963857187447791646) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 1008900882987483180) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879407054862) (lf 1130537657895387172) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9298240007368016167084) (lf 129755660517446) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 12886237248) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 9298113875234985246772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1130537662727225452) (lf 1777753) (lf 1777753)) (node (lf 69826975162423) (lf 1062957271447371844) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5838921751) (lf 7895990175650529263644) (lf 5838921751) (lf 5838921751)) (node (lf 4094009373) (lf 131955623329876) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 1107960283043332104) (lf 8523604055) (lf 8523604055)) (lf 3473695)) (node (node (lf 1351843) (lf 8265006123018195828766) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 882790748645785614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 9932767252) (lf 15906676901) (lf 15906676901)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 954857684640227372) (lf 1409392645) (lf 1409392645)) (node (lf 855780147877691534) (lf 8265006131814288850990) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 1130512370469748792) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 135254426697816) (lf 1974385) (lf 1974385))) (node (node (lf 96217938911371) (lf 14228414548) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 105565330604086) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311374647496) (lf 7969660047360073564168) (lf 119311374647496) (lf 119311374647496)) (node (lf 14020088513050675347516) (lf 1153055658313941062) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825393685) (lf 819740902544556060) (lf 3825393685) (lf 3825393685)) (node (lf 4362592287) (lf 15033417824) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474265) (lf 82472767504396) (lf 141302345474265) (lf 141302345474265)) (lf 3244337)) (node (node (lf 125906229502117) (lf 131951999451166) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 85222083919892) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 9076897043945958047764) (lf 16577798375) (lf 16577798375)) (lf 3195253))) (node (node (node (lf 7231862348606289805445) (lf 11677491246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691421747) (lf 8855446057362144362542) (lf 3691421747) (lf 3691421747)) (node (lf 8117540287063797563540) (lf 1130533261996294212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663541480) (lf 1153022670817132582) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 663565) (lf 1135030264486920288) (lf 663565) (lf 663565)) (node (lf 12953526455) (lf 138550679928886) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 17180983304) (lf 1827019) (lf 1827019)) (node (lf 141303419248833) (lf 8781713156148537688168) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1286299) (lf 9298122869240100470812) (lf 1286299) (lf 1286299)) (node (lf 141300197744825) (lf 137997836746760) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 82472901722126) (lf 1892581) (lf 1892581)) (lf 3522881)) (node (node (lf 12416508069) (lf 7822230229749414133804) (lf 12416508069) (lf 12416508069)) (node (lf 119310502109321) (lf 1130537656955863062) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551784008) (lf 1153049058022850582) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 98966986276916) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337364) (lf 819754096684089396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 138004279394384) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576213) (lf 1044936275599687736) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670547) (lf 6641539521041959993372) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564827) (lf 1008911878103760960) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 7969876220142187741192) (lf 15101305045) (lf 15101305045)) (lf 3244301)) (node (node (lf 10551960965571011592206) (lf 94568603549726) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940559313576148996) (lf 137998105182220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 135249460641806) (lf 7315726437) (lf 7315726437)) (lf 3490133)) (node (node (lf 1400875) (lf 9298023798844391161900) (lf 1400875) (lf 1400875)) (node (lf 14832672909) (lf 16846094424) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930605) (lf 12348686392) (lf 68727060930605) (lf 68727060930605)) (lf 1008895937198424092)))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674252) (lf 11543756844) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 794705) (lf 1130512369261789222) (lf 794705) (lf 794705)) (node (lf 7584210991) (lf 17181491270) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246859) (lf 105561572532288) (lf 10537246859) (lf 10537246859)) (node (lf 65424767508519) (lf 963869284760207412) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 1130538762775740532) (lf 6510288983) (lf 6510288983)) (node (lf 135805189939383) (lf 8781623064364780814404) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782145171) (lf 7084360458003596869660) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 1135023662786642004) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 9076770936559321677832) (lf 8523603999) (lf 8523603999)) (lf 3195173)) (node (node (lf 1351717) (lf 9298059819944828796958) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 85221681266702) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 134150351650836) (lf 1892455) (lf 1892455)) (lf 3195235))) (node (node (node (lf 4630683653) (lf 11544059948) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 8855337970971087274030) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762089264516544363790356) (lf 1130534360702631992) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211049) (lf 17181769832) (lf 7584211049) (lf 7584211049))) (node (node (lf 95667109314694) (lf 1135023667417153620) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 116560447045686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 7969669054559328321544) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 140751984590928) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5973155863) (lf 105563585773596) (lf 5973155863) (lf 5973155863)) (node (lf 8523341879) (lf 16912466044) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668572) (lf 118756651761676) (lf 140752589668572) (lf 140752589668572)) (lf 3424565)) (node (node (lf 10847144907794593103878) (lf 1134993975972691998) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 10067337238) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 10066984982) (lf 16040911047) (lf 16040911047)) (lf 3211639))) (node (node (node (lf 2617319431) (lf 819754099167117364) (lf 2617319431) (lf 2617319431)) (node (lf 16308936883) (lf 131953073193006) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834291348) (lf 108862053679174) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 1062940778772955174) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (node (lf 499739) (lf 7896161332227578953792) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 8781388844198808289288) (lf 2056403) (lf 2056403)) (lf 1157563658807279808)) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 140750441922748) (lf 1071941932593037320) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876131) (lf 1153003977508569102) (lf 1876131) (lf 1876131)) (lf 3293509)) (node (node (lf 15637880999) (lf 98967589650476) (lf 15637880999) (lf 15637880999)) (node (lf 972888033719779464) (lf 16845684774) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789388489) (lf 11006509092) (lf 132506789388489) (lf 132506789388489)) (lf 3441023))) (node (node (node (lf 1122313) (lf 1008913531129298998) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 8855301945472603127860) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415303) (lf 138005084799056) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 140749837041720) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136348821) (lf 7895918118056491204636) (lf 117110136348821) (lf 117110136348821)) (node (lf 1400987) (lf 116561655005256) (lf 1400987) (lf 1400987)) (node (lf 1810645) (lf 1153029265873731592) (lf 1810645) (lf 1810645)) (lf 3178773)) (node (node (lf 105014031999119) (lf 95668115193886) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369576645) (lf 1130534357749841932) (lf 15369576645) (lf 15369576645)) (node (lf 7852630117) (lf 9076626824669780443150) (lf 7852630117) (lf 7852630117)) (lf 3424599)) (node (node (lf 15772000427) (lf 900814491930394668) (lf 15772000427) (lf 15772000427)) (node (lf 120959836651660) (lf 16846258284) (lf 120959836651660) (lf 120959836651660)) (node (lf 132507057873069) (lf 17181376568) (lf 132507057873069) (lf 132507057873069)) (lf 10940022812))))) (node (node (node (node (node (lf 548869) (lf 107212853723164) (lf 548869) (lf 548869)) (node (lf 3020251173) (lf 8855401020266358947884) (lf 3020251173) (lf 3020251173)) (node (lf 7449747527) (lf 2097307) (lf 7449747527) (lf 7449747527)) (node (lf 16980517101) (lf 129755526299716) (lf 16980517101) (lf 16980517101))) (node (node (lf 1006739467) (lf 100066497904694) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 8855337974269622157364) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 1130534362850115672) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513849524) (lf 891820483728162884) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087049461892) (lf 6641602571436743295004) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 1080973870188331080) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 9002902895471056437256) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 999903581552459918) (lf 98966650126366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5839069255) (lf 1130485979371716622) (lf 5839069255) (lf 5839069255)) (node (lf 6778560549) (lf 140747018469390) (lf 6778560549) (lf 6778560549)) (lf 3473755))) (node (node (node (lf 1335443) (lf 864785697394393132) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 7379517380278345973806) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1130533259983028262) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 16375513168) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11611119757) (lf 13423108168) (lf 11611119757) (lf 11611119757)) (node (lf 101717107957927) (lf 9298239976024551850036) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 8707493781512778776584) (lf 6510288969) (lf 6510288969)) (node (lf 1112522164304265398) (lf 1071965570347958342) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 819742003734659206) (lf 98966515908636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091061) (lf 1080981566769725526) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 9003074032256896827400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162407)) (node (node (lf 88255274414894044026257412) (lf 8265105202209998159902) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453641) (lf 1130485979774369812) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 7969885233938512265236) (lf 7986864231) (lf 7986864231)) (lf 3211625))) (node (node (node (lf 13221568645) (lf 107213927465004) (lf 13221568645) (lf 13221568645)) (node (lf 925743) (lf 116559910174766) (lf 925743) (lf 925743)) (node (lf 117112149942421) (lf 1130512371275055172) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161873) (lf 17181868148) (lf 7584161873) (lf 7584161873))) (node (node (lf 122893) (lf 1135024764781297750) (lf 122893) (lf 122893)) (node (lf 1515577) (lf 9298122883533751631926) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 108860778528776) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902529118) (lf 1099008059235991632) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1261038683465875464) (lf 8265096193911231774748) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953575599) (lf 1130493675550572552) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 7305739392490930634764) (lf 876647) (lf 876647)) (lf 3440955)) (node (node (lf 15503581351) (lf 8264925065921484406828) (lf 15503581351) (lf 15503581351)) (node (lf 119310502125765) (lf 1130512368188047382) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266164902) (lf 17181098006) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 1008905283517022260) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 7084369478396991160372) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1130531063107223622) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 1153049059096592422) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 8265105220901695832128) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1153012773199069192) (lf 1810525) (lf 1810525)) (lf 3219847)) (node (node (lf 846763051944411276) (lf 6420241643651337650206) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 10403020812) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 108861181181966) (lf 1990891) (lf 1990891)) (lf 3457353)) (node (node (lf 15637880969) (lf 8264961094718503436332) (lf 15637880969) (lf 15637880969)) (node (lf 1663051) (lf 13288128539) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 11140726822) (lf 7449976939) (lf 7449976939)) (lf 878296495806578716)))) (node (node (node (node (lf 1106053) (lf 900806791725080606) (lf 1106053) (lf 1106053)) (node (lf 7315234829) (lf 8855446056262632734764) (lf 7315234829) (lf 7315234829)) (node (lf 7449665551) (lf 1130512369127571492) (lf 7449665551) (lf 7449665551)) (node (lf 139104127590573) (lf 13288210502) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 1008911880586788928) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 8265096207105371308084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 1130537662458789992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260759) (lf 1153030369411907652) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3691241495) (lf 774704906270769180) (lf 3691241495) (lf 3691241495)) (node (lf 4094074925) (lf 117661971955796) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1062924286098538504) (lf 8523620447) (lf 8523620447)) (lf 3359007)) (node (node (lf 319523) (lf 8264961087021922041886) (lf 319523) (lf 319523)) (node (lf 1035945575462789314) (lf 1130493675953225742) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 90169885884436) (lf 15638241445) (lf 15638241445)) (lf 3408225))) (node (node (node (lf 872488965) (lf 900814488306475052) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 819750798149206062) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 1130538757541249062) (lf 14295916691) (lf 14295916691)) (node (lf 131957436268718) (lf 129756868477016) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 253967) (lf 109962102554696) (lf 253967) (lf 253967)) (node (lf 135802505339063) (lf 1135006070600597556) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622493385) (lf 8707502788712033533960) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056435) (lf 9076770970644182138950) (lf 2056435) (lf 2056435))) (node (node (lf 963870386419851398) (lf 7822239228152575868956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 78074720927756) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309863)) (node (node (lf 12148056197) (lf 123155906297886) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852101) (lf 1130504671472320532) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 1153040261795479572) (lf 7986798631) (lf 7986798631)) (lf 3309933))) (node (node (node (lf 11074183301) (lf 1080959579020197934) (lf 11074183301) (lf 11074183301)) (node (lf 925761) (lf 117659421818926) (lf 925761) (lf 925761)) (node (lf 121510330671253) (lf 1130522266879852612) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347177) (lf 1153049058962374692) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 663567) (lf 15033172035) (lf 663567) (lf 663567)) (node (lf 4362543157) (lf 1008906380545622070) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 129751499767816) (lf 2056413) (lf 2056413)) (node (lf 141304224686305) (lf 8707908156658962727000) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1261056277933621256) (lf 954848891365916700) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12819226783) (lf 891797947497889800) (lf 12819226783) (lf 12819226783)) (node (lf 876611) (lf 140746884251660) (lf 876611) (lf 876611)) (lf 3408193)) (node (node (lf 100617059360903) (lf 783720901618548780) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125705) (lf 1130531059885998102) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960349040712) (lf 1107967979624726550) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 8855256909476329340980) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 1130537660177088582) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329300533) (lf 891813886658396216) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46732801187861) (lf 1597566) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056381) (lf 8855446067257749012544) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 1153022668803866632) (lf 8389369941) (lf 8389369941)) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 7822194193255813709854) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 1130504670935449612) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 129751902421006) (lf 1990819) (lf 1990819)) (lf 3391829)) (node (node (lf 1044936279761125512) (lf 8265006130714777223212) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13624713357) (lf 2056272) (lf 13624713357) (lf 13624713357)) (node (lf 9224444023324234301610) (lf 17181229094) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 954852741669879836)))) (node (node (node (node (lf 1597573) (lf 1080950779504255006) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 131952938975276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223433) (lf 1130504672680280102) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 130855172161606) (lf 1957999) (lf 1957999))) (node (node (lf 3020136461) (lf 12885450816) (lf 3020136461) (lf 3020136461)) (node (lf 9002857885867424645268) (lf 954862085505450036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 1130537662861443182) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 1098986069003206724) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447049751) (lf 8264925057125391384604) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 1080980467258097748) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 140746615816200) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 1368227) (lf 105563719991326) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 1130511268139532302) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 118757188632596) (lf 16443547845) (lf 16443547845)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 1008900885470511148) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 8855301942174068244526) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 138001057972280) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 17181638744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911367) (lf 14227767363) (lf 96217938911367) (lf 96217938911367)) (node (lf 100617327796375) (lf 9298023804341949300790) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 82472499068936) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675216444) (lf 1153056757825585222) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5972877333) (lf 7822284264148849655836) (lf 5972877333) (lf 5972877333)) (node (lf 8523358271) (lf 1135030259856408672) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942040) (lf 90169349013516) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3277107)) (node (node (lf 8412526040113556504708) (lf 1080950780444147742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 1130531059751780372) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 91269531746326) (lf 15638257863) (lf 15638257863)) (lf 3277173))) (node (node (node (lf 1105927) (lf 13087653934) (lf 1105927) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 123156980039726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406036) (lf 1130534361507938372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753663525096) (lf 882796791798988838) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 663561) (lf 123156242088032) (lf 663561) (lf 663561)) (node (lf 12953526453) (lf 12214845494) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 7231862342004387381256) (lf 2056415) (lf 2056415)) (node (lf 141304157569248) (lf 1153055660595642472) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1302683) (lf 963856090620674076) (lf 1302683) (lf 1302683)) (node (lf 141300197728441) (lf 1130522262853320712) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 7305586271203111387150) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 11208532105) (lf 7896017206044386557996) (lf 11208532105) (lf 11208532105)) (node (lf 128106595131529) (lf 1130538756467507222) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 1153052356557783062) (lf 132506789404873) (lf 132506789404873)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 98964502765620) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740197) (lf 7822284277342989189172) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 138004547862608) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576181) (lf 1062950674377605176) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283283) (lf 7084261378811794538524) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056383) (lf 131954281152576) (lf 2056383) (lf 2056383)) (node (lf 1843421) (lf 8560172030501967134728) (lf 1843421) (lf 1843421)) (lf 3408145)) (node (node (lf 10551960982613777399830) (lf 774706005782396958) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 972862741059141644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 17181032462) (lf 7852597349) (lf 7852597349)) (lf 3539285)) (node (node (lf 3154485291) (lf 864785694911365164) (lf 3154485291) (lf 3154485291)) (node (lf 15906414733) (lf 15570526312) (lf 15906414733) (lf 15906414733)) (node (lf 13429788193594314408036) (lf 118759604551736) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 1008913529384468508)))) (node (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 1135001672554086444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 925777) (lf 91269867634726) (lf 925777) (lf 925777)) (node (lf 8523735147) (lf 14496235600) (lf 8523735147) (lf 8523735147))) (node (node (lf 11610988683) (lf 107215269642304) (lf 11610988683) (lf 11610988683)) (node (lf 65424767508503) (lf 8855446060660679245876) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 140754334695542) (lf 5973401673) (lf 5973401673)) (node (lf 135805928259798) (lf 1153040265016705092) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985488007) (lf 7379508363183486566428) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559197) (lf 8855446079352376918102) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 1153040260990173192) (lf 15101321431) (lf 15101321431)) (lf 3227941)) (node (node (lf 10773132750418740527108) (lf 900806795349000222) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 137998239399950) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 135249863294996) (lf 7449944167) (lf 7449944167)) (lf 3228003))) (node (node (node (lf 4630814725) (lf 11543273516) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 109962840309806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 1130537659237564472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211025) (lf 135255768875116) (lf 7584211025) (lf 7584211025))) (node (node (lf 95668115988618) (lf 1080981571400237142) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653869361651925142) (lf 954863185017077814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 8707538817509052563464) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 1062977062656868432) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3825377289) (lf 9298023790048298139676) (lf 3825377289) (lf 3825377289)) (node (lf 4228243487) (lf 1130480481410842632) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668568) (lf 134149814779916) (lf 140752589668568) (lf 140752589668568)) (lf 3506485)) (node (node (lf 10847144912192639614982) (lf 7084333445201925619756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 16845553686) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 118757322850326) (lf 16040911015) (lf 16040911015)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 878307492533633076) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 1080959576537169966) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 138001997496390) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 1071947978161913894) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 1135039058432458864) (lf 12013707411) (lf 12013707411)) (node (lf 516147) (lf 8265096213702441074752) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 7231871349203642138632) (lf 1728667) (lf 1728667)) (lf 141303352131776)) (node (node (lf 10478020865789331144716) (lf 1080949680932519964) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140750441922744) (lf 1130534357481406472) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 90169483231246) (lf 1925351) (lf 1925351)) (lf 3342661)) (node (node (lf 15637733513) (lf 9297969755648862617644) (lf 15637733513) (lf 15637733513)) (node (lf 1044945627757707400) (lf 16845832248) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145189) (lf 118758262374436) (lf 16175145189) (lf 16175145189)) (lf 3473791))) (node (node (node (lf 598025) (lf 12215148598) (lf 598025) (lf 598025)) (node (lf 103916265447589) (lf 105565196386356) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 138005219033168) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664330421) (lf 9076843020541638803512) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283269) (lf 8264852999531353325596) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056363) (lf 8855401035659521736776) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 891787498379329544) (lf 16980353237) (lf 16980353237)) (lf 3408153)) (node (node (lf 122606218043535) (lf 783713205037154334) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490495621) (lf 1130537656284774412) (lf 13490495621) (lf 13490495621)) (node (lf 7315693637) (lf 7969885230639977381902) (lf 7315693637) (lf 7315693637)) (lf 3490135)) (node (node (lf 11745452171) (lf 7896161321232462676012) (lf 11745452171) (lf 11745452171)) (node (lf 129755929673868) (lf 16846274670) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484331) (lf 108864805060676) (lf 16980484331) (lf 16980484331)) (lf 10469531676))))) (node (node (node (node (node (lf 90119) (lf 810737553727979550) (lf 90119) (lf 90119)) (node (lf 59926403964941) (lf 117659287601196) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436399631) (lf 2097403) (lf 5436399631) (lf 5436399631)) (node (lf 139104396091565) (lf 130855037943876) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 100064014393398) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 109963242962996) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 1130538760896692312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1103514964915290292) (lf 7969885260326791331908) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087519248516) (lf 7084324429206577840156) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575917) (lf 138551887888456) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1153030365385375752) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 8191210140077751713934) (lf 9297969747952281223198) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821732469624815622) (lf 10403037198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 9076770939857856561166) (lf 15906709733) (lf 15906709733)) (lf 3539291))) (node (node (node (lf 1597587) (lf 864785690951942188) (lf 1597587) (lf 1597587)) (node (lf 7449468943) (lf 7896026214343152943150) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 1071947981182058534) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268774) (lf 16509747280) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 774704907278172292) (lf 13422362691) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107957911) (lf 1080962875072053300) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509781) (lf 1152998479547695112) (lf 123709622509781) (lf 123709622509781)) (node (lf 1024123) (lf 1098987168514834502) (lf 1024123) (lf 1024123))) (node (node (lf 963857191810515078) (lf 9297969746852769595420) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12684992669) (lf 138552827412566) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 1153052355618258952) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211559)) (node (node (lf 12148121765) (lf 8855401012569777553438) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 9932333076) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 1153030366190682132) (lf 7449927751) (lf 7449927751)) (lf 3309929))) (node (node (node (lf 10000375941) (lf 864786796906020910) (lf 10000375941) (lf 10000375941)) (node (lf 532525) (lf 9298113871936450363438) (lf 532525) (lf 532525)) (node (lf 134704738771141) (lf 107762542051396) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 17181884534) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435940877) (lf 117660831432790) (lf 5435940877) (lf 5435940877)) (node (lf 35737953558581) (lf 963870384271835190) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 9127460872) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902398014) (lf 1108016358136594512) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1261056275651919880) (lf 8855392004271011168284) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953575583) (lf 1130494775062216712) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 8560117989505461846028) (lf 942183) (lf 942183)) (lf 3506491)) (node (node (lf 12282290311) (lf 8855220876281263800364) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147973) (lf 85222218137622) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 7305658333195195957270) (lf 1908841) (lf 1908841)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 1008913530995081268) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 7822239241346715402292) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1130533262130511942) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 7305793459875714990136) (lf 2007157) (lf 2007157))) (node (node (lf 3557007381) (lf 16913031292) (lf 3557007381) (lf 3557007381)) (node (lf 1548467) (lf 8855401031261475225664) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 7231952413996934955016) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 990878240020267148) (lf 6641602572536254922782) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 16845471756) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 9530114062) (lf 1925315) (lf 1925315)) (lf 3359055)) (node (node (lf 101166211170440) (lf 100067101294636) (lf 101166211170440) (lf 101166211170440)) (node (lf 1925323) (lf 13288824902) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 118758396592166) (lf 16040960235) (lf 16040960235)) (lf 810737553593761820)))) (node (node (node (node (lf 1138821) (lf 900827138461597726) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 123156845821996) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879407054918) (lf 1130531060825522212) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15906676909) (lf 118760544075846) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 1008913531800387648) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 8855392017465150701620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 1130538761970434152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260727) (lf 972885277557784644) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838725143) (lf 7084333436405832597532) (lf 5838725143) (lf 5838725143)) (node (lf 4094074909) (lf 123159530176596) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1071931485487497224) (lf 6510338079) (lf 6510338079)) (lf 3408159)) (node (node (lf 352291) (lf 100066161770526) (lf 352291) (lf 352291)) (node (lf 963880284776317062) (lf 747682759824424974) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 101165002326036) (lf 16443613413) (lf 16443613413)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 900827139401121836) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 7822284274044454305838) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 140754334040102) (lf 16309215443) (lf 16309215443)) (node (lf 131957436235950) (lf 130856380121176) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 385039) (lf 109964250038344) (lf 385039) (lf 385039)) (node (lf 101717107859607) (lf 7822284278442500816950) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905638600) (lf 81372987424776) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056427) (lf 1153040265150922822) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551422750854) (lf 7896026204447548293148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 9298240000213807661152) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 1152999579327774732) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3326247)) (node (node (lf 15369412773) (lf 9298167906335885885470) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874309) (lf 1130511268542185492) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 8707908119275567382548) (lf 6912794663) (lf 6912794663)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 1080971124630487086) (lf 13221666949) (lf 13221666949)) (node (lf 1369155863667130412) (lf 9298122879135705120814) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 134704470204565) (lf 1044942876092203076) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990184) (lf 828753596270444582) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 106505) (lf 15033983072) (lf 106505) (lf 106505)) (node (lf 106115288719541) (lf 131953610063926) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 134149546344456) (lf 1810587) (lf 1810587)) (node (lf 141304224686273) (lf 1153049062452035672) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 237595) (lf 8855401011470265925660) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 1130512367248523272) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 8707908114877520871436) (lf 942147) (lf 942147)) (lf 3440961)) (node (node (lf 127005875364007) (lf 6715425585324827770924) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1130533258909286422) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621353597059760200) (lf 140747555340310) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3441021))) (node (node (node (lf 10134610055) (lf 13087703092) (lf 10134610055) (lf 10134610055)) (node (lf 93089501971846011145191444) (lf 100067638165556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748167) (lf 1130538759688732742) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 9076689898154307928120) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 138549404876924) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564851) (lf 123158187999296) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 7305793433487435923464) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 1302559) (lf 7895981169550786134046) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 1130511268005314572) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 130851414065166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424597)) (node (node (lf 127555698213000) (lf 8855301941074556616748) (lf 127555698213000) (lf 127555698213000)) (node (lf 15906463885) (lf 14496235547) (lf 15906463885) (lf 15906463885)) (node (lf 1941613) (lf 107764488110136) (lf 1941613) (lf 1941613)) (lf 954848888547205148)))) (node (node (node (node (lf 1138823) (lf 10603487262) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 1080958477025542188) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 663625) (lf 1130511269750145062) (lf 663625) (lf 663625)) (node (lf 8523751535) (lf 134153707094086) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887652997285959254020) (lf 13087801408) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1499191) (lf 8855401024664405458996) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1130538762373087342) (lf 5973401685) (lf 5973401685)) (node (lf 13798700558169410289718) (lf 140750642348100) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100615985488019) (lf 95667980976156) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107741) (lf 138552693194836) (lf 8389107741) (lf 8389107741)) (node (lf 1040479) (lf 8560262102494514708488) (lf 1040479) (lf 1040479)) (lf 3522847)) (node (node (lf 1400995) (lf 8855337962174994251806) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 891797947900542990) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 127553281785876) (lf 16443547813) (lf 16443547813)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 1080958479508570156) (lf 4630618117) (lf 4630618117)) (node (lf 1071952929991475342) (lf 105564793733166) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 1130522266074546232) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211053) (lf 130857453863016) (lf 7584211053) (lf 7584211053))) (node (node (lf 783713206178758790) (lf 14228676692) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968320663) (lf 109963377180726) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671304) (lf 6124994647185017716744) (lf 123159866671304) (lf 123159866671304)) (node (lf 14020088513050138345532) (lf 1044953867785797712) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3825393673) (lf 7896071240443822080028) (lf 3825393673) (lf 3825393673)) (node (lf 4228309039) (lf 138554572243056) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 101164465455116) (lf 123709958095064) (lf 123709958095064)) (lf 3375413)) (node (node (lf 10846928735012479320070) (lf 138549069316126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 1130537656821645332) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 101165136543766) (lf 15638257831) (lf 15638257831)) (lf 3342709))) (node (node (node (lf 1006706695) (lf 95668451393582) (lf 1006706695) (lf 1006706695)) (node (lf 12282405043) (lf 9298167915131978907694) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 1130537660042870852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 891803991053746214) (lf 1990771) (lf 1990771))) (node (node (lf 1225023080049508360) (lf 16107462768) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 105565532897460) (lf 7896107289032050409536) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826971) (lf 7305649318299359805448) (lf 1826971) (lf 1826971)) (lf 141304157569216)) (node (node (lf 1269907) (lf 8855446047466539712540) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 1130531058946473992) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 7969669057857863204878) (lf 1990885) (lf 1990885)) (lf 3178821)) (node (node (lf 15637733541) (lf 8264952087519248678956) (lf 15637733541) (lf 15637733541)) (node (lf 128107668906121) (lf 11007123492) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175145191) (lf 91270471270436) (lf 16175145191) (lf 16175145191)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 864791188308672547) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 7896071253637961613364) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 130852286480464) (lf 135804653084887) (lf 135804653084887)) (node (lf 134706483601589) (lf 1071957873766563896) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516339626117) (lf 7379409283991684235292) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466539) (lf 138551351017536) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 8707745983091911983112) (lf 16980386013) (lf 16980386013)) (lf 3457297)) (node (node (lf 10551960982613777399822) (lf 7084333437505344225310) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940565910645915652) (lf 1130522263121756172) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 747675608838094862) (lf 7047258181) (lf 7047258181)) (lf 3359063)) (node (node (lf 11745468587) (lf 8855337969871575646252) (lf 11745468587) (lf 11745468587)) (node (lf 15906611341) (lf 16846225512) (lf 15906611341) (lf 15906611341)) (node (lf 13429734148749317144620) (lf 127555697705016) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 1080971123422527516)))) (node (node (node (node (lf 1204363) (lf 1134993975838007326) (lf 1204363) (lf 1204363)) (node (lf 1062952877763625100) (lf 8264952088618760306734) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223433) (lf 137999850012710) (lf 6510223433) (lf 6510223433)) (node (lf 8523735143) (lf 15570108496) (lf 8523735143) (lf 8523735143))) (node (node (lf 95118293049477) (lf 954873077803057219) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633258007) (lf 123157382692916) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 76974940848136) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928259766) (lf 972886377069412422) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171532423) (lf 7822230220953321111580) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980123837) (lf 123159664394326) (lf 16980123837) (lf 16980123837)) (node (lf 15101321375) (lf 8707908112678497615880) (lf 15101321375) (lf 15101321375)) (lf 3260709)) (node (node (lf 10773348927599370608674) (lf 8855392005370522796062) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 40136939708425) (lf 1130531059349127182) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 17181081620) (lf 7986815079) (lf 7986815079)) (lf 3260771))) (node (node (node (lf 9463472261) (lf 13087637548) (lf 9463472261) (lf 9463472261)) (node (lf 4362461229) (lf 900815591442022446) (lf 4362461229) (lf 4362461229)) (node (lf 102762974708232082422267924) (lf 1130538758749208632) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695761) (lf 135255903092846) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95668115988614) (lf 14362632278) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076626847213796245654) (lf 8265105215404137693238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 91268592222216) (lf 1007709) (lf 1007709)) (node (lf 9445872513900345000124) (lf 1071984262045827152) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5972860937) (lf 864776898818342940) (lf 5972860937) (lf 5972860937)) (node (lf 8523341871) (lf 1130481580922486792) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652184) (lf 135249326424076) (lf 140752589652184) (lf 140752589652184)) (lf 3424567)) (node (node (lf 88859811120685952352403462) (lf 7379481350381815316524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 1130494776001740822) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 130851950936086) (lf 16577781959) (lf 16577781959)) (lf 3277175))) (node (node (node (lf 2617368583) (lf 900818886352986164) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 138550143057966) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 972886381565771846) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 1098969576328790054) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 1135039055815114819) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 116561118134336) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 7305658325498614562824) (lf 2056395) (lf 2056395)) (lf 1157563658807279808)) (node (node (lf 10478164998020038606868) (lf 138548935098396) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441906360) (lf 1130538755527983112) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990887) (lf 91268994875406) (lf 1990887) (lf 1990887)) (lf 3162439)) (node (node (lf 12416491657) (lf 810742499382820908) (lf 12416491657) (lf 12416491657)) (node (lf 8560262138234951729288) (lf 13153894427) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 127554355527716) (lf 15638241481) (lf 15638241481)) (lf 3506559))) (node (node (node (lf 13490004103) (lf 12214362166) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 9298023803242437673012) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 17181925456) (lf 135804250415255) (lf 135804250415255)) (node (lf 134705544077493) (lf 1153049060304551992) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 810733704834072708) (lf 86871887822876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056347) (lf 117661166649416) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 7969885227341442498568) (lf 14832803997) (lf 14832803997)) (lf 3424537)) (node (node (lf 855771350710796430) (lf 7084360459103108497438) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369674949) (lf 698139315632504846) (lf 15369674949) (lf 15369674949)) (node (lf 7315693605) (lf 9076689875064563744782) (lf 7315693605) (lf 7315693605)) (lf 3539287)) (node (node (lf 15772016811) (lf 8265096202707324796972) (lf 15772016811) (lf 15772016811)) (node (lf 129757137682572) (lf 16846323828) (lf 129757137682572) (lf 129757137682572)) (node (lf 15906726061) (lf 13153992772) (lf 15906726061) (lf 15906726061)) (lf 13087506460))))) (node (node (node (node (node (lf 548883) (lf 819741998096760862) (lf 548883) (lf 548883)) (node (lf 3020201997) (lf 9298122878036193493036) (lf 3020201997) (lf 3020201997)) (node (lf 7449747471) (lf 1130504672546062372) (lf 7449747471) (lf 7449747471)) (node (lf 16175177901) (lf 135253084520516) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476770955) (lf 954868679756505152) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 9298059832039456702516) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 1130533264412213352) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041811574325428) (lf 8560181070686570725444) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237015) (lf 7895981168451274506268) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 13422805064) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 972852292208951304) (lf 6510338135) (lf 6510338135)) (lf 3490077)) (node (node (lf 1335331) (lf 810734802801426462) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 16845488142) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1153049057485979662) (lf 16443580645) (lf 16443580645)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 878307491996762156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 8264961095818015064110) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 1130534359494672422) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796782) (lf 2097232) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 138550545711156) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764553) (lf 78074452492296) (lf 119311441764553) (lf 119311441764553)) (node (lf 1040507) (lf 140750776565830) (lf 1040507) (lf 1040507))) (node (node (lf 963870386419851410) (lf 810733703289798684) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091053) (lf 14362329174) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 1153055654153191432) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227943)) (node (node (lf 11611185285) (lf 117658348077086) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 1130493676355878932) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 140747421122580) (lf 7449927719) (lf 7449927719)) (lf 3195245))) (node (node (node (lf 11074117765) (lf 900815593925050414) (lf 11074117765) (lf 11074117765)) (node (lf 7583834157) (lf 954858786970566702) (lf 7583834157) (lf 7583834157)) (node (lf 119311307415701) (lf 138001863278660) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363565) (lf 1153030367264423972) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 122889) (lf 1080987066810892384) (lf 122889) (lf 122889)) (node (lf 3825655861) (lf 8855446061760190873654) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 118756383326216) (lf 1810643) (lf 1810643)) (node (lf 14093884496544365527102) (lf 140753863868496) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1261056277933637652) (lf 116558702215196) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12819292335) (lf 1130504670667014152) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 891789697402585100) (lf 843843) (lf 843843)) (lf 3350935)) (node (node (lf 15503646887) (lf 95669054717996) (lf 15503646887) (lf 15503646887)) (node (lf 110514274869385) (lf 137998776270870) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1153030366324899862) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 1080962874132160564) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 7896026217641687826484) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 1071965573368102982) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415253) (lf 882806687403638840) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5704491029) (lf 1335422) (lf 5704491029) (lf 5704491029)) (node (lf 1548459) (lf 117660629778496) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 7305739390291907379208) (lf 8389402717) (lf 8389402717)) (lf 3416479)) (node (node (lf 990895282651873428) (lf 7084324430306089467934) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 1130493675819008012) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 118756785979406) (lf 1925283) (lf 1925283)) (lf 3457359)) (node (node (lf 127555698213028) (lf 819749698637578284) (lf 127555698213028) (lf 127555698213028)) (node (lf 1663115) (lf 16845946950) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 130853024677926) (lf 15906726059) (lf 15906726059)) (lf 864776894858919964)))) (node (node (node (node (lf 1204357) (lf 954849988058832926) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 9298167914032467279916) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322848423588385046542) (lf 1130534359360454692) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16980484269) (lf 127556637229126) (lf 16980484269) (lf 16980484269))) (node (node (lf 7453250302387237781643) (lf 1080969474624847936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 116560312827956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1130534364192292972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 1044942872669454404) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5838659591) (lf 7822203199355556839452) (lf 5838659591) (lf 5838659591)) (node (lf 8389107765) (lf 1008922873220038740) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 1098953083654373384) (lf 778327) (lf 778327)) (lf 3440927)) (node (node (lf 417827) (lf 7822284265248361283614) (lf 417827) (lf 417827)) (node (lf 1035937878814244998) (lf 1130494775464869902) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 107762072190996) (lf 15906676933) (lf 15906676933)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 954857689941966892) (lf 4630585349) (lf 4630585349)) (node (lf 131404458745999) (lf 7896071250339426730030) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 1130511270958104632) (lf 14430134419) (lf 14430134419)) (node (lf 131407344877742) (lf 134154915053656) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3154370575) (lf 1080980466318344259) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669479) (lf 8265006136212335362102) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687700) (lf 7305577260705321746440) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072701) (lf 1153049061244076102) (lf 2072701) (lf 2072701))) (node (node (lf 1543675913) (lf 100066027552796) (lf 1543675913) (lf 1543675913)) (node (lf 4362592303) (lf 138553498501216) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 81373255860236) (lf 141302345490649) (lf 141302345490649)) (lf 3178801)) (node (node (lf 99517413499013) (lf 1008893186406088734) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 1130512368053829652) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1153049057888632852) (lf 16040927463) (lf 16040927463)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 11678277678) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 963865986225324078) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1130531062973005892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753663541484) (lf 9076626837863919976486) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5435924489) (lf 1135030262339436640) (lf 5435924489) (lf 5435924489)) (node (lf 12416639157) (lf 1080963974583681078) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 135249057988616) (lf 1827027) (lf 1827027)) (node (lf 141304224555201) (lf 1153055659521900632) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 253979) (lf 117658213859356) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 85221278613512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 81373390077966) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497)) (node (node (lf 8486322024707295297670) (lf 7084360466799689891884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 1130534358420930582) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621357445551800392) (lf 8707908120375079010326) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3506557))) (node (node (node (lf 11208351879) (lf 1135006073083625524) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337380) (lf 9297978767246163886132) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415315) (lf 138003205521488) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724904574675183108148) (lf 1153030368606601272) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626131) (lf 138551552360572) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 9298167925027583557696) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 882780299124572168) (lf 8389369885) (lf 8389369885)) (lf 3547567)) (node (node (lf 10551816850382935736334) (lf 8264916051025648255006) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953940565910847266882) (lf 85221547048972) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876069) (lf 134149948997646) (lf 1876069) (lf 1876069)) (lf 3473749)) (node (node (lf 127555698196616) (lf 105564659515436) (lf 127555698196616) (lf 127555698196616)) (node (lf 15906611397) (lf 14496784472) (lf 15906611397) (lf 15906611397)) (node (lf 68726792478765) (lf 108863999754296) (lf 68726792478765) (lf 68726792478765)) (lf 963856087936163868)))) (node (node (node (node (lf 1204359) (lf 10940039198) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 138550008840236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7584096337) (lf 891803996086911014) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574767) (lf 135253218738246) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293049483) (lf 1135014321366990912) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772698647) (lf 117659824472116) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 140754334629998) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 8560262135479863541828) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532435) (lf 6715425576528734748700) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559221) (lf 14228111444) (lf 12953559221) (lf 12953559221)) (node (lf 778271) (lf 8707836055084459556872) (lf 778271) (lf 778271)) (lf 3178789)) (node (node (lf 1466531) (lf 109961766567966) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 1130512367651176462) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 130851816718356) (lf 15369543845) (lf 15369543845)) (lf 3162467))) (node (node (node (lf 2483200005) (lf 1080958476085649452) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 864786794422992942) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 1130531062167699512) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 135255500439656) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86871016292486) (lf 1135023665269669972) (lf 86871016292486) (lf 86871016292486)) (node (lf 7010591510958326464662) (lf 8265096208204882935862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 7305586267904576503816) (lf 778333) (lf 778333)) (node (lf 114852565098911132447113276) (lf 1071975465952673872) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5972877321) (lf 8265006121918684200988) (lf 5972877321) (lf 5972877321)) (node (lf 4228309023) (lf 16107159664) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 9395896332) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391797)) (node (node (lf 10847144912193109418018) (lf 10604232734) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333810761) (lf 1130538756333289492) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 108861718052886) (lf 16577847527) (lf 16577847527)) (lf 3162487))) (node (node (node (lf 1543577607) (lf 107214061682734) (lf 1543577607) (lf 1543577607)) (node (lf 12148170899) (lf 1008901982499110958) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1130538759554515012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 1153030367398641702) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (node (lf 516157) (lf 109964048269376) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 8707601867903835865096) (lf 1728715) (lf 1728715)) (lf 141304157438144)) (node (node (lf 1269899) (lf 123155772080156) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 1130533257969762312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 9076473702282449567758) (lf 1876163) (lf 1876163)) (lf 3195205)) (node (node (lf 12416508041) (lf 8855247897879028072492) (lf 12416508041) (lf 12416508041)) (node (lf 1044953874296258756) (lf 16845668388) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257865) (lf 108862657576996) (lf 15638257865) (lf 15638257865)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 900827140072210486) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025331) (lf 8265006135112823734324) (lf 134702591025331) (lf 134702591025331)) (node (lf 122610110881943) (lf 138004682096720) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664461525) (lf 1107986671322398776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525670533) (lf 7822131141761518780444) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056371) (lf 12885934144) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 9002893888271801679880) (lf 15101304989) (lf 15101304989)) (lf 3522833)) (node (node (lf 86441664369572064459407374) (lf 8855220868584682405918) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14295834821) (lf 1130531059214909452) (lf 14295834821) (lf 14295834821)) (node (lf 7047258149) (lf 828740402130911246) (lf 7047258149) (lf 7047258149)) (lf 3408215)) (node (node (lf 11611234443) (lf 109962706092076) (lf 11611234443) (lf 11611234443)) (node (lf 129757137682628) (lf 15838961772) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177963) (lf 135252279214136) (lf 16175177963) (lf 16175177963)) (lf 10469269532)))) (node (node (node (node (lf 1335435) (lf 1135014319085289502) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 1130522264866586662) (lf 7583965257) (lf 7583965257)) (node (lf 8523735087) (lf 15838576720) (lf 8523735087) (lf 8523735087))) (node (node (lf 10537246853) (lf 963880284506996808) (lf 10537246853) (lf 10537246853)) (node (lf 65424633159703) (lf 9298167918430513791028) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 7231754255613330292744) (lf 6510288981) (lf 6510288981)) (node (lf 135805928128694) (lf 1044943972181082182) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782210711) (lf 8264952078723155656732) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 131955757547606) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 1153049057083326472) (lf 14967038111) (lf 14967038111)) (lf 3309861)) (node (node (lf 10773348923200854310916) (lf 116558836432926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 1071941932995690510) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 7969876226739257507860) (lf 7047274567) (lf 7047274567)) (lf 3342691))) (node (node (node (lf 10000343173) (lf 1135014320024813612) (lf 10000343173) (lf 10000343173)) (node (lf 385069) (lf 8265096203806836424750) (lf 385069) (lf 385069)) (node (lf 102762974726248130400518164) (lf 140754334187576) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194665) (lf 17181818990) (lf 7584194665) (lf 7584194665))) (node (node (lf 783713206178758790) (lf 14362001475) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 8855401025763917086774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 101164197019656) (lf 778323) (lf 778323)) (node (lf 9445872513899808129212) (lf 140753058463824) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5973155861) (lf 7822320292945868685340) (lf 5973155861) (lf 5973155861)) (node (lf 8523341855) (lf 10402988040) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 17181016076) (lf 843877) (lf 843877)) (lf 3359035)) (node (node (lf 12282355879) (lf 7822203208151649861676) (lf 12282355879) (lf 12282355879)) (node (lf 99135164195684672269221896) (lf 1130504671606538262) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 134150485868566) (lf 16577781927) (lf 16577781927)) (lf 3342711))) (node (node (node (lf 2617434119) (lf 954862087988478004) (lf 2617434119) (lf 2617434119)) (node (lf 16308920467) (lf 11677974574) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 1130522267014070342) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 140748629082150) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 1135039060579942512) (lf 14161207443) (lf 14161207443)) (node (lf 1007679) (lf 9298113881832055013440) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 747672310303211528) (lf 1663131) (lf 1663131)) (lf 3187075)) (node (node (lf 10478164998020038606860) (lf 10470015004) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 565315) (lf 140747891343368) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 101164599672846) (lf 1892547) (lf 1892547)) (lf 3211591)) (node (node (lf 15637880997) (lf 7084369473998944649260) (lf 15637880997) (lf 15637880997)) (node (lf 1044953874296258696) (lf 13154607172) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175145161) (lf 135250937036836) (lf 16175145161) (lf 16175145161)) (lf 3539327))) (node (node (node (lf 13490004101) (lf 13087719478) (lf 13490004101) (lf 13490004101)) (node (lf 134702859493557) (lf 864790092957876276) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 1044953871208480856) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 1153055657374416952) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954848892909928580) (lf 9297870667660967264284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150015983770) (lf 123158724870216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2072797) (lf 8560181037701221892104) (lf 2072797) (lf 2072797)) (lf 3490073)) (node (node (lf 999886538786652302) (lf 7896017198347805163550) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 1130484879860072462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 1153030365788028942) (lf 7852564549) (lf 7852564549)) (lf 3359067)) (node (node (lf 8633859947400709554314) (lf 116559775957036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970471896088716) (lf 16510050422) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177957) (lf 118760409858116) (lf 16175177957) (lf 16175177957)) (lf 1134996726765027356))))))
set_option maxRecDepth 524288 in
private def p28076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x411610f80b8a03f0d8414f901f206640a6814876087e30fc41f584e0a07f162481f50438d721b523dfc7470f7d1e663e287990a9d1f0e30c8b368f6f1f0c3db5041831601647ebc5ab1fad40fe1e285e0a07b19142d78628a07719147bd503186ce40c281cc7030e1940de0fe82fea06b062c2d5829f037540c60269030a067062c2d681baa0630f3c1bf502f844206e2816c3610b5211741c2502b8016006c2c9844506fd40a63c3872a88ef16dc35185630c5d11c623b847109c1409e7dc87a09f77088c0dc448d86d20f1c7dd448b8916133c2464f7980ee3de2812c4270911408e32c85930ad940862c984451f793bb61b38eeca0270a7c809501f8b52118c1c242bf8b7a01ac1c842bd857a0bb415f501d80d616e42398390a027062c809501b83160a640dd8fc50b9d406623d8390a02f003c0058122a02b002c09250138b42017c0dd438b86d20e2a149c071071d0a3e14982e5051d4046278900f8a3614d2806c479071504ae0958d8d027a37ca095c13b0282364a093c12b002e049a805ce431bc209ac6ce500981b203f2803c66d128d40162788687895614d2341c6870aaa1a0a801c01d01323c12800c4f51fff1b2c29c4ffd8daa14ea7fdc59f0b993fe62cb81b29fef110c2704ff5810a02927f9c6590d013fc632c85930d01060e17482e30a3a060a7f7c347056d3fb606c81249fd715442a986269fd319647974fe781b2040a7f2c0f905193f8e04280b88d431aa436b469f8d3e15743504f1982a63c642704fe181e23f8239ec3431ed914f617382ef06b114ee29e84c50a750a8615087d90f821cf27f0c4fd02cd05a60a881689fbf147429a4fdd8852198a3d8c7c50f613f6e04280b683ef06540fb80269fb33b8c07e4fd7853206ea7eac34306a93f4e00c856c9fa30d8403183849f9f1c743d9c7ad0f653f3612a82fe9f97013407f4fc9832616ec2b64fc783ba084a3ddc4411f791cc63dd87309f8b18b43d0472f8f861cba7e1c017003a02da7e0c3bb07422d327dfc1f50461099661d826517691db63e0876c9f7b0d9c1e88fbb80860dfa32fc56d0d56197c27047c9879e17820d1c1891e9e068a373c7c90dce1e2c293437186be0dc27dcc7c30eb9067e0c4819e8d631a943584fb780ce02027dac2310c513ece2d785e09f5f1aac7d74fb186be15d41d683709f5f196c2704fad9f5a03440618d649f5b34ac0658d369f5719ec35e4fa981b203fa7d3c4f906ee0fe27d2c14f066e042c0b946e3829e0cec05781748dc319dc338856c8d7f1e443c9874e8303054c0c0435d899a13140c1410589fe1afa080c101001e04121adc35d05c60d6a004c0090dc61b821c9c07507253e8e29486c71f433ba43c44f9f8f1a1bf63e086fc87270da424185bd07253e7631c859b0b9d3e6e2bb819e9f33097417f4f9789f20ff27cac25505713e4e02681029f231f0c3d04f8f81b204a27c6c42709c13e2e0fa8212973f2e845cf84e08eb31e1c3ac47198f8a1c627c4c5b31f013e1e06d82fe9f0b0364390c04b050e040a372c6e50e41023e0ab808e9f07023405b438d86d20e327c0c369071d3dfe2dc85c104653de61b48f789ee7069c013470b9ee61c2a7bec613046d1f6e20786eb0e211d9e3ed87669ef717943124f798b820e3a0e7c193039d3dde06e81229eeb036409147658eca3dce3ea87889ee303dc07880269edf158c3404f6d83ea08da7b5c4f908a13da61b483929ecf1dec2944f6586d217041c94f5382a23d4a7b1c1930b82073a378c7bb0de13d8618e83589ea305447a84f5f8faa1d923d4c7bb0f513d7632c867e9eb713cc1fc4f5989ea0c8c7abc6a90d7d1d5e3e287568eeb1f543ba4f558e061e2a375c6eb0ecd1dee77a878a8ef31e4c3bd46e98dd21de27a2c1511e893d4e2808f51863605a27a7c7590f0e1c7a7a6c3191e4d3b662808ed89e971ce43e087049e8b140c7a24f498eae1f143d14f4782a6055c05b4f45865205a27a1c5e50c213d0639c87c10f991f4e3e987d50e693cfe0fa82329e7b16c42f04f3b83ea18340d482149e73154434e4f378aba158c3124f358aa2154c3124f338dda1f3a798c0910bda3c9a797c5b70d393c3e1888f0e9e5b0c641aa423b85820bd411d4f2b813e05a2794c195032e0bfa793c1f504313c9635483270c1e1b02781c6a51e053c8e03680b69e433c1c1a74f1f8e961c0e3e587029e3b069418f82129e3702cc0c14f1981be060278bc74b0e6f1f2c39b4f1586d60db42704f13884a11a2788c0e30cca114a787c4ef0be21ad2786c2551e1707d418f82fe9e130534277815c9e0f3bd43a54f0582d2059419081029e0713bc3594f018b0e1782776c59306fd1d4638b862d8f861c8a315c62b0ab618b205ec0ab1dd902ee05d801501791bbe37787508f2f1a9c28a86c68dbf1b7c3cb854e8fb71ebc3ed4eff956a0b145424efd81b2009a77dc15303053be621384529def06ac0f54ef58f961f22779c065016d3bb63538eec9de31d24777c7d50e153bb628b814f0c2a0cfc36381751dd71f74389c7930e253ba63ea87d29dcf024410c4ee586aa0b9415c4ee385a63b8618b83549dbf07d476ec31f04293b6e3e987d50e913b660a880a3064a05a2376c6ed0e0d1bce38187cb0de53b5e20b8ed58a1214a20b3c15102cd14b60a684e9060e0572295c3e507ed12de29684b70a55) (ReplayFast.packedGroup 6 0x1c82096c06d20c204b2892c0711e1942e621b90b8a16f116c14a90b6a2471d5c890c02f2211447e2d085cca23b0c6c1aa510d8b2e443288dc51f1df5446632e8260a16b0f0c85a511789023da288ac57721ed444e3a5834ea22317a40ff45638ac6154c342510f8aee166c31c90ed21ed4436027837ea21711cc23684e0a21315d41b84eed809a3bb2883c58121ed3eee2d38fbaa20b099c2c081a0a207160c1b8510187ca17aa87fc6430742172a87ec05d0ea240ba87dc065010a435287cc065010143de0198207033d43d602f829720f543ce23d90a0a1e30c7c79350ef86863b8a876c7190f46172a875c4f108a2133c29a50e98eb61b940d050e780c616b47dd50e588be0e7c1c250a78b5e429a871c041042d43860359054a1bf112408150dd8642436e2808166a1b300ec2bb90d78b96426e3d1875706e110062d0909a87f70fec2648400a17f18b486a9033003a42fa86ac5ad00c618b482281b8a17b181c326506d8aea41b485e50d3845a073e2dd81cea1a3009c08a80b4a13b427485e443188621984070507980c241e206bc0d71ab5433e1a08356a19b149c3a1878aa1971f5c36350bb83fa15b27b2c3170515171e32185c681af42ec06b4dd78c86020a043c08703fd035e6eb80d700d23d92811c34506b1035e6ad8dd9080a035a6eac499163d035e6ea90232196035a6eec44f0205035e81183951bb2035c6ee50cb879a375a864c5012165431e2b985c6a09b017c82650c5850a113a861c5b91ed1426e83a86432135035e83a86430c5a035a860c5750b9942fe14a812881e703cc07050bd806a3ec285dc4051bb142e62bf8372a047408c6ad50b7a0f640a41c250b5888e0dfa811d0a120463762859c31b02cd42c61a2817ca15f409c04150ad869205f2855c25701c142a63248538a14f19242f050a58b62416a851c50102c9174622884d707f1173e268853481af1e84041c5d10a7e173a018c51d02fd002606b803101060022776c44d1dd94286035838c811f0f9c0474c099812302c270423b868e08ea84fc2f5058142767a4906ea1373f1483750998ae6172283ac05d20e942162d081b8a0df15d42e5506ba05240ca82cc72f0369408e2028dd6a03f15cc2e8501d8c861904724501b9e6e42227d5c6d106b53e6e28e8efa9e5713dc0b24f1b8b820e42787c5a120353c160a88f048fab15c483547cb8b4242123e4c3a520dd1f061b4901c8f7b0d9c81147af80c6407a3d6c06320b11e7e0c48f9a8f3b1aa47d5479b8b121f220aec14d02b905be0a7816e82eb053c0ba47938a023caa35bc6a50d6d06760c4819c833706240cd41a1831206820afc14d02bd056e0a6815a86df0d7c1b7437586be0dd20bbc14f02ed05ce0a7817282e3053c0b841bd831606f20dac18b03690e161b083848373062c0dc41b7831606da3c8c34b1e351b2635386c88d8b1a9c36246c38d4e1b0a3a9c6a51e1d1ace35286b28d6b1a9435a46c78d4e1b1a38ac7530e291c263a987088def1d4c37b47878f261e423b8c7930ee11bfe3c986fe8ec31e1c3b047638f5e1d8a37ac7af0de91ce63e087388e871f2c3a147338f961cca3a2c7d50e89094e3d682528f0b1eb43de454f8f3e153a3c1c79d0a9d1e063cd854e89871e14261477f8f06130a3a2c77f09851d0e3c084c285c31d1417047418e860b82399c74105c1094e3998252a12f158c308505382a2414a84ac5b9071540462529010a067018c819429386d20a4a7fcc1911ff13f763558fdc820b1aa408250938a2e1b8a841c3431e5903860aa80e08cc71aac33141ff832a07fa0b1c15102c505960a8816482d705440b541b3832206ca2f5c6ad0bd51af635486bc8d771aa435d439186d20e42130c19704c105fe0a9817e830b054c0c2417d82a605f2360c6a90d813c0e18a8f02a0cb16f48324f6380ee3d8a792c4ff1e49087617a82ef057106ee2d0818b210606ea10bc21705ce0872848c3c71f01423e0358f68a11b03f47c8c01d01493c362dc8f80857f0f2c1b48479057d1c8e2cf87231f223fea3aec3471e191c1e38382e10f261d123a3c5bb0c8e1892396c7470e591c8e0c583610e461d740dd8385052a116c094508b87ce0ff2151c2a305fd42262db869aa10f3f142e550859fae420e7e285cca0071404801500d8b7a4032840c78b0ed71f2c3b5507986c241e27fbc0771ec9112e2258ff6a0ff062c11381b886e70d7c1b9507d8ae6173283dc18b037541360c585a1209941e622f83849f77062c7dd5077888e12c283ac5a1205d022604484e0a0e701c47b450718aea166c31c85caa0df15cc7fd506d9e923fea835c63f0b9541a6396854f0e8e1e7a1e4c0750791419e0388fdaa0cb0da403a84830721418e27c84529f4716cc1c7c36900d60e3a3e2c50b1f451e9e3e287a6a0c3007405f50318b1240c282fc1fb04611ed6396866f0e8e1ed2818c44720611cfe3ea873f05c140fe2d9903ea05f062c817505d814603fa82dc6590d35416614b9032a0af00fc040505586d216cc1e6838e8f7f1a543df872c88b3112425a445588aa131c22c502d80c640b21bfc36706fd414e27e81648e5f1cbc391505185ce08c2827c5550d35413614b81baa0970a14224868484eb09f413a82fea05b40b48148fd783163f5a80cc5e30be90f262d9836907924062824c55f0ac2009a823c2a505fd)) (q (ReplayFast.packedGroup 6 0xfcc178904900d601a40328067090e035c3728c490b5e016a372c15702a2029410083d50ebd0bc690882f101010f562c186e485e348445fb815702a202942fe8c1700d601a403283d480132d64004806b07964844906400980aa2cfc0048be517d210147a38b84801301940048c5901962e52004c065170a0bc4034806700a648445fb815102ae00245b180cb07e602945a58c45040237642ba86e480130d845fb839b0742311460d8bc50b1e3ef41f9818b20ea111c5b7872500122ec2178c2f117e52d2e0a88157042202923afcc4124063112372c03b16f90f5637291fd18fe3f4c62c42f180aa0bc41ea8b3e85e32fdc2c2875f22e61d7c5fb85851f662d2c5ac806500b7016c26f84d5099a136c63a8c67080a2e7a02dc2f905e208cc02d4b91988a032c5c84b899bb2032c5c44b5980aa2cfa5a7c03b0b06067a5a5c05516c62d3c01e8b4a969f2fdc3af8585209217825a5cb4b16b22d3a60bc15102ae483a3afcbf70c96300a02dc153017647f463f840b18b1015602d805517c91b9617c82f11f69016e372807100b5015602a8b6307021d7c60b8c7f23fa3f4e2058c74982f054c5ccc06f1fb51d7e17c82f102a608cc05d83810ebd016e069805a80ab015481d8bf69703006c7e94b7d86e23d3c0cf475f818e31fa02acbf716c601545f983bb076a485a3adc191008e009a02acbf301a60154372807100b51b960698f4700b7031c5cc405596c62fdc8388055005e0fcc5ef405597ee05440ab805501a6029402d820104221d6c3728dd880b7442490b405597ee002c02280550eae4424069921680ab01540aa81530ebe031c5f2859f070a116c7a3812516fa04bc5c0405582ae054c02d805900aa305c8f58b948dcb1b943cf507196c6034c8388c74a433002c7a3507197ee485c0179071213715d484d521787e631127b3cf670d6948563bd86b4a42714d43695211807a2d8a907c60701490f161e290a6a41b41247c0520b8a3205d2904c5710b95481e27783150d694816778834ea3fb31fc203840518cd31fe26f84d5099a136c5cc8b9f08062e52630c5a123f931767a4907c989b00ec2c1920521ed31266248c6107360ec462e4c49988231341d28c4898c331841cc8c7ea40b3d3c1b850eda22a15dc876503d8bca40f2901c40517212d8e5f480d116c540ee2d7903a96b3100c5ac4f6f9ede1842900c7511f7508e60258238a3ff16bc31251fda3c644528fdc2ad03dd47e632385b71ef547de2dc8f7aa3eb013480451f380b60e12862c15502a2133426d80ff218a03f22e6c59d0b9947c623188c0a3df09ac434504982aa055c82446338c6617228f6c63f17e547ae11680be984b14348d94b8d971a08941108c24971b137c26a84cd09b62e341118b9ea3d30c1c8f3c331069d47962a185c8a3c71c643d185c88f3b04340b845ff89f60c8c3ce45f78bee17fc2b645c38386170a8f0c4fd011a021427082eb02d1477e2749140a3bb3d14022919a823b045c08e8026a3b7180c27f8427094e0ddc8dc844f0a561b828ecc50b0d4e05342748742a3af122c24784270969475621384a708a108e61438238a3a70d9c1b583f6a3a319cc33c856ca39f0d2428f811f03014736283850b15d1472e2ae85510d09472627491aea38f180c1ff51c589d246bc7aa8526a387106428491c189d246bc8dfcf550a5146f6055841902ea46ee38584b68def1bdc3ca51b98ba60e1c1eb51b7813e05aa8dac4d709a212228d9c17523631c2c29351af8622024c0af51ad9d1e34241ce8e9e99cf0e5c1d78ce6a35706fc11a51a9838a0af28d3c3290d7946962128495087505de19f81769eaf140c7ab519b8a06466a8d1c071091d08e62ca81b2846b08e41778234a343180c1fb519f837e0af28cec1bf043b0874119519b8652059a070c42f01c146661618354a32f0c743678358a32b419478d82b8a307460c3e65193867e1464363515981c645628c8c2ad00e63dd28c7c317227505de77581769efb029c7be453789e214da8c6c1bf0465462e366835aa31316542c886c09eaf0ca47ab51879dd245928c2c51b0a71460e3b6843aa303072c7f7517f8c0217e42b6517d86661b128b2c51522c91de6187866d0d6511a63bc8468a2f70b441aa5155864e45528bcc4f30a6945de28b833f22c945d60d28288a2e716d42f051718c2e1b1a8b7c255051945b626883fca2d7163c1bf516989ae0ff27a0c30f1e821aca8aac4f522a9459e77486c6a2ab1b2c8aa51658c2a1b1a8b1c31509de17b435a5161834a457c35c8214a2bf0694145515d863244ea8adc427090d4566332828c8b9f173c1fe515780de009a8aac6051ead454e3e787870a4545461428682a29f0c7489d514d867e1b148a5ceeb02e945262de838aa28f17b410c51458c3e1b1a8a1c693163d4506072815c9e833d04138513f8d8e1d9c208513d81f2059a89dc34306b144e627b90b2a26f1a4c3625135899e113a29bc51b094a14da0a1d13102851de63bc87dca26716f41c751318e061bea770c341059a3b82897c4490d050aee0838689057544b60df8230a2571bac207512989ee3d426e2c4f702d132de03a838c996b1bd4388405780ae32dc0318061196932de02b8cdd00be32da02bc05700b2016c6e250f78b0643da86fc0d9008a437a77ec06d1df9449e2d681b8a1a701bc86950618892) (ReplayFast.packedGroup 6 0x458436d86790ce619ec0d2831f253a4a6c1448215014241740ca81f9004a005c8e892590baa3f2485e52e79e3e0d3a898d13102954b7627692dca5cb140c8cd82850d814b8e2e9864ca5c3145489f52df89da0c1c96ec0e702b94b6e032806904614b665769161863e2554169916106a949660f381e50bae02028b0c2d3063e0bb4177916106b54876354831f243a085426682830d81469607391a4835f0c7c0d79258a5af157c2b28624a51b1a24083928ca5ab1b3408252c5a58a1c3a968c61f1ad94afe18a8f0892ab255457682d325a24afc969c2ef25294b46369835aa59f264405e8aeaa5170cfc28c928b23254b366f582991bf14b2e19c9186a5930e6c67d5231867e48c2940c31525014b1e12a82b6a58b1bf40a452bf92aa4afc57652b781224ada35bc7d10d6d4b0e0c0806d1df54afe16992bea583088c71e4fe39fc605f295fc955063e0d5457652bd807a020295dc5b10d3935660868d588227144c19f8fb302264a2a95cc33b2559050e18a81431e114ade3768b94a46307d41188f3f014e184c918920aa56b073411952b3842a0bfc355917ea5631aac2b641cf80d2073a957c03f051d4ab630b922b24633bac8c951578a22455a785c34b1e1506c630081b092ab48c40fa895501463c72942c0a30425496604e82129e27125478944a195fe1284586521189fa484290dc5191f49255612592ad24b2486c596895503ea3c742f6830925094ab691892ab83ea4a52954c32d05920d3a920c0e324814a9e95381289f9f3f3c33752a784ae036414452a586121aca951c6d71bf14a8636d8b84a53f1b6c6fc529d8c0a2ec2949d29316191b2634486130d914a6e0d28216a533181c10b529783560a2294ac31f250d04163018104a52713b40af51458a2a4512948c331243d4a3e90487dea51b41c4945ceeb02e50aee83882bb02e505be386816ea51309145064f7da3263df49055287834a181c10a528589de024435a92839e662e52940cef50e0613bc5ca86b5012217b4878516d898a45b293fc6ad03f20bfa915c519245549f605181628d6317b4358527b89de1ad293cc15504ae3c2a93bc4ef062a49c40ae524f8166493a93ac0f5236d49ce0f3806903dd49c67998f02a3ab0ddc8ea526f9df60214913526d963a1254586526b81de03d401352698cfe0a3a933c2c91591499627c9220a4c70ddc1fd4fe58cca0c847f252619de205d292fc11d030149762f28214a4b70f9c91352598482092c52852578222051a82ec04520b949560488b94a4a70de4847525185ea0b9c17c90baa49f02c4013524d83023c640944abd957a04344c5524b84b2198a37fc6ff0e9d492612b8026a48f0c7c7858f2904b215b2922c47d07ad478627c837723c2113a921c31309de471c79986b4a4831994148523f838202cc11a512d8a020c84896879302ce1e4480180ef004d48f602483e0a1773ca485d82fea4770cc4196898aa473090412289c2a46f011c7fa5233865e48ca91ac07107b948ce1968a26a4630904529522f84b20bfa916c36706d20f5a915c0a902e9487618f921ca45348147d2522783023bec03680b8a44b007409452238ea20682847c3e1211e0f5a910c37707ed07fe04581fea43f02ac28b8174a43b0854139c27305fd486e18f8241049629440d291a6a42f19bc3d98782a42303e40b5510989fa4422907c1f9220148361968f20a4131bbc1a75203864a028c10c51fd8152042c0b751eb864244b28f0c4d707ed471e27791ae8ea71d4c2778f33235d199e3338798a37b0c840b341b1863e06c48d3c1f5042945ce31086230ad91f1635387c4a2e31684904515f82a247828acc509237941b61d0906ca1ff167c87f509d875a4272200c3ad0801400e0069002a2af0cf48b845cd8ae6173226dc58109b50f162c483c48f3b144c3ce514d89fe471a8a0c519229944f61869140a1cb0c7c8af406180c24392817c05d205d094e0c78252a0e314648384fb386723eca5cac3151729440e01d9102a24f018c893477989d61de285cc0392171445e2dc9116a26f019c7f6512d89fa44f285ac04d216940361b4900c8f830f2c3e04b6f868a3e6a3c9c1510f251e460a9879084f316445b740db84f2036a7fcc503234d3c6e03b8f1a809f013c7fc5119a2ee3e8476b510982ce05a40428f70a10f03dc0b55085844a464a838c33f0d89412618a84ef0e063bd40ae91591e0540ee27580e7062a05727e9c1bf1fdd3ece28891369e8f13cc2994c7f8a16149a63acc670ada1aac12c8f0a98cf070c3118f3e96eb141c274852696e72dd45b984e098b3144c08681729893126425b4c458a1a1a9c29487c50f12184c777873d014e05d2620c6cd1ec1306e28e8c178da214e25f9c52717df3e843624bc5868e44b25d8c2f505ca069410a4b9f846608dc0429156972b13bc0af4b9188ba35525c4c50102d12e16307810496fb1a4c57e4b6f808e08440d943ef87d20fbc27041718a2e1f6c0b840db81b644625acc05921092d2e1e98fa286e700ec2c183728ebf019c7c7475b821a04444c646e582aa055c3ad44db84d60682178d02b1f0106ee84381b880ab0a5c0dd400980aa002459f405b97be2fbc1cc8be48013016c5b181531fb62d8c9088bf7169600241ca83f302ae0544052820117220f545c4405b80fa00265b1921100122fdc26a84db1696))) (q (q (ReplayFast.packedGroup 6 0x1fce3f98865111a234443c830d06663cc41629112a74706449d0c607234d4e7e79f825f22e544fe05980b10696054c0fa81a9034e009c12f913ea6e335cc0638cd0918f222c12588c6a3330d2c0a98c0505fd44fe0fa81c3045a15b42fe910084bf1aac12f82fe8fbf219444688d10a2a0ccc36387df0fe53d060d3803d03c93c262b085670c492cb62b4802504c1093e92c914f049e255c18c913b165a1b344d580bd16552cb618c8343165e3df44d5424f849e255a39dc66d09d603a47a0424f92aa453c92c8b2d0632054c1a181f50d520bfc127860f1e4a3c9c8d386650122066454e8319061a3c2439d86ed27393c261868343233209ba596c955153a0c649b8939f01223c9c3038b2d0da64e045648339273e0c3430a80c301ca44fa596c30d1e122cb29cfc30d273b03940ad5371861a0c6438087051dd21ce49cc8607234e066428a937126de2b2412880e504d94dc61a181bf05a23b949b88f3ea737184c36153998da645729b0c2c704d949665988a5326c249649cc922b0e261f748a25399a6c226aa8bdc34122f544fe28a815d02b612ec068913e970b0c9c5c25361a6c2294c1208aec928703a44a15397a6ce3ccc3bc47df862a1f7a865c2cb25ce44f2571ca7715c64da428890caa72b4e5454f5209923e0b2c49b47df8fae1f7c9b49208a72b0b2c5774aeb95d62a6a9b0d361229e0c645c286cd2727294c1218b2aa723069c0508216a6c3255454e936112ad4e3e2a88626a6c32cbc8a793910632294c95c938f061a05345998acb0d4a13bc12880e5058e4d82150c11105414e468a78345063245ea9c7c33d09de45143eb870322793c260728f08a71b0d1418c8358a29f453c506532d858a2a72206c41b0819453e8a7932ca53f0b5494f538b8bbe194a9c4c2cb15d94e1e055879ca617041c344861304752bae1658aeaa29f4c2c8a786cd04922caa9c2c34322f548e632c869ca29f4c2c8a79238a7073d2c0ad5239941a48e4985831d25aa49ca9c0c34105a20d5a939c24924e629429bfc5b30ad94b661a492d8a6fb19648e5869c8e831ce43a0537b847e294a95cd2b9144e0ce452b530ba6162cba9bcc1bf04754c2e9858956843b0d1c0df82d126f21c4c3ee907123261a24309821ca6f30b4419f8519241605cc053810726e74dcc5e2530b941a4c2c8e389ab16624dde3808eef26eb02ac905537385ea3f4a97ed2fd0e094c2e9859330a11b01148465369862a4da29abc25b249d44461159110a6172cbc9858957141a4d5c59891c70e023ba41a2823f14a606fc77286890a2a1b0c309823305ce0d52772c1bf068a3b92985d30b14190a8619c869305423eca9b8c6130d121b0a170c20305c14c2e4aa8a9d26164dbe1638ac8a6af255454e82c305a24c2c5064f6f8b1a3dba985c95706261a940a691c70e022b2498582510e7e080c9ab536d839608c2159c2b304613df60fa8f310fae1c347be414381ca050a9b5c5ed07f54da63818ef51e1209a47815361a27a1c0438287090e7e1ce43e881f126c14d9e18684ed01d605729b2c74b26c70cb41a74f31862a13bc3818ef51e613df619f8f7ca6c309b435a81990bda08529afc5510d013cc65ca8f310d694d760f88218a6b70ce48b25357861e4d5c8e353598e0605729abc0e526ab1c1439c826ca6a700fc00b80fca6a31ce4387534f8b0e1a029a6c34306ad1ade27783150d6e2e529a5d2f50db54d261b68367089d4d1e023804505114d165648b3125f31a4c58e495592aa0b4c97c5343868631029a0c33322c94cfe2f285bb0c494cf67ed807100ca0f6a99dc00b01fd2e6611b8b9904653a0634f8e80a673008400980a4a66f146419f8172a66b0c8c33d84fb0d81482e19f920aa66701ec663495592aa4cc69968a0ca4cf499c576532fa02e3eda996c24515d9486e1a78ef124354be697c932b862e3f52994c1fb0132023a978c0a725e13bce119823503f63bca4d1c1110216268a993c613014e08d2992c4a7084e4c8e1bb8f6aa6431634308531fa51e1b1a98ec195032608ca8a5d193067e14648a5531b8b260ffa98cc0651fb54c5e2c88610a62b070c11a50378d5a40da989c2291fdd4c4621384a709f20ddc227416f8e6605ba2adc55b0c210a76774829d0c26464a14ec6a7066e053c7778ee924160a74053873f03e208da987c11b022a009a986c337243d0a7619c851920e20a740b9530b96620ce4564522f8d5648ba7c6c4f91f194c2600580b8a0bb41747fc51118116444293ac501064249d2983c703235d4c1632c8f390cfd4c0e1f98456a52f10bc27040f5864203d494b53018536051297fc70f25fb1bf40a352fb8a221a4c7d98495084a044423452f992aa294c11f8a0c8577146419f8eef1dd20aea97bc349057148e691c92f714614a4e94989c2a3fb48ac8fe8acaa5eb13fc97a52f7848208fc4f552f58c061b02979c0491fe94bc628f8184a5df1a9c3528b32a5db3c1c78152eb868a3bea974c4f907ed4b6628f811f03094ae619a833d15954a7637687dca52728444b792b9141549ce121823f141549c693891c68d6f1c2435b525986760cf44d75233820e051a8b0c09724e6009a4aaced912a94176142919a92ab41747928954a0bb2554307831f034a469c96c905d059e48cc16189550cf64a6c0488957060e0d3c3a58703252541764aa831f170a) (ReplayFast.packedGroup 6 0x1b02908c3330f8910ae190921081e710ac0794fdd80f6052212cc2591fb94f7e1da8e8ca7bb181499a53dba4d6059a9ecc04906fd4f5e183815e9d0b3a1474b839d1d514f560ca8214a7a70e6c67e4e8587520ed474253d18bda0022486d09b20dd2406486890504822402486c245047e24326a4c209040e35229e7c58906fd4b9619192e4a79b0b4c36b53cb89ce139456f53c98d262b9a9e3c307060a24229e2c49f09322b623b8c7710e9d3d8e1a083431ec54f0e5938493162d4f0619191d10d812fce2858bf2a77f13fc1fb53bd8a020fda930c19124c14eee2f6864c84af0914120882081e7095c07953b9818e032c6624fdd8cea3f729dbc49909462bf205ac00d001602d24a4c4e709d213944a453b59c3637947148d67080237fa9d9c70302bd4e96183830912b949860c981e49d3b3a7475a83a91a0d03166af8df1018a34d2060d261274a34dc0608cc4a74b03140648c9ca4c3359469580cf194d46c628691b102e509ee198926084e709ec139405580be01524b3d3a512cd4ec69d88d37019a33129d8c0d101a632729d7c2f505ce0a4257cc49f09462be29d6c06d00de4b1a9d5c23f145d492619081511e52492417f4de7844a08846f3496792ce08fc4ba53a98aba154433f53a7893e267a9d2c2450482258a9d1c50d06624e86294870b02e94e7e56e849d15ad4e5624f8adca72748140ba538f867630928d9c50d066246ca9c4c499093e2c2a9bdc4a300f610741df44658a0e119293dc49915cd489600a9224935f0ccc19889ae8e830c543818ef5172a49ec0488740a51b19949464abd821a4b124d1c9a315794dbe2ca8680a6bb13f40b4535785a20b4c130535580da0492996c04f036616441fb531f89fa1142985c1311b4d4c260118128a5f3003498452ef801a002c05b52cf803a005c05a52cd8cc2098295cc4fb089d497e28f925ea4fb0c9493e4f7d86320d0c7be508789fa0c9404e9086a4570cf4915494381ca250a812c51f20494ace0738d9ca5633bbc62c424f849e092c595529f860609c2136c0e3033209b2939c303060a2752834c18b20d206da92dc3090d6948e691c865926bd453e38680e324e5197e2de865e849f453c1278aeca27f134492d424f849e0c6c082824f063644ec89f51fd866e0cfc565513fa5de093c89f831b2702255495c8a53153a4a7c4d5814f23fa1c3456482512542181c50652a183e60c2c399529f86b64dec506865303be028c10b52938c0e480a946c0e304e149ce39b8270a4b30b1c1385231801a00740815199a336477408150238652408a8a7c24f229e46649678af0a437029c9855209868e06fc19f85191fa64a3415c5199a33245749c95199849e0c6c89d927325253d0e7a185e5271d453e576913f8636408a7f8c1d104250c060d383009edb184c1ae4f4b864e0bfa2c9c5930d093d06048935c9bd7007c00c80b4994b007400b80b8965b3dac7f8845295d713e427083eb08ad1d062f68216897b0394186814d153609b425e874095c73d2c89e4a9b861a03949aa913c86030284109424f9662453c92c824f060225544d587df153a255454d89ab067e2bb4181834f158f1d24777921e95372bb49968ac8918f0cfc90d47f384ba0ae23efc1bf068e48c2137c25104dd0d760df83471e7d0c061279259229e25541a5835d06020c9c3f9863118ce1f7c36b82c3069607d410f820105aa06fc5e291cf1e7e37ac0598f690a2a184c70c91270e4e1cc4126886586664c7a3efd259229e07d41ae832705ca093c3ef8191034e1b5c4328bc5118d219636b8955016237e493393891fa6219498747dfa4b2453c3f9835d049e255417283270fbe1b5c463d2671bf11f7e0fa834b18ce06fc5e28fd305723cfc0f380b1023e184c322869b0fbe085c2b58ae2911b2a6c44647f3a4b2453c127835d064e1b643f988c71a7e03447134a9b81a2034c65247f38db20d2c0fa89551eda2f143098ac705aa0ce43f948c7a29e0d7492c8879049e0c9c36c82e5069625540588aeb158e231c79f92d71e6e0b547a08a9a918f093c92c914f06ba0b94575895505aa4964116824f229e0d7419386d912aa231a575c0b110f20d2c0df8f3f25ae473c80d82c101424c3a571c1bf1e824c3c7e94a9b9bd637e496682971c8a370c2db811d0d45231e6fc8e3f0c2a2baa43cc34b0ac2159c312931c8fe725546fc8efb24124e54575851f04962b8a1aed2590696054c127914f03ea25541ae8f27042606440d3887918ce181446387f322fe097c9278fac91a34be4564487992aa453c92c824f0db607d41ae8213034e064443c88d1153922366a580cd1a250d7692c834b02a6453c0fa8955111a1aa417f8f29227e18148d381a9034e46645968a9b1eda45cc32e835c9537069c0d4834b02a607d454d51998c0a07d45e2825b249e13fc8e9513fa29e223412792a0911b4964127914f0dae223489f8d730196389a89fc9552746231c3f9834b02a607d49d081a9034e2a6e89f939f249d231e0fa834b18ce06fc5e28f3f0c261f7c54d81a9034e4d5c4634a9b8696319c0a981f5234e4acc12e917e918f0d2c0a9903725620bfa446d14f12aa496412786d7118e22344688a7704962a6a468c24f12aa2342563caaf04962b1a468d36f253d2236050887983ea46641a581f5037e2f1412d8f3f25ae493a1aec35d0d81)) (q (ReplayFast.packedGroup 6 0x6b223bc47707420eb4621447798b60e6c6234435874a2fc21c8c39500823eda1c2c57318f10bf631c8c96844b07845fa41ad83ba074c0f082f305ee3e7431681ad186e30841128bcb070a318c17e82bf0796323415c8a2307210e160d681e11f3a18b40e98c211f72018c89390331fa23eec10f82951846116c23b8c8885fb07840e981dd035a1f541b48f9d0c5a30dc610822517961ab417d84dd05fa134c17984cb03222e841198c890b4e088c0db83850532197c64643859912313c64084cb09b216442ca8c871916113c21a86350c9a2902112c6ad00be43d414b8fbb0b3206d461a8c88835b3e747dc862d03ba074c35682f305ee1f2c3d18757035a0adc3af85a120ea0e1411286ab09a613645df8b83179201942418bd3179a2f0c24380630d463eec2db8bce979b1ab426e82fd09a6132c0c883690b7a197c63785910b2a2f045e68c6b17a1120e5e484d309b21a2414c902d091206dc5e1822321862f3a1c2d0750b420e145df8b8309062f4c14c9033036e2f0c11183cb224a2f3a241c2bf1786018c8938fd11f76087c22d8477179d0e162d086ad044b017c87a901303723eec61c8c3d043e32620d6c1d303ba1f2c3d18757044a16642d081ad190908967ce862d0d5608943af907b052a308c1c285bd09061a8a1c2cfb90c5a3eec83d82950372087c34f86ad08b60e1480f4c2383ba2f6c7ce862d1fae30023afc1d317b106b617b82f303a6077461182b906d2010435686ab099613640c88c6f0ada30542ca81ad185242e45d4875f01b211ec6ee4c2386d21ab426e82fd09a6132c0c885bd057e197c6378c1f0b22165460a8c2318d630a2112c2250726324a80fcc9918d1324e0e98c92844b074c1128c9397ce018c5ec4b8f9862018c609422583a607741128b8f17b12e8617981dd203e0da40f086ad0d560bac26984cb032216e4312856d0b22194c1aa86a18a6a1a825c7cbdb05323002112c2f303a63e7431686ad05f6324c1189089044a41d41119069174108963568b8f044a41a46135089836e2e3c0658c1c9927074c7ce862d192606dc5ec4c9383a61ab410f8c931856088c64a90698b7218ba649c1d317b2074c0ee8f9d0446087c17b82f30572019c3db906906d21ab435581910172489422d83870d2a15b431786570b2a324a834c1d303ba0bdc17982b91569407e1e590f29f3b07840e981dd0f421f2c5fa4f0f8aa21a6a64cc5b70c5d31be35686ab03220d9c2cb856c98d715e421a836e986b087c3174bb38446178c8344a2398420a6417d82f30b7208cc644822314460e1c1e58a251902118409f8bcb0ebe2eca3eac369184230dc35682fb09ba1aac17e84d305e6132c17b81910b2e0f1c32f856d191a0ae42dc8299046632241118a228f971ab435581910f960da43ea85970ada16e4a0f47d586d21ab435581910faa15b42cc85b921823e7462947d58b2216543ea85a1184630a431f901e8fab1f5483e8c908f97507c61a8c8518de087c64c8c6b0f96310c837864318b51f2e3558063224e1cac3b08fd108b61f2ca118f0f2112315aa11c643188d1f2e031857520de43fc3e58631203631ea64ccc31185e15d487f8c32990b167c2d08c1898df020c318862a98d73064a0b8c14986b1ab4355819106ce165c2b685990b6e30d40418643183930d661a8c6b0106190c63d902d18b531ae0418c3b8c8630ca61acc6b00c631bc61a8c3d2042173461d4c6fa0fa32646378c850c863c3a64cd02119323c3ca10c64318f131ae62f907d204231aaa0fcf9d1bae31daa0ec5750ae63152817c5ad205e1d445a75401863a5002a0dc0630375067e104819ea833017411081baa82f15d41cd8ffa82c70c6c0b141bb8b4206ea159c2f50565505607392fd25b9504e30b87c49ecf0c4c2f88f66a8230c64798540f815610649d1540b81ce4afc7aa940aa80f14741a281808347160c0d145458a8a19ba74dce9b1d4e3a2c1d58eac8e5f1cbc1264e9ba80e3a6c1cb8eb8a80f0e041cf940e8f57501c3d54fd18b5a3f42a07ce9507323a9a36fc5a50dbd50361338e92a817124c5ba4f6584aa3d929aec31b26b9132626b84c9089d50262678532a80f1d641ba4bef8a162fbaa02c4f9089d068e0d18374a677005c99d4f4f9e9e0dd292fc34524bd500e08583372361500636786bc9df313c42528ef8a6d702449b55039a57e40e40b953ffa27a40e462c42a184a20a8296ac31d25a944062d9838a8bf717ec88046778c1219dc36051838ef219b48c153fd861a05729fdc7b90d293b961688ee4a00705448015145867a451226dc03709b5477e18691dea22f01d488b42e985f200242f682e904314fe60168dd88e47018c3914c45867e311285fc06d217d2e7e98e8b9ea1a301b48684f6789ce3d9a8cac0752329097e0aa825ea2cf142c8b38526872311ec1c84a2b86660cbc1968a2a99e333c41d68d14a7ef0c4c35953f5803a03fa9f9d29d0a592df65be8ab4a7b316249ec53f1888e4ba29c7c445051902a6054938ea7df0cc462c4ee7a0922e5417a8ee6872301d41c853ed802a002c05253eb8b8215b29f4c50d0e021c0c777878b02ea032c29453e7894627e29dcc4a3160d329e9dc8ca701a635929e9ce8519e24f4c68a4bef97de14a28b3d1670f114f9611f89f29397090412289caa7c72fa40698b3ea7ab06449ea53e18a06) (ReplayFast.packedGroup 6 0x18fc31c8625191d071e5f081c7025a06441c245c7838e2f9a1c2c59717ce0bf635686ab06d24faa0d6c1ad16810a663d386670be50a0e2dd86ad080a18bc1168b3c838f06b40e38b408393111c9c741c7838e04b40ea8bf4838f04b435686ab07520a0c1b385971f92507c14c812d050631bc0e481c703861ab4355859706ce3f241d4859f0f423ee48f9845b05fa0d5e2018bfa85fb04ec09a80c7178e489409480b901b22dfa14cc12d05061ab4355859706ce3f240e88c39080630ca141c3a90b3e04b40e88283185e0e4461d906e85070ea4141802f2136505a141c28318aa050409d813518962eb45e084491f090a0e5f0828307524482141c3a90b3e3172112c6ab044904b65ec81ad025a2d02112c5bd08f21a6a096c225053204b431687a105fa0ea414182991ff6020c2b9942085fb04b431687a1053216841128283070a31bc1ab85710ae6324406682fc86af0d5c1dd85c686af316c2dc835718ed0e161128283025a18b43d087250eae0a64a0e838507760ed462343858b42172c890942286af18e42e4412d80b20a64096839507760ea483a8fbb18ee316c8928b9a825b089435586a9070a0a6409683570ebe016414c812d019a1e847dd907516b2087c6298b9316da02143d79013178201b43da90d518851ed635690688f5f314c3568c9918ad1d7e14c812d06ae0e4689187a286af507488f42838d561aa41c2412d80b23eec09680d318ed04b614c8c6f044a1aac35485b7019a0e4409683570b9a0a0c3af827926de2dea3afc6ab0d524dbc64842838506324417ec3f316f504b614c85a100b241ec83a8c6f0b6e0bf45ac821f0722404c14a87a11f723f4422d875f025a034c5cd475f81a62f1a096c1ad09a60bcc0968489a4de4ec21c8c0d318f50bf663785b905f90e16141936e86af18fc8b84299844a077c5fa4225844a06b40f64225870a0e4417582f305ee08942ea85b10bae16bc15c829909120d5c55a82c915ad197e77f8ad685330bdc17982b90322162c31982990f5e31b214cc3a3091231f2112c1910b1618cc1c28391044a06b435686ab18de15b414c82fc82ef14640bb42fd81a6316a14cc299073a0bf432f82f705e60ae43af87b5091230b232fc2fb05e630ac45385df25ae08cc64a822310ae185442642fd85320e74355869b0d3a116c23e829505fa050460f42fda0d63f4214cc6ab182a16b414c8c570d361a7422d847d052a0bf4819902923e50a6614c8c14870b0e141c88225035a06445aa858b0cbe31bc3ea465f968a0bec17982f70b6216bc15c8b5d0466197c5ad47d58c662d345a286ad0d5615b43ea8b5d10920bf443bc47d0d3521262d680630d561a6c85b869c8fab2d1414cc2f305ee1a2414c82b910fd18ce35686ab06d24dfa1c8c391185e31bc1c28c370baa122461f4391835a07b40d68b47072230c41ce8c1305f60bcc0c8858b0c6617542eb85af046630e411187cb947a185451c463398261ab417d86ab05e615b43e582331872088c31947cba5ae1ed62ef88a68c67215c42486150bbe23621c8c6ad0d5606441b48385186e162c9bf4385835a17140f6429b8ae218ca112c2f705e60adc0d682fb09a613640f68225070a17542d785b30466123c14d8c3d18562f4c64a829709050a6e17982f7056e0e4414d87af85f60bcc1198c190cbe31a214dc2fb05e608cc3d78bbd184e0a6c2318a29158a185c55f47af85321ebc2418bce8f5f0a642318ac087230bec179823305ee0adc6098bbf186230e414f84630f950e160c882f705e60adc0d681ed0b16089435686ab18de15b40f6836905ee0bcc15b8391070a1ebc3da8b5d18da0e7462b47b590fe0a6414f8bbe8f5f2d1460c839d18290e461b482f705e60adc1ca85df072212246168c9b0ebf0a6443f448985d60bcc354843586aa1b521c8cc13177e30c43d78c3c870b134c26c8369091e0bdc17982b710ee227c4568693187a30ac14b8bd285fb0bf45a98c5f073a312a17ec2fd16920e9c62142fd87320ecc5a642258d564aea0d6c1d303ba06b41ca8225072210d489982fd05ee0bcc15b84d309b2121c34f42fd872a0afc2448c6f221a111c17e8c310faa2f0a17ec2bf0912111c81083a1070a16dc17b82f3056e1a7c77c8c850d521d7c31687a10b9218c436982fc8ebf1ed43af8bbd02622ea23dacc1318722e3c7dd475f80c61eb47dd8bce89130bdc17982b709120e6c5e08c15185e0a5c60a82fb0d560bcc79782330906314a244cc8505ee0bcc15b8c3118322f0c621904d0aea18b43d084890b911ca6224867e89131aac31c8f2f18d110d61c88225035a0e540ee81d3091210d423b84d309b2123c02082eb05ee165c88690210866111c14681b324fa1ca461e8bd302622eda394c2eb05ee0a3417982b70e52304c5df8c3117560a7c2318a6701ca24b2394cc850e522ef460c8ba918520a6c231826914cd1ca614c872917a22e8c5e1857304d2195c3da90328e53413439487850ebe118c3eac131175d1d7e14c86a902622b0c53386950cd22ed221ac4d309b2123c17b82f3056e10d462f8c3118322f0c636829708c22b02244c391035a0e5426984d90ebe122485047cb844628923afc391044a06b40ee81d317d62f6c6008bbb17b20eb4321859d209a2f8431690210f4242645fe46a388f632da32fc2990907088c51443918722)))) (q (q (q (ReplayFast.packedGroup 6 0x191c74a8ea71d7e317c2cf857521b2376486b802f1a26074c3178e5f043e506a5e7d2d7177e1064309836b06ce200c28587fd09d21f1429482d70f161c0c0af815d01220fe427c8bce91bf180c9df47f58fea1adc46f4c6f9ff211248cd4c6da3da0022635d3b30f1531a6096821498bf0da41b38e951d4e0e6c75f48ef8622082c0af480391de1adc4014c5d825a0bec175821498af382c70d845f1b71314e27e9348976b4fbc77891e697532ea41b483671bfa2ed47054c4f860e50525c7c36906ce2e3c8d6839b075233ba5c7c36906ce3a0c5c78e9e98970dac1b386452779310e1648db4987f4b740739130987b1afc1a74c3b893e14947aa92dc987313e422b4a9b84a22a6a61bc499118130d61948104977f13fc5df4bcb86d60d9c3038bca985b18148d34c2b86ce0db498f4c23865205aa60fc2cd219d0a3618b828c982b0d9c1b6867b09f6115a609cdef197e0ea46fa4bfd873a33225fcc6db049d2f961b3836d09f611425efc6a902a2140c78a4bb1976243925edcf1f02b90a3612a82cd05192f4e18492a897a33d5425b4bcf8d6e039c45c4bcd8eae440a5e5c50101460ffa5e4c50b22f92f0e7d08522977f0dac1b391a08c4b189429d86cb1137016c472482d89ea1aa41b5836d1785207e0558d6c8c4b207c5ae836906ce2ef430788d90c4a0f64124882c8c4b15942af881f0c4a2ef41b384f506d60fe401080130c1e02945df81db03c623641b686a902a2138428d85690d3614ec3678b5d06d2106c44d8bc91d463adc762902d1cb52f2673a889b8c2a226a2c8c59111c9207e46c805b11de13cc7ef80bd103d2efe9168bbe9787054c5e1489b8496226a5e3c89f1b75121e28d8486977f2d744534baf868a446a5d6c6310bc12e861a18fbe96bb2d745df839f175a2ebc5d04bbf86ce2eb41b48dfa833f15f40cf4ba186d20d9c5d08e87076e3a0a5d0c3a5073e3a3a5aec36906ce2f1c5e48ba11d363a345df864908062d725e4cbc7072e386a5e1c51d09c12e865e18ba11c512f0e5e3836717852f1e1b48e0c97870e6c6ff4bbf977e3a341cd8eb4977f0e841cb8e9696bb3adc1cb8e9896a7420421c48ad9d0a0e9c1de83b31d0d22861cc83a519e5068e01d81a2901b0d9c1b692b88fd30ec467f45c79bfe38341ce8cc68b231adc3fe453186963bea02dc4f30d6e1abc29885c7177e016c2ab8025002615a42c88b4109560bdc175812d0cfe1b543fe816702060b4c14545918b8e16442b2855f1fbe189440685650abe18941b48e13080e1fa46b1480d880a100c3f48d6c8b2315942af836916fe386c70585350c4a146c7108b531c4a11742c847e98036008405b405b80b615942af87e9114213dc4568b5d101a18945e0c6151c412d7645688a10aca157c1b486250c2a384a406c05b115a22841b5836d101a2d742704bbf977e389a406c51d10192efe1b48e190aca157c3128bb7880638fa2e3c6b70b8e13dc3fe45c7976e0da470c85c70d6e14c42af802500360dac2b4836d09c2146c28e869b024a39148f88dc2901b22b440684050806452a5dbc05b114e1adc29885c716820da41b383d70c962edc3fe4bbd89e6474a5dbc36b06ce4ef25d1c4f31fbd171e02d836906ce04b45f08c0517ce2f5c5f58357007619243238bf50b8e2fe25aec5650abe189430a8bfa8a6305443fe405b86d20d9c5ae8ba30a62016c5f2839716fd2e8e1b48be707360e5c5d78bf48a632e8c5ae836b06da2eb4297853109c12eb61b48bad175e215a5d1cb5d06d238645d1839916fe38ca5aecb5d06d20d9c5f08e091bf62f7c1cf8b411bfd2ed61cd8e1c975f0da47058e2716ba0e741ca855f0aae1784853864b1c42331470f81e103b615ec6ec8de30076018c900819e975b0eac1cb8e0c97530da41b38ba91bf60e847004ba9872e0eb47074ba386d20d9c70483971c312e861ca8b938abe155c2f04b8f876a4b22561cac3257d2e0e12a831f22e92e060c6818f0e652dfe5f48beb1682389a5b6c34b03012d761b38dfc96a7157c2b4869a968314c42978f14947b1c143b684388d6f2d043c58a3d0d6e124427788cd1693142429346b7947a1ada5a3c333069d1ade35b88cc947b13cc51e4b4186ce2d0235bc3670a121adc3c58b418e063bd45ca936b240d1ade27785270d6e2cf624f88b495873ccc9034a418cca038c93b4a3d86d60d9c8e983f90bda28e604887b1a506481a35bc36b06ce0db427c844f25d20fe433285ed01221ada21bcb8101710dd621b8374854f00f491e42a3854e0a8a2f3c5e50bce08da2a4c5730c7e082c2e487a30f4e1ec42fa85490cdd28962bb85ca94470c6c89d48c5862617c427386b491770c6c88440358af600d242bc8571c52386c1d08e0c913f227c6db84611c2d227e22f845d1b81215e42b8e1d074a382a42bc3b7073e383a426c4f10a6921261ad8355063a1b4a3eac57721fd1ed627a94008f5f0c5479092068ebf0f1c850469d8d5a47fa333c6ad05f60bcc312862b0b7608c231ec5bb0c5d171e7d88f490b3e18f48374035806a0dc22dfc6ab0b7e0abc34e45919176185446243918c32187c581438587462faa17ecfc116a20ea462d41c788ee313c1cb8c70835b137426583f8825b04b40d683951ef2171a0d6c5c7038e06b409681d50322170417e859117ea0e4431886ad07090e461c88082870b) (ReplayFast.packedGroup 6 0xfcc63441ad844a2fd42418c05025a0db46ec8c47035a31dc2cd863921b204b46ec81ad18ee18e42cd8c4708ee0ed45a8806b070a445495e8b70870b04b46ec858323c506b6623812d1bb21ab43548647035a2d441da83d504023d0c990821f18f2440c3aa87570c5a1e8c5ac838487ab0ed409683d51bb10e162e68384835b199c0d6436d8906301426e84cb17c20db4372864707f2199e95e80650ccd1b965fd869d0b360eb435fc64321b10db6602822509062f841d686430d5a16fc069836d0e8e2d6a1b6c12d06da2d0a34ec12d17ad16fe09681e88907132c26e83f6870b31ec2df8c1c844b076460286ad05f60bcc1c282250b6644943248fb4844b089409682fb05d6134c17984cb0d52078c35f8233042a120c5ad8c8318ee323c37283b90c8220a434e89f489071f2c0968dd9183a31cc10482230c6a120a3e5c12d0c76034c5a28b4316ae088c1048483938a208434e422585f60bcc112823305ee0bcc1e482c117b21f2c2418c008f970f245dd448397f60a7c241469d8bb618ca1c2cc0500262f9c09686ad05f61aac17582f303c61a74324864b0baa176c11982150ada1fcc1c288ab1052211c30f86e48d3b078c5f3869d0f960e143f9cb5108062d6a3e5c2fb05e608cc1c88bfa8e531ca45248615149d1ca630f861916450e461c887ca8dcb04b46078209191d1afe32592128d6f1aac17982f705720adc2d888768c4b04b435582eb0d520bdc2c38729269d169601f8fb68b23106476a456986620c1c27493e902bd15961658bb48aaf004c10c8215010a3dca174c013068e07d412a875d24f2055c1749347004e4eb49b644e385ea0b9c14444138d521b521b5cdb5197e04bc6c6436787e6164c360435780261b945b1405b801e4052012c6590fe500868a28eeb2125006e2318e0c80270094466801302a218941ab8b410ac9004e01288cd0c4a2dfc01288cd00360084009882d016e1692009c01306d60d9c010841b1eb62ef405286070fe9009601287fd00b612442098c531679104e02d849108262cf407c8c2a8827226c02d85570ad230dc3408bcb17be147c5ae886d10363bbc181874923cd071e71084131c15016e0e3889511d600943fe805b11ca0ca42718303060a21b441e824b0482236442981a51859138e02d88e509c622d42728c7f0f2a1bbc35480250ffa0544199834f048209145e582c910a620f43ae887e80b7016c2738c7f0f2a090412286ef10a620f45e9835d10fd138e01287fd066631645e5886d06060d3c3a78787096e10845df88d8804b071c0ac84e3004a31f43c586b70e0622542c886bf0a5a2f2c0718c14804b12442c8802500262f94406867b01f91ade27181c70d6e13a43c58703235e200c413889723be216c421c60f2669200e274878b0e0646bc0ac8521060e057c64281c71006210c64bc6db17093216048815906d60d9c8a6880298fb13a45a446bf89d231fc35f836889c7138c07388b489c7226c59e84e909c614b262cc0f918292f3e18182cb069d0da61838b4686af189402d836916fe0d5c5f345658c4a15945bf4bcb838e2254165886c976f148436d489b838e2252400c33f18b212648dd41c7838e226c20c88cc838f23ac0e38ed91002226c466850b06d60d9c2c887fd09fe183c27483ff0a5202443c586150e061f1416b815e9003200446c4ba9867a504a5c9c3431e7d20060e38bcb10012e3e16b916496bb23ac9ba881a91730cfc62c48a7a60e1e2a41fd1531189200696a8590838f20f41b58367038e0fe428084ff0b21071e0e3824911b2200424892d506d60d9c0098021014a4ef42f6889b119a239420c84e70626485425b480186d20d9c2ef83d68b4b016c5e78c848acb016c1b48bb71c31138e381878b1691104e2058d64838f229c0e38b931751071e4538b5d11360dac1b381c725d212d20e3c8a71136233420985ed001215944538b5d0922226c46692d5038e138c04883f51e2a141440084e722a61692400c491107e2004274831118d6148a271c565114e2d74248889b119a4b541b5836707f2138c27c85090a461e2c3818ef50b4a20fc40088b90fc70c4496e45a58d6a481c18987e28acb229c1b58367277a0c6c280889b119a006c0b3905708260da41b38b8f0c9631f22afc6d306b110de19e861f015a4b821b6c59b21b1071e02d836906da31dc62d81c708162e6a0e3c36d06d2316c02d8c770b4a0d9c623812d1bb21aa42b2855709960dac1fb86110c620bac2af8569004210dc89d864b18e2071c86c436d8d5215942ab84cb06ce0dac1fb861111362334209836d06ce0dac26583f70c620bac17983590c960da41b38bf517c22f9c2cf90d898131b9c35a436d825a134c265805b06d20dac1b68c0f08063022460c12d0412376244dc8c10d9e226a634c2fb18d1230627985390a36226c4608341232d23062af85690d3623047224c8580b60da47058d63080e384a5e7c405080635b2460c87f11d61a4c460405b979e233402d8c84992b13ac21280e92305321664288e499270d240c04c85979e233464292d7191b0ca4082c6cb020932165e788cd25ae2ef4303836706d613cc99c83f8990308ac13a47298e520a2263ece951d4e0e746894c5f9ce2399c1cd8e6a983f0c5c60f4c4b86721f125e8cbd123bd2f3e20c92d70c6215942af836906d60d9c5e78c4b277a)) (q (ReplayFast.packedGroup 6 0x8c07e4bab90722eec1aa47ff832221bc5d587fe97772e9c18b831b0ff221a4008802301fa06445d54b69974e2da45dd4bab81ca2eaa5ddc191107208246f04bab8412362a5b4cba7032a065c5d582ff03222da45ea4bb591c222c6458886897570d4c93048b18cda22c25d3c0091e520c6c008801f014a0c5c2ac80230ad606447ec868116ba34bc69d91ef1a652e7e05b8fac973b06540cb831927aa4f4417f4b9b8c1e0c9c9ea4b97868a0c747944b8b8632181c9ea47eb81ca1faa2e3c1930032008c0cb812525ee04a20e1c1c30b8d2e1e28e8019003e00c40c0834b0171173e27985ce96ff09141258834909720d411f884a96f31d049b24b7786662dce3bc8f07179d1f9607380e90fc920f6289810d10792dc671884631b752dae18690ca96d3082441c4b6782a21aa41948f2896cb100c6b14b63868244725b0c61511a92d763fc809310712d6e2d9907296b306fc7ca4b5585ae31aa5a8d4110f152d3630786d2968b22846764b43846e4c743504625825a0bec63482130c8e18925a0d2fd257d2cf61a29196967748140b94a4984aa46024e4c4f106ee3d6c25584d708a126f6307920292c71a94275874291d714743fa48e586963e6a2fdc3070fae1f74381871302be030c90541fd83fa17ea46cc41d096d233608684992361231e1a588469183020465f48bba6ea1c2c2c848b58932149a455c31b09ee371443b816691373bec961863c912f141c40148958122035243fc49916e921dea03882716dd21b6194850301ee46da373c50b09ca1b9c3bc4525892610942928861a10210ea42dc30717b60da2229c45323ea113a37fc14b0dfe0d3a3c8c51d0f2121661998853860613bc86548478a3a3e6c0098180907b0cc4416d2ff02e520a63818ef5257e3c4435947bb86662fca2c7c58f0f760fba413c085008a004a40dcefb05c605a2406c4f50a3a0ca40b38dc523ba3e6c0c0808500252016038838c9007139429347fd86f6027c1fc47f589e614e2009c0131df91fce00988ba8f97004c92f479f80264f6a3a3c01327811bc600992488dcb004c93546e180264c3a36fc01322c11ade009912c8d43004c927469d8026491a333c0132175197e00992508c7b004c884462580262e7a2fbc01318e916fe009917e8adb004c8b9411d802604722a2c01323b5120e00985f688ff004c8e8447780263dc221ac01321a107de00981f68827004c3704385802615b2013c013004d0db61b086de85fb0e34240847f07dd0bde369824e852301ac84841ef8ae6151483e41c38386330c1cc8cc083870ecc1d38dfa835b139c2858c08800b070c7bc800517ce2fec2018bea800b0014356863c800b0a440d685c5000a04b40f74291800a06b47bc812d05d60bcc17b806905220d5482b828900d202040df8043007a197c6178c31186641b45b542919ef22f9c1d08bea84cb1094112c4eb2305070e002812d035a17140f341b7858a4d8a0d6cbf5035a1aa4602800505d60bcc0db85db086906de009812d0d5a1aac930856d0b6a07920d6cbf5000a301409682eb05e60bdc1aa81ad051618940db41ad980a00145fa82f305d60d5426e84cb0d5206b40e184130dae192c1fb801300ce1ab4355858900860dfc0ed85d5094a1adc984856c835b301400282f305d60d540db801309a60bcc0c086a90d5630149a78005035a0bac1aa86ad08261b5c13282250b12010c1bf81db1df21adc2ea856d10b22184438811310090896602800505e60bac1aa822508250a0e16488c684cb0bcc1758355082640c4112c64b090506b617982eb06aa137435584cb0d52098c9a781ad038640c4209864b07ed070e17982eb06aa06de26984cb0d4106b609681ad180e30441348ba6835b0994133826b175502562c2864b0c2100161128c050d5a1aa40d6836d0386010c14185ed0b1e0fcc8b586110c62191c17e81d7025a0bec26e82eb09a60bcc26582f709b208cc0028b7716ce2da45b88b7904460edc5b99021088e0a445bd8b6104d6287a002c2fb05e608cc096838517ae00140688c70800b0b0c3548bd9222a1c6c39886f10e2e18b42cd82070066088c7dd89c9036e0934002832d0f5e02521c2c12d1912303c613857718c10bf611281ad05060fcc60286ad06da1aa42c786110c8e1a745fd8bf5221e2d92141c1ad03860a0c17e822503861a740348065170e032c6388c73183a15dc31f941885fb08940d681c30d3a0db417d84d305e611dc034806b00ce019417e818504620e14110859907aa08242028c648b3302ac4b14385870a2e7223bc1ad0506070a1c2cb9b07422e5a17ecc2118320e8460e4283808602020e1c1ad06da0894602812d070a11dc0e182831bb240746068b4318160eec4fa85bf0c990a0e096859905fa07a433387a30e321e7c0168b51169a100c1418b5a8ccf375c6398c5b0c7e17362cf8a248b3331c40698b54838711dc1b686ad0d52163c1f986110c8e070c6388c63080632220e1c0130b9a18c409686ab05fa20a44fc85f703d216640e18a25137a1e8c30f8719222a2de22e6c12d0ccd11de1b6812d0d5a1aa423b858f07e6184432385cd0ccf37646058403181d17361038b7101a62cea23bc3d501a611da2dfc405171607a435685bb045a18ba23bc12d168608245ab4385844a0e121eac8c118e50e167bc85be86db04b417d82eb0426) (ReplayFast.packedGroup 6 0x35c43228d3d21f61c5c3aa91031c0e0f4c1f98e3b03c615f40cf82091bee00dc0ce8d9b04ce3bb47204645880638f42d680630332024462682071c0e0f4c41086450e2e18b40dc821f207a085c4fa86491c89191601985af033e441c71d8e410c8a3c02410c5ad102e38dc2d78c4d1c0e16245d648178c8643b23d6cfa31f6e385c0f18dc11bee1eb45e68724901b01ac1e380808ffb04f409b8d9b104e37023cfc32927c1003e007800b02511bb68ef8f5510fd099607582648dbf14043fe45658606159233bc1531e150dd601c837485db0e9c45042b385da0aca150c2c705410a6e2cd829a8cc701647dd465f96ce2032313c319269917de27f867685f70bbc17d45c78bfa483a2b5c09d0dbd159e961924c8ac306c42fb44dd86421e7a139c12d04e50bee17d865e84fb0d04620425784ba198a0cac1f52525048e61e8526802320e40088019063206540c88213014623840ca81910632084c04893d50bda1ec43fc401180222244120884e80471aa47a540118022224441c819317262e2c784401190720d340c88011064e30b4091401184ae06540c884dd04fa13bc00885ed240e1f3c3768b950122084c18f913d10d100460ca8159069a03fc00880230322085c76e809101fa21a45ca87090fa23c0c33286dd201513760ac80ff060e06540c88607042e3b7404884dd09d2057c381878b0b21095e0ca819104ae1fe21eac741222509f612588da84af0c94942422790aa479a111d0852415086e6f3822282f3146c3fa401984fa0064448401f858a094494f40198032007c76c8b7e803f091400c8329107218149ea401984fa048c0bc827d00320644106821b0022007c0528b5d083234da10dc88b048a20ca106c32718590066008801f044e09f410d8019015a095c42240198436159c2b080190322007c30180b91ad6356c695820d0c5e21049688820843706540c883270c0a086a13ec27d1716002213ec27d0d5200241a18b9c84fb0f542b5827c844735741118d6c84fb0f546f5831d0d52159c2b081931e52189c5c6884e82f305e4194810511aa092c13e456b8656235440b88e7255a213a2acc28505a909f60bc8b6706520414448834311aa090c42741239736048a0cbc347058105e60bc827d0d9613d400c801f0a7214745cf417982f23c244738019003e02dc40b8b61103d05e613e86a9032a065c0a98b870ab20bfc0bc8fac8ab3147400f82e310f2489a1eac1530d522e5a13ec011003e089e5cd80a4830f35946f182271c4103fe0c3827d07aa40442ac8011004615ac0c880ff24d10f5647081870ff2156400880230ad61a0407e8ef9176a217a13ec2c3030e1fe42ac8011004615ac1ea87f9030e239c161833306d21f943a5870311c20b0c2e391c7063e09f413f8ef9105d1846332861087ab1a0407e8ef910c60f5445b88ed09da216a437c51b22f10f0603d83c090c722c442fc3d524ed1f861678b5885170a2c52082888b8f0ccc1838197032213bc3f5924110b5061e3fc83070ac2061c2b5869b10be239c19987e111c222f428885c70fca21641b487af0fd61d242bc8ee90d8e45f42f1868f0d16485a2e3c1930586171c15e485f8ff2239c43183690e923ba442f4863859221ea42fc8bd1f6621ea42ac7491dde3ba4343484b909a13c489a48358e06477a39dcb7305b61cea411c2510e751ffe2868fa48fe3139c95247eba5da0d3a3f2c30725ce4b7a343d20b264e464a308c0e31df1137e28586c689bb218c3f888cf10b2234a26cc09302b5134e24f8802899b0f640f183d685c31bb417043d58fca1fac42f41f38a06308a091cb7f111e0924411400982460b4c0c8800905c6048c0cb828901c60a2c33285590ad607cc33f80f911c249dc3fc41f380120d0c8c5884b04860924410416f89ce4fda091c00902460d1440b412387aa00241a18855108207cc438830b0682220c128814f068a0cac00c80230246042c26680a7177205ba266c34310aa0d04441810b004600641a28123032636cc1108d5087ab00241ea8343109d0f562668009068221ec004832b10d2053c1ea44cd80120cac28c870d02ea0d0c2b38561032618bc6f343d58d4e0944950883885d71434371409588820fc2004c5590ad6002435484cb05d61374771868110720f541ac86d3000a18c404a8bb524423b8c00486a9099a21bc47685590ad61a0441c82eb06b20f543698631012a2ed400283550586137426584d91f4e0fcc22784a705a2230c1508880899b00243548ee30ab215ac340883905d60d641ea86d30c6202545da88c9000a137426584d90626239c26685ed1f4e0fcc22784910359133600486a91dc615642b5868110720bac1ac83d50da618c404a8bb5000a13742659220812b00141ca86a90ace064c0c88c111852081c1048b7b192202541f98c8b18aa168486c43d580120bac1ac88391dc6156400486a90ace1b44002861109a6133446d864107a9134e2ac856b0d521a0426984cb19221a1c5da44cd8be22352004c7ff063a0024169835480131ffc0ca8197063a0bfc96a84cd001217b436084df0ac215642b58685106a3c041bb93be906b1ffc0ca8197063a0bfc96a8b6918da20d25b4cbbd00111ffe5d38b69175620e45df831706360d4c5dd85ed0ffe17c446a81e30ca52efe41c8ba7032a065c17f8bbd832208245ea4bbb8022))) (q (q (ReplayFast.packedGroup 6 0x8e6122801083df142c0dc41bb89ce16420dcc4211ecd06a627391530ef1020e128873280b30d2c01140558352469a01ac4a9201d00b60f6804103cd000602a8e37005a381c00083ad1c49000641c8e25000238ec0418de9079a377c020819100aa38dc2d0802d1c0e190c84e8059080234f470b8d71010a09e4108806b1fea0fd426e400180aa38dc0418de90b4200b470385750c7e172ca0c87a31ae21d5c03280351a7a02147128fb1000241140dd408380aa38dc7128643005a381c04187a30eae074c8818dde8327096c070405980aa38dc2d0802d1c0e15d487f86430f4242744108d3c80ab015442a8cce80ab01546f4844b00b2077c6fb4059805a381c01781931bbe06e402c87250eae0504718813b026a366c6e080d920c239042bf8370837300b44178e0680b301546f480590eaa3ee40a08e31026a21146e083c91c2e3f4422d90be80b301546f48059005a381c01782390a7e15ec0dc81ef1c7508e601683711c0d07be10f80551bd240f496041938a9201560168e0703b6333c41780551b3600b470381db199e07646fb81d51bbe064c06381351ae237044138c4d1a7901560ed8ccf03b2166a016c833199e00b471b805503b637a202ac02d1c6e20cc4068cce805b07bc6ef8833199e00b471283d11c620e5402a8e170b3e0a4411c87a11f7241e42028dc11ae20f346f48193104e205c69e423983de377c2bb802d072a01547fd8e1683df0a440f78e41089a08e41438ed9020107be016839500aa385c2cf8833199e0f4471881ef1b8241e43b087a51c4a190c86341ef9066333c0f781d31bd107be4198ccf005a0a4406c81ef1c8215cc033839500aa1c8c70b41ef889a1c8202ac833199e2d2c1e38e37005b0a440268eed1c8215cc22180550a86333c2c78ddf005a441438c87a303de45ac71d829b1c7a17347fd8e1700ee3c320f7c58f1bbe110c1488eed1c82150c667802d220a1c643d1871d0f66099c219844703de0ef4718458f8a86333c1488443221a111c0a08e308a8701542a181d31bbd150e2a18e3100aa110c1488eed1c8215cc2c782911dda39041339105033a00cc69e83f30d7d163e38c87a30f92218a2a1c2911dda39042218573009a111c886916b1bbe38ec31f820904ce067438d87190f521e8c8f285f480ab37a41488055088e4434225c3cd1bbd01567188055076e389202ac4430b8a0a447768de90b4239042b9804d17fe300483e805511461e846e0862d01b2150c6678067004e1c8c2cb8e1720ea35c41f388050902112a2a1c2c300f207b2221c2911dda39042b98df70886377c0c8910d088e07740e88e31199e37a41de911f0f4218b483a80cd1ae21ff469e44439bee0a447768e410ae601342c783cd1bd2075c667802d0886111c8b58e3b033e18fc104871b0e321ea43d185f50a86172a221c1d7199e0a447188443026e3702221c193009a03648c88073055a04a4013851f0b2e110c7bc84848b2f01348018fa88b1f15240eb8ccf0752218a2a4c3cd1bd10bf63d1829a8523191471b82911bbe20e42f28e1705fa116c2a48e311c4a190c1d281d31bd242bc7e8454985fa116c2f28e1710720a446ef86451c6e4084720857303a638946f483a121fe409c7e842fd8bca385c3228e371c4a190c1d086451c6e20e43ea90211c8215cc2f28e170b3e172c3d0862d0c8a38dc41c87d5204239042b982911bbe165c7de84330bca385c2cf82fd1ae2366c5ff8c0103ba074c6fb8de904d2015441090331b8234f414a8549024e38ec0bd858e8fab0a446ef88390faa366a2f2c8390522377c17e8d711b3617943eace3103ba04fc6fb45e5878e201423d81dd1b8204c46fb45cd877638922cdc13b1bed0a4617e8d710c8a38dc6cd80370522166c71d85cd0f461c6488a83f31a79173671b85cd1c2e1f5471245cd879a37a471b85c1109e21042e0822d0bca18ba2cdcccf079a37a471b8037033218fc0cf87190f46173470b85c1109e2894097859b1b8238f48fd90d2909f0e5414945cd87521732148ce37109e1c643d183cd1bd215dc71290ff1c2e170414842fd85fa031c66783c710bd210671e859b0c72289217ec2fd1bbe191471b8d9b006e0f346f480c31a7a2104431cf791c2d21062cf857707e638ec31f91e3033d0bf64318ccf03a6218c66786451c6e37a483a862d0f42217c3228e3717fe3004148806b078e16e471e81dd10820a6c17e8e3a90c70324712485f9c2e1014712485583b637a4406c3cd03c2377a322c80d1bbe07840ef8645199d20361e68de903b6333c0ec86459bee050409d8e312062366a1e6c3cd1c0e20cc66786451c2e1eb6021880c8d7f082471d43cd9c4a21546b88833199e191470b87ad1c7a44941ca83cd1c6e168435f47ad9066333c3228e170b4e18ec42f8c4d1a7a00f486c8e37079a1eb242fc6451c2e20cc667806b072a0eb47c48e3690ab20cc66786451c2e01ac712840120aa38da427d115033e34f41f98e3a908b031c6b8482f875e3892322c645105e333c1d18e24905f19144178e07072e3892417c82f0c8a0e540218e25073e38c47db81e3206221066e08df70262366a322c8330c8a333a417c82f1073333c419c0d31c4920be41786458c8a3892417ce3707423892410c62d21f641d46b846458b5a10146b886451c6e15dc87f88170f4243ec69e4645880a) (ReplayFast.packedGroup 6 0x8f6276886f092211520bcc7fb09e6103428d8003047a05e429c86cf0da222a420f88dc82f308f420684f32166038c437849106be05e421e86650f6a238a0bcc40d10de1244001876f0ec605e436783bf115108f620684f32166038c76c854510de12441af836509d610e43b7876d0ec61f342f883bf09d6000c405814f047917c6275840d0a36000c29c86d10dca0c4c35a85f111ad1b9641b841f105508f61b2836106c608f4055851705be1c8a32fc407241518461f28190881b103444945d186ca0d842e844c99dea1c0c95f86111e0510363bb851d081a13cc2648fff11c5132626488bf11d21c743fd8ed9048a20ea264c77702da10343b88491094a132445986e5239e1b2c43e88e3065a13ac32f4771800622945d187708eef000c4528771882a1dc440c440d881a235a3b8c33104791da624d88be8ecf16f4149423d815608f21dfc35f06c201ec1df4733852a1cca3a3c69f0001197e1af83651032197c3fd8b7309ee21ac8de91cf01c621f421c877117a5033e07486fe8007000c06788188993197c3fd440d91d20ccc20640cf9746033c24884ab0992197e459835f06ca13b40738a3d25bd132626488e90952000c4718819117e1fec32f834910fa1cce34f86930001132626484ab0e6623a445980cf066612a424886a506be0d941b0836309d622fc3fd851116e613dc43591bd01c610e43b4874517c60f0c5ee47338956124435888b28e431c0c92a440da2ca1d9c20644c980062e8c40c44bf86ee12fc33291e1099217b451c8fa68e3b13bc1998245029a0c24352836506c614443a287010e921f1c95f8b95069e0904359925b012209a442885ed107643c443545d18ba21ddc233470f8cca1ad42f691e08d6313bc1af836501ce28f481d445586be0d940738438819f1ac444988e30e1e115428e871d22f212a447484ef02b2053445f8511019d1c7622a851d200a22ca387c00310321be62a287fa881b14541b083630c2a1032372c51d09ee14e2358c893167a11560018818847b0d841b185170fb605d2001c00311d104e629581908007000c09c86cb02e30cfc1b180ab11ae185420d92e08007000c09cc7210a75033e352836506c61d14380903b0ff5001e05581708007238c28b8003000e1c84368834d0e8e1cca003c7a10ff5000e3d080030ff6053c449800706c60d944b180cf1db2091441840cf82da1c8444980cf06620c2407c823d02722b1c3d2423d86622cec165886a81db22bc07c8866800f0cc4390870d0e9605cc3d28139026a0d7c1b0877c80071e84352814f06ca0d8c0018899067e001c3a1870d26e9001e3f384f70e4213ac443845523aa1f1c958888880071e84001872106be03b427580070fda0ddc6c740ed86621a940a7836506c61d143a187490e1a1e940768172800f13ac4598331000e1c4c90f40ed86be0d8409c81351b46367c1e38cb0800f0c243ee874f17a623a48c988e90c2621f44e480a3044e20ec11e885080071e84390814f0a9a001c00183650a8e0d8c071877f0e3a1e8c386870f1dde1c4c77a89630dd21d243ee845506120cc45e98b3b179e04fc07686e50df21edc34a917d11d111563f388870f620ddc99180a308aa135c412866524ca0c4c358471d81c61e8438e477f8e421dfa3d8c9c9110d1e9618491e68f431a94390814f06ca0d8c27783150e8a1d0c38087490f8e1c3495f92dd227a1acc7d280e30cca1e843d1810d0262479c4438ef911111e8e99b8173066222623d0c0e30efe4cdc439828d11091dfe1af8361026604bc3becdff1c1a0f1c66347479db245e426891eb06ee49947b7884a8e67053c1b283631166224c368851711ae23a44b187d722ed1c8e895877e819f0d7c1b08e0d1bfe0f1c70d8cc7019e032469c90671acd1c862548491117e23a4289c5130e2b1b943be871511711c7689c87fa8dcb0d941b0810d08cd1b8628f915a887f0c5c7e6443d887a12e421f46bf815a02ac4bb46b788020612350c2cf22dd19160fa82e504b608547938047004d089e1a381bf0466089c17a82c32411088e7778ee9044510de2cf84bb086d17461b183650e8512fe27c92771e06038c3e792b70ba1089624f8779044a1f3c25f878709a518f6184920d254918ce16382c914f5179654e8b0d0cda2cba2e6c51d0b97110c0c0405f8076017a2dfc3411fa6467c0df82f50d124e6c11945a18a1614344d0459f867a106430f87c48b37181c7a645978dba389a2c7c421238115d62ba80e501d224fa2bac91b01ce2a020dac22100ba06d2135c26b1f9e06822b6c4c722d1002600488268ad7002446345618012211a2abc00910ed1526004889a8a8b002445542e980120ba22a1c0090aad004e00480128a7f00243f944dd80121f2a241c0090c6511fe00484dc88ef00243a3444b80121b92221c0090dc110d6004856a8827002435b440180121a821fac0090c790f360048560879300242df4385801215b208ec00902390dce004854486e30024241429b801211fa148c00908ed0a1e004843484f300243de42398012104a0c8c0090709009e004802680bf0dcc2c190e88033017c81a4011898a0602004c011001208e444840099db20022008c01104f20022008c7f90032004207fc307069e1d2c381939c80230044448801901fd00460c886d711c23784008820704121ec213cc2010021)) (q (ReplayFast.packedGroup 6 0x1c3c57341af83ea0c941a58153036248bc0d78385046e2d0c05980b1099649e22a3c0a32531132e265847e825349e43ae812886d32c94387829d0a8e1dbc2cf834b0cbe0da40dd878b0e063cc48ef831f15310da62738859083206ec90887890f161e543098ee91e621bbc5e4831f06d22f4c34482c3233a299a1e6c31f079a06942fc91a68cbf0c548e687710376477c32f878a8b3f167c3b9c2411495167e2738ae90b3e28ba3b8c4e70e061c243c587d10a4e12449e284a30ad22b523b7c4e7126a254c1208911083206ec90887950c261bbc5e9835d1259151e3b785470696470c4f48a0910b206ec4e987890f2a3ba43778bc917a61a243f089e08a8f151c27389c10b3e28223b7c935048a241a387c70f16391da63418e2e8ecb02cc1fa470f8e1e2c9414e876508321da23b6cf530f263f8404c844305bd1da618d84e7164e06ec3c58ef51ea6140404c816721de12b454b8ac10ef2312c5858613247e0a423b2c94f0e860c6479887458f1606ea3a1d1c314091c8e5028753163d1c3e3878b248e3b2c7c5d48a4a8e1f2c9c273859f14951be620c8436853b2c7459289a70d620a72372c2c924511ac6273940e853b0a74573465fa50229d22b4c70f0d65157e2b480c301a24e8a2a3c24527550a7658e8547134e0a7432f831b0686157a32fd3990a1a197c3588a0903722c8a358c4e70a1a1ac488c8a028d6306e44a691c124e2490c8e2841d0cca17b4248849f15f64784584465f92a22c842c78a06853b197c0ca829d164d197e32f8b25164e3df44a7465f8cbe14344a78a0524e2490c8e286650bda12449db91e12711197e4a88b29140e4ddc8e445d19e621e2a2a6c2552091151e59389a70a8e269c0108a4c8a97028c7a6454783761e24777922b14950a761a189a7043a281459284e706262b040859403053a4a2c9db87c70c26177c9dd86b48a8313dc6e28167008a144e1a485cd010a3e6a261c3c90c8912b61a082d122390a2e18f81a504aa0a2a226c4af1c6510e62798c1a80e70374039812886cb105c30a921086c71994831436184aa0b3c90442dd89de1c043e388ef240d05e60fa89bc82c31b44511400391d205840bc850b000613a41b2836323b21e2c353814d219a124425182dd114a3b5c46b84bf25aa238a0b0c89302f2142c00184e906ca0d8c8ec86a7029a43340b087090e960c1c199834f027e14b21afc5d90ca50586001817909d205341b283630d4e142c2614011885a492a001c0030022232a07bc3450a3e17445d7400982c203dc044800907ea01c437040ed8a3e04740c240118ff6004407682dc85b3026404f802681f3161c2c2879e81db03b4471801105b2128c452832909220d7c1b0919b01f220641bb8dfb07120fd40558d6085bb127c45940ed91d2004407682d9893222fa0b8c2c50c7903b6008849f11661abc00191eb01da206428f91cf0a2621f436b889305aa0b246fc40ed8a16139c352836506c6053c19f87450e861e243eb870d01da14a207cc51f084e03c407b808922be047401383890dc1022628f842709fa05440bf8efb10360474179808881db197c363401180221fec474817901da22fc273850b0d4e0d941b184ad01f2433427385270f1e1d8c0b886e5103105c6071844d06be0d845ee8bed17c6111c1e1937b113903e644984e706ca142c29387950dde0d8c35390cd05b206b416e8bf322ce15342a38bd30d2a1ee43d386350a82152c12285f481db004445f88e90ff603b447186b110324b540b840ed91c623a40bc87fb0df2224c20c835f06c210e421980f9096e1e243c787951dd21d8c3778715268203b49bd837310b91c561998bce887312dc071878b0ed622cc1af836509ca10e237cd19b0ff511361af836509ca2d4c401442b8892113207cc42709fa19ec99a80f9260610aa372c51f06be0d845d7834502c602140c084dd009237fc23d8dfa8d63147c5d783451e8a466c2e8c009030112b61b28363029e14348664465885e045c07790aa887b11cc23d818085bf0d2c200817c80231fec358810d02f2141c256845b0022224c16f88b31032044408388e310fa119485642df86be0d941b186a509ce0c2486682df087a2f745f68131088e2e92232c32923360fd403886e4881b199479242df86ca0d8c09182dd05be4332008c31b021a041c008816709fa11544074011820e0434206831b01ee01144078169068a0042206c107021a0c6c1a681110a0e1034858880f100e13f47f08f510132009c2328527096e139c2e8881c88cb0d941b087890eea119434482d1235110361b08363014e106420684b68dcb0d7c1b08dfb088e3832226c44d1bfd1ac60bc836106ca141c23386e90f1a17c620c84b68ba3202496a84211025152627385268a270c6c1a28548895b05e447484ad09ca1444353836506c64332256c43308b610f6001835f06c22fb45f1843d17b911561a28011216510f61e184ac881b1d9420741799196000e4748179117e1034289843d08aa000c452849b0e2a2062289c43d0df2103222ac1790a2214643f78545102110f6206814d0d4e05e400188a5117e1da428885131032501c59e810711c613bc2e843bf8d9e2e120bcc86f094a05e4459423d8a36305a0bcc86f092205e43588179081a21bc2488003047a1dbc3b987630e12238c45286cf25aa0efc5c287e30dc9) (ReplayFast.packedGroup 6 0x29ec412d36715b91f3e4c7897d26ce23ca24ec49d09d213941258944893b503c24e84b70f161c0c47e93d70122183c3e7449d893a183c76a878b0e064f5c04887cf904a0fea24ec8f7093a23d20d4c5210d06209c76c88311292503c4a481a9136a1f2478187cf0f0e3b520d4c8f711ea23fc478849d03511f263e489b4906f139c274893a906713a4272893290631064401482f95c229fc9b3893c905710dc51a48278ff61b5c72148219552208458b4825a21a085a401d1cf1005208e20c85210b2d01660fa805890434d9c4af481f9c1638741cd83a91bfa010c66245758202364c70d841d0ae9207640e881f07362ff240fce0f076a330a40ecdfb1c020ea4660481b82aa4a5a40cc49f1339023e047809b004d205e7c983fa90270c940b348118a1a4e82135c65704d5200e31982d51be118ce40186331561203e24f8a42901b092c1208a5890171fec76748038c66200a404c1210232009a403c2d51bf1200e1658a6c8ffb0b2456847fb94f62bd43368adc8c1b0b1409145fd84aa0b022ebc60d0bfa0642047c08f004d030e06580c31a950e1e1c385d707ad1ade1a586b68ff30b241658a70844b03a411247f38f0e17c23f7c37d2809023e0fb808e8fdb3de48928f3e836f0c0c0db47e78c0a3c9a3edc49f162d1f5620c8e268f9b0bbc96181f68f97147c1a58efb0302045c20047c9933e19b44c147bd858e208a3d9c71d170a0f5238ec3d50bd21b3c38e8b1c8e871a24772471d8f2e1c743a1894e8e3b0f542f486cf0e3a2c723bfc2d121051c7638e81f50bd2420c1a183d50f2e0c743bf860f24391c761ea85e90d9e1e5c58e86cd0d9e253c59387b309d21b3438e477f8c1e3c9c048894f09d216443c587030efe2a5a3dcc0170016040a3cbc7970f6f0f5496a85e88f67106420d8b1a8f2f17a476c84ad0d3e281400082490f2d1e069c48e1a8d770e1432745e987aa17a43c087b309ea455430186cb186a1aec29d853909a245b41fb93ed20423f6c65347b387aa17a427a87810d96147429c47b184aa065e0e681968f031e0458f47a786ee12ac1ec478184962b9a2fdc1cb047501ce03982308bd317a458e45f5a71211322f4cae70bd20f543c08ae71db217ec3d185f509d2253a3d1cf25041a16540fa81530696008c633865d070a171c0c845f58bea16423c0c781192e0f523d0c6db1c4d1e668048d8c8f070d1c8c647818f061e023cbcb2322862afa0d4c50903511e16184936923cd17d62fa87888ef71dec2c84783848a0924572478193d2092c501477f861a057a3bec555212d1dc63b88a968eef0b647a947718cda2c2a391c7031dcd1c861a2911c8bf7292c37c8b2687ab0f5459245f59dde269c198921f134d0f561ea800d0bd30914502454d80f6105406a43d5801a17a476c83d50a9a1c841ae86130bf613bc5b585f50e021f1c9eb9207012217b48788a968beb3bbc77487970be917ee3b88eeb0f0517d690f89a88a9b3b64184815306ba184c4a7824b0a9a181c62e8b2710b214542fa88648a9b0c2459183330a2a21643638865152a1f5c161831f0a990f5600685e91db20c241ea86130efa1c8c277877717a6262456285fb23251df61ea8613001a17a43be8ed90612092c3c0876f0f0a13bc5b58a990efe299a3c2c9530efe24b23c1c79712a51e0655f8b230eff0b2420fc51510c90f5600685e90efa3b6418483d50e461ddc20f834e8eef13bc3be8b6b0e921d2c7778777250225fa391c9530e4623e21eac00d0bd21df476c83090696092c79f877f217a107c4a781d507a91dfe1848abf129a0b245bc84ef16d6069454a477d86660cb4562466f8af219bc3d9843e8ee71aac7cc4771a43e23e23aec1a51db91c8e141892c8d2b1a543c2843e8e430cc44d345f5883e1d7454b45e98ee6003214cc5f50f5217a2001c0030531189e0018bb28bd3000c3c0454f80061e622a0c0030a9d10fe0018782883f0b24560429d864a1502006c29d001a2b9a04ec60727150036006809d083e10e4368894f087e269c2f487011dde4dd459345e9a38e28122b0cf91024910fe18c86070c4e07d432981df0429107e04e800d129e1dc421c86d10632181c32786530b5e269c31780ab0bd21df410c87210e19003604e894f001a107c58f89a7017a2c9a20fc51d083e45e48028b1f0922501c0838b6f016202cc0a983430ea6106c5f5843f24ee36445a086650ac23e3c080804b05863d9221fc0e501ce2a2409489fa883f2c7c002940716de02cc0a9841f01161c8a20fcafd001e020403d841f1989022e1a1831903ea411c841400d929e027400680bb0e5218ac40f89a6801b054c28e834516de501c913800d01164894315872917f610fc8048d9701ca2a5a3bed20b2126293a3bbd375261a2b123b7c34b02a6181c18f81f5036243c49178c5d01420e1493c8b42853b027414e8ae70ede058476c8771949608fc502476f8ede2c7c76c80bd049228223b7ced9134a09244b6470fa41632d406a45f98c0e028c8b6459f81a234b2265c3d70b7a423a1b4c3210a810a7604e854515cd06be277913c813b2c745928369053a132c2cf8419048a1dcc502834b09ce054c19281af03ea16443c587951dea1bbc92d8bd30bf217b41998f2718ba2b1404e82ff178a197e12d84008bf3139c5e98bcf1532299c7b692108b3f132c1258b1e8997))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c126829f20b10f8e0fa8f8b234e191c5cc43c183ea0c6439e8ba10c8e074410a4261868607d418c82611e6e0e465c98b991fe1023e5d081c1011d0e1e0368f7686a3181c5a6425d84ba073426142f983962e82177c49f1571088621683ee839f155479c41b58c723882070cd77018e33a2003c007036a0884012831906aa0bbc94a802506320d541a280bb194e177c8c58631072a0d0430390bd039e0384253926506ee0e1c14bc3e50c5d038634180e08443009418c800706aa0d1417785210da618ac05d8ca70c1e08540f0842e836b0d44012800706320d541a2826b0c6202ec10082f908320d041a68df11aca36e40da8de31ec6073c1f141b584420a5c39781b486a30094003831906aa0d141a0932f05f30094003831906aa0d1405d8ca684d702ec20c862b1aca388435f86151055084e25b86f701a9083e25183c083ef06942718f1c8327109c0fb8193010107de021803f08a1064e033806b22b5046627384e912b900de08c8192800f00940fb80070426129c1a883910866329c0ee820f098a134423a80010c0e4fc41fb9021083237646c88e1f1c4615f401b826a841f00947d68ca7007a129c040801700d63edc0ee81e3000a109c1a882d10632123c3038ed9217a08547ec8fe905f22baa0fbc0070426129c10081f7083202ec6b28fad194e1afc0f181d703ba00f470e80810c7e01ac70f83f3041d07de0038213094e00941a8851f175e060493792f91f6e4ec208bc3190a3e2ebc9618181022e4be40fb8542890335bc0638ccc842700941a8831904264be405d8ca50a3e4b0c93781f71f8e4ec2109c521000e12d41008ca703ae07741e583d10832083e6b28de31bb2382c8178dfc800f083c2138025000e3b641a882d305a212042ef821301763eb41538607217a4c4499192651fd240248da4481841e00940038ed906a20e4421386cd06a20b4c653860709f24e44040801700ce01ac7ec8b2d0915083e01280070d9a3b641a8802505a61a0c3188575072a177c10980bb194e075c070c419105d001e0038427004a0d44168831901c2084c05d8fad194e01f403f81e326220ddc991808f01b60e1c862927f0c52175c2e3820f085f10644128d6481c300941a880e107234be405d851f258649bc04093b081c3001c2138ed9004a0d441688fad194e02840f18081002e019c0358fd90916215c83184191fd20e4471040079db200941a882d30aea084c05d802506a20b4c76c85750426148436986a902020b4418c8ca700fa075c03f81e303ba18ac792808f09fe183c9be8155042a0bd4070810707c610bc240800687c710640e340079f5a138424283f107c60e049da93a70832001a109c3190a3e2ebc0c08117091201fc0ee87cd023a0214109457595f215d2417ce231c3a378c6b28573283120ae05580ad12f5209e9c680249007030c6c145d78d56175c62e44dd9ae6200c713408d868a147c0a9818109ba0234238412b825632b465f813f198d20963f386be9007108435f47e78d3a3aec31c8ec08d3b18d431f8ebc8b8f05547c344778e32066a1d8d1eb27290d96187830d127508be12880e524b108661de83b119dd06c62748c3a804b11dc0d88219004a181c60285c7045e0d922e3c477043200943b78597883220ac57b4477836214845c284190b2d0d9605d87cf1ae506c6012852103620d945db41b18d3a08640128521176e06c436b8f250ce60e142e3819108ee174c85e44778a424e7c20c84768d3b10640128bb70432181c34e87e68fdf134c7aa903a8fcf02ec6b287cf815602b44ba469d8a3e4a6c3ae82ef24dd0d969ee86d6845f300c0d8864f1c4e188431180cb0d3a08bc6b9421984321f3c1b2467d8cfa1fba3e7c521004a4f74375c6d70fa9157e29086d686cb0864012884310450866012831f06ca07d494386eb043213a42af824b13611e8612089788dd700941b2876f0a5b106429087a086cb086427485910f161c0c9eb8091004a2034303929a84333b6410c80251db20d943b7852c86cb3b6429086db170a25244ac836512bd14b64af86f9122911de25a8e1a886f13fc23b4025804a10dc29686eb09d216443c587030fce4ff221bc52d086e1bac27485910f161c0c41246eb9db210dc49c452d94f610de20c80251db2200c21b84e90dd61f3c2c8878b0e0614b43f3c0e326491f3e274855f0b221e2c3819367133d1bae274855f130510de10c88fd086e092c1b989588433086447e46b1a62229049924595865a2daa25dc8350f15009620c8ed9004a12ec49c84e911762bda25dc0251062264a012ced9004a0cc48ac8595064e1274198850d1282503c055921f0976092c388824112b21bd43758915081e1f9c1d388948b2b127421bc6b112b9009676c8831004a23f42ca830709d20c9c2c8878b0e06057c04887e7136e10dc4bc4595804a0d8e2908c96804b00942138ed9106223f41b184b70f161c0c29680e513050d8e27484910b221e2c3818ef50a5a038c4da83632549009620c8ed9106200949cf84b70f121e2c7778703105e4dd43e740259db2009410c849d89d2157a10cd40f035313944a3402583523b64418849d0c0a0c9c47e84e9060e3b543c587950e061bbc9eb80911e4a3c9c05d8219042e0304177859503ba074c3428025145618cc1a7449d9db220c40d4849d273e12dc3c587031272) (ReplayFast.packedGroup 6 0x95416686dd0f121f1c26993f71fca290a36ec3410576297a33ec4e70ffe500c3868491070e22844074599800e3b84458455f938e18e441c8a5e8913139c2728a4482eb29644bc80bd14bd025e2a1809702ea001c45b80970a86157c20c852102ea18e424c800727ba12bc05d8d6709121f3a0bac17509220e1c24c85e9101e04e627c8377084e4c448dc867d0cea0dc409c4175883212dc3c489671dde143451a833102ea09142cc41a396e2383204bc521085e001c10080970dba22742fa843306ee38240d181a51bc1025e29086390932001c04b4887922a47244e34543915e150c4438a1e8a8722bc2a18a3491af01ec105c20b042523562ae935e91a71a7c000872d8d2629b22a0c72d0a8122f6492890303722482457c8bd115d234696a8a7a919f3f9c3dc8fe291974be487c48c98f161b022ecc5d924a51f8e4ef87e31559148e11f8a18892f125c29148c78d2624ba45ec5431179230e35f8ad0917b1be445e48bf847e242a07bc501216603dc0b448bd910e2bda45bc09d11390a662bc8298916b10748e048b389262a3a458ca5f14961afc514489b8bda06b233dc11501e5137e274850b22ce219426f813f27e5150e1208a1f0482150c4588639083212266248f250f16199433d870314864b7c244889b1229150e1208a5d03761e2c3ca8ef50dde218c3f885ed0cca22c452f83090a862d1a458c245138d22be37c8aa89157139c2748924915300f47fa48a7864619ec9a585fe835313a40d448a58dae3a02451c4631c31228677a8568913b14849db84b31c65226e071927c913310646244897894623622a7c61b0c3a153a308c703035d0596071816486fb0fec7cb837d0c2122464488219912e0864435489787560edc1dc8cf29127364c6c4813719590e966848e9d074a33ea448ccf11a0d223e03a81249103220458e488b81b23f2a444c00b01f913ee27d86710b7508e611c92f48987147c2614887868a3b8a442c6150c32295a441d29d26b509be1378b309103126c57f46098c1210da3d9c49528290b161a387b2808f0ca42819189008d09be34f88d10001063e162826e831b06340c7873e90fb13d4367853889ab147c26a487b8da24e3243cc2d11f551d762f6875c90530c544144877a5de43e2433c867071521ce947917c90e318ec71a486b9d1e3ad41d98d088c170c9c305805490cf20144334869a7a622b45a248678b723de411a4083861e020a3d2c2c30f492146428913c90c7139c92d44b98932142c19c869308d212e45f944699f660444234485f8d9a408a42ec7d90dd23c4a42ac7010eea3c4a428c0e525f9213e31982d51b69008e1a4832502a607d4011484b8a0e22d2423c32f179d211612489ee8beb14842fa47e1895e36aa21fc7f9087e4d8c12289e68c8b07ec3f04601848a286221fc30506062772129c253087d025e36d85ff0899008e01187730c020f241c292b4804707d41a4832502a23c9c10a8c5d012e008c17f823101661912421c6890c4d11a6349846890834f24558483ba3ba3f9c8cd4839867e2332270c4e1146920d67d9898c9063187c4bc482f8cae000c9fd482786621b92343cee91dde06fc3434825914e12da2dfc2d10b7d200e164892e8fd7188c98a47e1868e3f322e9c6230ba51f3619989b68f6706fc84f8bc48d431aa40a88329068e095417f81fb206e07340e5829b08961a822bac49f151d0cde08583370ae91b0e2858bc30d851c1e0a691af06221c1a3a0c4d31eaa1f8a39dcc6f1c651cce24f89fe8e5f128c4cb45d38ba61942391c9152386271a37bc23f0486285234ec61512f5083e20e820e81ff0b2c07f452585961cea244c5070a4910be21784888c83190434e422f861a08ba360c493112d0036357800c8b9b0d242e646bf88b61cca31fc49519290d9618183648c73001c3d9462983ea2f12313c3470fc10dd62bf83748c4b0b4c34140038af2000a2ebc3070fd514962728524886b0cc459d431f8b4e189a108c21108690ba618f82e88827054420945bb864e1814360459f89ce0c2409144e38592138a2bac0e52071150e1618bb08a7b06943a044ff893e251a151c31f0545138e183936289c3451457b44dd81ce29ca26ac11d0301130e08e817e89131224519824913751226121823f13d911d69f28a36885f092c120824513890f8e0668cbe808f06cc025804703e501060f381ed00820202011c1f500450a8e77a91630e45045e18c917a804b0d1408b4007804a001c8ae83e283f307d40e685d70545023e18c81f506023cec1a1873d1742023c2dd81d104be07e40c843ef9a2637340978da687c70fbc30383e30176009418c800706b614f410a81dd194d0fbe1f180bb000e13721bdc07f06f60f6a1f1c007104d0f0652c861f166d0e1e2518a3a86af02b4055897884e7176c0c841f983f24972130cf9f1fb9030e061859f100509763a8819e83a70ddc1ec4023839609741ab82fe800f0094003877f004a001c29083511e9a02840fa8319042a0d0c84187cb0046074c7ed92db04c24f8c139426188322fa41c341d39742074c653402386a23d340fa834317320c6410a86d31e6e3cd4792921d1e5e1a140e8842717423f0c7ed826100e201b401184d5091d0e1e3189083068607d410f8319069a08041e092ef1f86189417f8387259a00041f181d11726191c2a18db91bc6)) (q (ReplayFast.packedGroup 6 0x4fb495e441d8a0e107424b47e386e6128c56b44dd8f62137235dc6bb15ed1f561c68cb700e205f23d8c0e501d224ca3d5c31d22f51e0637689148e6723f445c895e8e1724e44af85eb859617aa372c683095e202a333c565133d186630c866712ed11a628884688d77116c4204475939611d20c7c303031d1a8627691a48d3b4e24936421989220862250caf909410cee198833a82730c7409c40f7863603da02cc15300b11a5604b8a1c811b02345d746819a92376233dc58f11f919de45d8a1881d70c340754673952206e454646678c321a72176c58f154103ae27280eb05d9191654181b9150d07be4cc899b03de2652176c50d05da149a2fec58d0d0117ae28585ea8beb02f457b45f38496275a2f5c333024517661d78d028b6b26cc46289b886770cfc19d8a36844f464c30982268813004c20445a38f163b5a2cfc01314f515e64799367131d154e38e8f6107a915268df815c88cf0824739444b946a08fc4f744298aa2176220bc78b0e0609044434409a386273a1d8c9271f66245a177cfb31db606da14dc8c712bd094e20b86150d850816210883e83970bec2f5416b85b205aa0d4c40908cd05d625b852708421b720b7c4190156204209cc6cd269904260ab86448027004c131882f03ea4a5421440f3a2ce2fcc612921b2361004e009816f23d6042407984990852098c41781390e66143419883050dca0bbc1b087da82df04240798429278e004c24c8263105e04e4286849d06621b940b741398272269a084c0f30b6a0ec42da80f30932127c251852112722b745738ad7114e1ac457a40f384c620bc33b814f0a1a03cc24e833102121a9427383090a92167ca0191b3119a46c43c582c3014e041c77a8b8110c61fc40ba816f21ba4ca42258a4915a505d62bc87bb22ce168c32b85e30d2905be497836112bd042633b80f3093a10a4131882f0212257c8f590dd02de139458b416f893a257c19094032366029c994844b0a1a0cc48d881072366029c0b7825523020b0c142812325ea0c1450b410981e619dc2da8263105e04248f5817509ca27fc182828306c22ae20bac5b504c620bc214867701e6042486e833128061eec8d991b10d12029c08393290896072c0b7c29b15a1042624e8521021206a4453895c82131274a018361125d03ce07985b515ed03ce33b850d01e6139c293878b1dea1e247779403029e16d4214863104c620bc19f883922ce2fcc99b920b0d12168c0838109014e08148f590dd2652112c0e589df10ea2ab4189816f02ea06b2102cef50e06098c49c820513dd03ce2da8af70cee16d421480f323d622bca0185f481e716d407984e9127103ce33b9403107203ca102c253172a081490340f38cee16d42148263105e03cc0a8832123d643742fa84e527962ab456c86a925ea154c350834704aa19cc14285f30ccd17d686e80ef24ea0cfc131882f236230945f98107014e1a2499480270bea072e1a381cb0bf917d614d8ab281e719dc19f85b50a4217d445380f3106e30948b384071c4d17d633b833f0a1a16d42148263105e1c2c41986030a4e46c48b38bf30f16041c30986890e0607f42fa87b1086d19de00985b5132619d6122897082974c040a542538b463bd478186571dea1a9418a92071e062e0439f85790bc6094a304c4a3160917d63f189288be71a647ca45e79c4e10146b945538aa2154c30445d39f864d5226fc2450e6510a629085b50fa90d7e19984de85db4d643c542b5a7a621a445682ed0fd105ee75c8dcd08be3a9a094c3a31d5103ee68c8cb908c633f2039c1ab255d004e00985f308b6098c4178073113a17d40bd867b06ee13e41a581290cea10a412c845701f60b7c2008443056a417a0bdc45b0d3e0964094c5d306e20d7c35d407380e614842da80f3914e1b5a039c5f308b610643c0405fa61639e2009c7ab00e6004c2f9845b04c620bc44e85f5072a0ddc21980f31c12100402f81ab1bc1004e131882f0f56463c03980b3016217cc22d834b02a605ec46d88a1113a17d4602839506ee10cc27c81291c12017c6f092370356100400980df1e32115c1f2932107f501ce46d8263105e1eac8c785f308b6228444e85f500e6189c0df901b046901ce1ca8263105e0d2c77d84d1180a05f422d800f244a01cc33b80a506ee3e5c69f8e090bce4c5c6268de091b71eac2f9845b23d617d23c0c521095e1e023d5c5210b6a1b6a039c2f500e519e67bc80408be717cc2dac26321de20ba14dc3230c064bd433c8673070a07f411a864d0b6a0a6a2f9c5e90a5a236c46e457b8af6178c3d585f291bb148437548db84c620bc2908465000e229c46c832325ea098c41786790ce60e140fe829b0a42229c30184191c364b8c25a48d989fe470c39947d58db61f5245bc41712b6470c50a44658696119493a8401265203b241ac835136d22be2728adc9143148436d85ff0be920be41780970a86187e05d8419015e359230cc61f0c3226ca09cc491274e04e4397482f812e150c37c89b6807300e4486480f89ca2c523e7c02115ed1d0627484e511ed1c2e4f88adf0e8224ea36ec4e909ca251233ec5e9000e10ba2ccc4e909ca243a04bc097143d157e24c855f270d05d62f7882e812f150c0ba80968abf1c2c5a4417582ea1664391417582ea4b544bc8a5d09ce157c96a8a5d09ce1434189867d1452) (ReplayFast.packedGroup 6 0x9a20b7c26903de4b5404b8195001a05bc21187970876104456886090912285a21dc269001a087404b4423a5aa025c150821d15a105be0f78269001a0cfc96a880f02dd07be134800d0a1610ec35784e7044a0c3c211849909461e5c31c80f70a46150c20c85290f163bd43598665262207bc4b44543903206e44b545238876130627388bb001910ee134800d098210ec24c84a30f2e18e407b85230a8e2b3412882c7142626c42a18b008a8f025c10e89b08a471304134843b09321e5c07b8639001a148c05e872f131a25c4163825126b60c2c3e9840e8a871ffc1859351081d148e21d826909321e5c07b8639001a025c10e842a887709a4006843b0a462b3425c879701ee26c419c91588a47025c260826904da10ec0068411136110ee2918421096e1e247748269001a150c07b80bd0875150e006879705422b4400687970542025c0bc824913c9148e2608523012e0034134831b084212dc3c48543000e092413689708a873ba4777850124164cdc8c99071014e041c3098689265217ec148816b806e05aa291c4c1012e0034134842104da1e5c76c880108551306211849f162209a424c879701ee003405e93a6884709a4006842301ee1e5c150872109820b4456644c18e423b6412482d113c910ee9ad898c8847108c4d88ed9085709244b84423801a104619f9158881f4c94946931084d309a435788dc841701ec20c820a84d32bd413480970a5a065431880130652180c97a80470bee19c41c2841d05d7466c22484330856376c71582eb1c5909a613480130c660b5420c8df084d32bd4296841915ba0034285860306524bd400982690f2e150c29192d9014e147c08f878b0ed61e247af93950cca1394074843b0982108c208840f0c260e0424786970d0a03e43264543a72a17c2291c00d0f123bbc9ba89928897126429086db0e7509a6332841715b9081619f809709ca03ce0df80f2801b112c1028af704d2003407b8097032a089458b89b7061e139c33b8419037602ac3c58ef50d661ad43329311160e4ee446b4269844a139c280849910961e243c68ee90dfa09a42af883521661c8456980e30586495a134c097162e09b42af89b6840b112c187822509ce1abc57b82050a46003431c80f704d2106428485290f121e2c7778ef50d6619949888543037216d49868ace8a874f9c4f3940312e5148e18784e70a0e212c3c58ef50d6a17b429181b9166d148e04b854b1431081657b844b061e089427386af040a003431c80f704d2106428485290f163bd435986b50cca4c4450c81b90b6a2c0c05584a311ad09a65898a010b4206e2102c22509ce1abc04b85070932212c76c878b1dea081413682690abe16d2134c55f12e5098603d826104d20512102c4e716260814500444b88962bdc96a8b388897112c59c4489a6224c9418582c704a21ffc332914e88972cdc04b8179070f092450c426d86361db2056c2d126e502a635f898c812f02a405680970c721c8a04bc0970a8602b43c080a9812e02a407b80ad095a22c2054c0ad012e150c24485970e2a1d2c38191df122a12241368597012e150c38a874f0f0e142c20c80ad015214a2136c4890a1609b429180ad012e150c31c85e908961c543a7878709a6290c1b983870be10bf62a782fc84db3b6413680970a86112c2bd871488eb0c0c2f5426d8a4602b404b8543146e0c0c165841918921e2c3ca87370dde2f3c16d84750a8e09b493e45238cfa148c24c80ad012e150c20c84b70f2a1bbc38a8a348a4702b452d824b146d122652f80ad8df202b2109c6bf0d3e000446380eb157102b604b85430a4602b430f8639117e477c3818744815b025c2a18523061e139c1318489068a03dc76c8f530b321e5c89f80910932212c3c58ef50d6a17b49328419015a084c11f807b13f1187e376895e8a47025c2a184890d62148c96a89610dda18e430f4523812e122435885430d8218e429146c18dda090c4ad46b19db21ac496a823f14351ac676c86f68c3f470c50d4599868a140418d8f5321661e4c46744898912025c2a18af7108e15ee3a787871131122631c8474882f03a436040eb905e4d9a04bc09701d625e219dc98723be08943768703134226a43c586b1112e266a135c6ed12f903ae37c89b7012f025c30f80eb067e2974273816e81d7187c52f40a989ce297204bc26b012e03ac96a880b1469025e054826b01d60cec19f80970f2e0dcc1c39158812f4b5404b856514690cee0758a5e85d700ec2bd40eb84d64b5417587130fba090427040a9815203ac19d848911750cee05486f901d703ac04b8a61044a291a075c2eb1dde1e2407581bb163103ae28684d2815309ac41580a925aa1be42cc833a81534b5407588370a1a1f6c0548527082e28da075c8370c72001c9e180a901d520de27484e5129520ae135860325aa1e7c332883710561be419d84e5145a09144df433b867605ba415c26b25aa0cec3ed883f09ca20aa41fca4704822b8241bc33b0c72001c93e80e30d8220dc37c8a42906f4f0c8ac40eb812e24540758a42905720ac61240eb892603aa360c4e50d8210942498860905f1c0c464481189ca0c0c26981230f160b6c39b929e901725e424e89148fe3004c49091c313ad1fa68e18a168fc70dc41fe416985b205a220ec7e324f5098624c826108390a6e14d894e892f))) (q (q (ReplayFast.packedGroup 6 0x142c77486c70c2a25620bec003125d05d63d5816b821e142c079810f008f0bf4023410f8006048c087816b02e9043e091810f09d205ac07682450b2a279a087c1230f56043a0bacbd125aa22da087c16b01da1bb42f491cf093a043a0b5c6ed0c71048e001895e81d7182c1ae84fb07090036001800d129203ac28585270f161c0c8ef8003128e003400180eb0dce257204dc153068e07d418c8f4d05fe028404d825b08020be401340eb801a03ac078c50901e503ae001894b044a2582006c00d05fa003428580eb01e6000c07884e5106624ac96a83390dba05d48c3878881e3003407580f10a1603cc31c812325aa003428580eb01e203cc31c8003121209244ac412380062414185870a81e3116c001821281d70034285800301d603cc078834d066611d42f491cf22b21d02079c4e90976149a078c0eb001a142c00180f110664b540ba87891dd203ca078c0eb001a142c29387891dd203c496a80f3800604044a386390a16000c04b80e901e624244ac821d0b7e047c33d40f38a421c743f040f18a16149c3c587030006025c2f491cf0af20cfc07940eb8dda000c080845b00061484257894701d2364a023c003127100360018837008e0c0c075800d0c721fe407891df0e061d2c11c40f1800624c41968509024500361818003106e141c006832d0c1903ae023834d000620dc07586390bd2473c07891df0e061e2c293850d021f09144b940f1848a242a023c00301d618e407692d5008e1c0c3c588b7096d03b6001893d13e614248e240eb800620dc28385270f161c0c023c00310410036001893101d62aea001c003012e03b40ca800d002605e2001c16b001a004c0788003008e05ac0068013012e116c0e6826d11a5000e00680130aea05ac006801301e206ec023809701da18c40b5834b001a1404009821f0a42116c25c81cd063642cc3c98683095e3f9c0818e2f17e236ec0be85c7021e08ac1148e2d1bca062c2d38fbb0e4a1c9c398824d03d60c4c0d685ef00062a3a0f5c4ad14dd0736006859e837703b4006801311a103b6006801301da06e61258aa082f309144ec40ed82d6003400980ed093203c63cb80f714f503b60b580ed0f2e03dc29640ed81da05ac04b80f1083212dc3c686fd05bd03c60dd84b901da142c006801314f2298c07889cf0372112c53e40f181da06ec009800d14f2108425b87891dd2025c0b5826902f2028c93e908714fa03c422186b722ca134416b889b1f2d06ee0068013037503b60068013039a03b424c849f0c722a3412389d081db07340068013048a03b400385f281db011c28581cd066603b43c48ee90d8e184c122878b1dea00340098797097207ac9a089d683d700340098097064a07d40bc80a303d6451c43141eb86ba29ba0e6c16b001a004c0e68499093e1e5c07b8a72839b004c006816b012e06ec285850101da1e2477481cd063603dc76c90b30f261e5c7f384b903d609242df8a6a83d716fc4e641cd802600340dd850b0a4229e421081cd0db229f47b389cf000e1b920e6c013001a29e404b81790492273a0ddcaa51db209244ee416b802600340b5898282df10cc1ca837706de37f20b5c09702d6003400981bb039a10ec0b7816b001a004c0f5849909461e5c5538373150907ae0dd833122b107360ca824513b906ee023843b02d600340098a7b25aa2a9a0b7c09702d60654006801302de06ec1228964837705bc198800d002615d48ac416f801a004c4c18047087605ac023800d002605bc96a8a9109ca22ea0b7c047001a004c53984e5093e500c1028a6282d7011c00680131306003400980bd154103b6006801309a612dc2108a8c808f00340098aa8801b0034290834d0dd6025c0b78195001a0c0c165834d00261484023816b0a161c5443287490c263ba40fe917d0d12105c43681ef08461e5c1b981bb069609a428f80ed023a073405991d705aa02047bc8f8903d506ee0b7841708461e5c1b9800d02d6142c165830310ca184c0098097032a011c19492f50c061abc31881bb0e5e0baa211c16f012e00340b5850b05960c0c4328613082e004c0ca804706524bd430186af0c62126417541cd8696110c0e6823b0cbe0b0220bc00d02de025c0ca84df001a05ac17ec7150fe61d3a0b5c013012e05bc0ca804706524bd430186af0c620bf40b585f706e619c49dc841682d705bc19492f50cca06ec00687db084617c40b782fd06524bd43328097032a003418182cb0a021e2c3ca87370dde0d3c11c82db25b24a7c05980e302d5108e16589a10a1203a440842fd865205bc97a86650026025c0ca80470c061abc318879709320bf42fb8671082f0e1417542fd882e2c5a134c0b1265108e6009843e841f092c59b41ef865208e20ddc00d06621434165830301564e4a0b7c00d069a14b2006c09703de09a4291879701ee1304211848902de0c3c00684e7032a26344b8881506720b1c12881bb08321f143c5878f17de1cdc77a87630d1a103c35986b50e5e265c33582fd0416102c10745238982108c244800d02de139c134809709320a84425878d0dfa263416fc31b0a0242cc39087931fc2038c161923305bd13062118489001a05bc1128269157212e43cb80f7133d1226260816e8877139c45d416f84d207bc96a816f087603dc4da443b84d207bc96a800d0f2e0a845688423895a) (ReplayFast.packedGroup 6 0xc4c043b1800626421b6c00315dd0d9600189d486c7000c545435f800629da1aec003153d0cee00189e2864b000c5074313800625ba188c00313d50c3e0018a0a85fb000c49b42f98006247a176c00312250bae0018a5085bf000c51842db80062caa16bc003135909be0018b3284db000c52b426b80062842134c31109b10986032923484bf02c42e6425390b226da127cd9d1b8604bc668424d9b721a8c7054247895221ba11cc6ab0d5a06420e8c3e31a6901560fa825f234e01541c281d10465089630393908433000c13742138006255a00dc89f00360002108c37724ca1ae4227420b80062754507877913f9062e0c5884515e5081600185e50d06390a0fec891043207f443583af1d2d07f61dd93de83f3000c12741eb80064cc20e6c003251106ee001927281c3038406580d3195106c60018afe835b388c0698ccc832b0844326418d80062b220c5c24b02fb09145094175800628320b5c0031355048e00189548233000c54e410f84862bca079c00317f103c60018a5281db000c9a240db80062c3204dc00315d9025e0018af08027000c597400d80062cc2003c5030b76008c06d80588007004c08791c3000600344ec4003800e03c409180f30006003400380ed012e4d0c4558639107212e43038985013629ba079c0f1000e03b404b9343001a048c55540f18006003400380ed012e4d0c4558639124e20e425c860711e2245c04dcc5d0135001e006810f000e05e408c4007821e03cc18a84e9029a001c353800d0c7203c4199940b093221fc1af87bb035a1e243c585e30d1e1a2c0c68ef50cde3c0a079c00d01e605e408780f30233003420440f3821e001c076800d012e18e4079849d13061e8c55340f389d229f441c87a304d5001e290800301da003404b892714fe13a424e8307130e142420c91c30b2206c44ee878b1526001c30387a30e06057c04892630dae2272078c00d14f503b600680f101e61abc0b5850b01da04640ba89d7238a22d43228491097d05d608c80ed01e600343a989d8823303b40798123023103b60b5850b023203cc27386af001a000c04b8921117a108431c8c45093212e447880ed122d05ae08c80f3001a000c4938aa50ea62774091c639093205aa08cc0f30d5e208a079c00d012e043c274811901e6142c0918aa30842163c4ed8639188a126425c898514de1d0c129412381e6142c087800d02460bb44ec412382320c74079850b021e13a400680970c721dfc30784990e5a3c9c2938bf301222d5208cc10f001a0464554812302ea126431c41238a1609142c78a788233043c00681230a1647140ba8363023105d62f989ce824713a45528aab084220941b189dc82332a8c1258a7c81e3003404b80f30a16048c35784e702ea05f424f8a8d023219cc21080f113a105f60ba812301e6142c006817d02d647143f789d082fb05d409180f30a1600343f7811882eb048c27386af01e6142c0068003012e247449088bd084218e429484930f123ba41d8824b1232311447880ed82a603b45c986130e861b0a091c0f30a1600340878123093e2a342c789d1116618e208cc11914e5048e08784e901e6142c00680970a4e1e243c58ee90e061dac091818b02fa18e425c817482fb13a4079850b0a4e1e2c38187891dd2003400191c50fe205f44e8418b95222a8c0becb8f25b905d6792877f0cca1a845324123821e048c006852114fa325c204412389d203cc28585270f161c0c00692df0233092c546410f801a000c49140f3801a2aa2078cb510a510036078800d092203cc27484990c720f5409184f9084e1fa4414874481e7124400184ff093218e4484830b0232257425189410ef615a2078c0f1012e0d0c006810f188205d427480f30a16477c381878b083214a2079c30d0fb64ee424c863901e505d600184ff12be126431c894f12120c2c2518941125e0944163818b0e6a103a091c00311b1043e3d580f081e71424274800301e64c9407188b70a9103ce504858f1ba903c609180f109d2043c079412381e200349ca84e923be107438185a315e5043e1998b6a81e303cc006810f0246000c49c833309461c544a789410e920dcc77480f08247000c27f410f89320032079c00d024613a4186849923be0394382873915ee0b2c5b582db04e219949dc87db26222c9a078d16512b1011e2578d92801b03c428580f301e2003408780470376142c0ca84e70a4e1e2c1878ef50d6619941ea93110c721e3437e81ad012e05d41a18003125e24240be8941058e3f7408392f1041506ee087804701e20654273850b0a4e1e24774800302dd0656001895c82eb142c001836502ea139c29387950dde24e41658b4682eb000c17e893a81e303c4091416f9f6624ba023c0f1008d05ae04b8639063217445ba404782d6139c08780470246142c29387891dd2025c0be85bf02de047c1ea416f82d6139c00680470246142c293878b1dea000c18781ad0bda1e2477781751212025c359866b0cd205f420c85ef0fee1e3437e87751dd23b942df8689020e1b0c235826106da25043aa816e82fb000c20888fc82eb000c04b863918ba026c399416b8006043c4ae40ed863207e4841404781da142c079804701db043c09186ed0c720f5407691cf093a0cec4dc410f821e142c0ba816b01e6000c96a817d03161e242f8418b8672)) (q (ReplayFast.packedGroup 6 0x27dc28e9179240e17b40a08f030cca13cca03834502a6001451d913f08e22bf40c79157051a1f5c3088a84828313cca0380a3068a155c0a08f4d227e0ffa0dcc0bd160d06de26394088007000c1b182f88353117c70a41a78f960a9c9d8418f8d3e00045be8b06830739bc73483971cf105fe2608123100d05de32b85e30d2219ba0b2c4f71e56059c95e8065030502fe057849d031e0594336817712ba0c3496e87011dde02fa0bbc6d102da13dc89c9129144602ec1ab8091008a2ce49ba8fe70e22354437a810d0a9a2c9401a8b0482cb063c24e8b1502ca05dc4a3817f0ee1063e3fd8331072602ba0bfc4f7047905de58a80af093a13bc89e87011dde05dc3fd8b1708724dd43e4417790b22c5a0b2c0af162a2c5c0b2894702ee21643fd4177962a05944a384ef162e02bc24e843909a61f220b2c49d02ca1fec3688a231db2290c11f89fe82cb02bc58b849d09e60ccc165856505de2f3c3e48ab90e9a14747ef83490dfa400c24881810b9a041c04f8165028d02fe9ba8b38815f05dc553849d02fe1b440c787c9034e44e489484f714461ee49188045230a287c05f8fe70ee202bc6ac41a7924612740bb817f0da2069c547418f82fe05dc21c849c82ff1fec0bf89231db205e20bbcaa1031e2aa40bb80bd0f9105de55080a312462a9c18a8a8f25ba1c047748aa902ee1dc48e7935b14d905de0bb88eb0939069e08092b282ef2a9c5548aa1151e1254212846914da127436a834102ee1f2405194071246041c18a8753282a27641618f2c82ef2a9c5508a8f092a04340a78511084a45dc0bb87d70fb2258c37481a882ff1fec0d38a8f048a27640bf86330fc9069e1998aa882ff1fec0ac8a8f154e04040db92df143e1c043848eef1dd21f4490385ed0c52069c9c8817f0ee106de12087fa834f2aa41998511048a27647b686c6831f06e43fd417f806e100494887c8829b2a8459a866d1621049628c8434811302241af830705f10226181830d05f9007e0c78f17036d0026055816a800f004c1ae82e105b6001c00480890482053400f8409024a10fa0a6c12307c61484092c14d0419007e1968605064e04940cc801f081e0bb40a6c1a70f960862092c32d0c0a083410b82ed012203fa044c605064e048c21183b105fa0d7c0a6830d01ca09443d182df066a007c0cc8215042e07c4048815b0e021cfc3538096803f0944163830d097a3d04175400982460cec0048251039a0c4417e830b029a024c0728125012d001e00381ea80130d7c1228364800f140c2dd8665003e002404480072335022609185208013098c28185bb23363d1410c8089000e32948cc84490011007e1d8840908d6466c09180e307c6007c78b8bce811308648ee851f011220ec0bf433b8846091419d43a58a3e14c21aec35d002508be571822e86bb4b5416d42e185b60b8496a801285cb042c0c642e185c206341ae810b02da0b6c09184c1109e0b5480b811905ca30d410942e582b203943cc42e182da0b84172842308d6048c21d8393979e1d241b6ceef25210b9604d812305ca04621aec36d02460d74172c3030a2e209a170c2db0d9a004a092c33905d61a9c170815a80830bd4989401d803a0b948bd401d837e0b441a383a5057201b48418ee106b645ec173831d0466150c2a2804103ce0e4c00e80b1009e491409243a585a23f4a094c3a509f604a427f8cfc8ab72cdc8a18acc8aab06cc0f3454f9efe3e022a5d00712b9152683887dd0e2622e22a3c5551e1d15162db854303ce00b40d98809209d150e32486d28a5b039c547417782ee45da294c5a720fd149e2c181a089bb13743d889188a470394074894685130b4c1444431a57a438a139c5d504e510b60398ef6867b399c735839d19d10cbe1af836d08321ef4211426d84da0b7c19e809684db0ccc197826c823b10b428f811d004e10c424745218d2a09041af436381ce0d8a286c6a70d4a09ba285c2cf170514261a282d11091141e4c987cf146914066e88d1f025e36ba27fc4fb0742345227dc3a502520edc1cf8cfe82530eec1dc812889d3039c56143a5874a3a741de83a71d3d0f2e1e590a08283111c445413d828236ea099c893026604bc09e8dba8267331c0998cb289cf185452f44e5866621ca26fc6170f85136642086bb15d1112e24a844a89a70cfc9ff44558a2221748be41738a320cfc962817288970b2c074883c861f05ac051821285d703949c184d282af15442ad41559b5e37440988e7c81ef48640aa8157004e01949f140a381ee137c1a28545063613948588455030213147a8804505d6217c0518765080203bc26c40a389ca0d140c084c51ea2028c2a28175047e03c2175c5451db2139c22582eb047e0c3a225c5451db2139c12482430895139e18d938489cb045408d877689bf151410c44d9895e1a7424e876889a709440729360840b1b5c10244c181360b2c25fc123023112ee1d7839d1ca912e632087e70c76190c76844b7a1260b7a1e9c3d300860dfa001c0031285128e0018880893f000c44242f780060bda24ec0030bc9126600189a28927000c4d74489800647f223ac00324cd11ae001923a8897000c4e144438006295221fc003144d10ee0018a688847000c557442180062b2a20ec003156d10660018ada882f000c51f441180062c3a207c00311f51026001898a87c7) (ReplayFast.packedGroup 6 0x15e66f8ca1224e081c23b872480a3037c02584f318360d2c07c85db072a013c25281050a3a0b5406c8465087a00441bf80292062054c1e685d50472077c0ec81e3043e0e8c028827704fe19fc7d782ff07d2444402b91271979015e3928719080633640cf8d2080a314741a593af215208ca008c5d50bb608e40ef81d903c60b54131834b02a60f3405880b3043e01440948011023a015c1d18cd319b6160489387250e3206848838029014a327a02bccef1bb24fe4729858100ad04762bf8397073a376466f803b00af488c893401183c604a411c82630696054c08e857f002212ec1d7802f1bb2068438b871f0c5a1d6433183751d4632046d040118afe08e4131834b02a6337466a803b03421c5c38f862d0eb20dd4657827522220bec68080111f7611f402b411d99da034c741405185aa054c13b855904fe4c1433f8faf0cb60bfc2478655023a4444083805107da050c6fd8395049a0ebc661414382860e5c1ce8dd919be34346858d110312160c2d591270bc615020a1cdfd07463302094c143025233dc1d18e9282873a942ec8e8882530e5c1ce8d0e81f30d2c027843d0f96105440f404f9746012e31880070d5e041405983950696050c0948f891ef21fb4433829302ce028c091855111aa03e40f484f9084e06cc027804b08ad059e0d180de8253037c0d18631000e037c09182c301461abc1ca80f909f2059c34f812882cf0e5435780a301f205b40b38491061e0464277807b036344f40729130828718c400386af01be041405983950372050c34f81cf0102415c0d1804301460b4c07c8ff3036106e6059834b10ce0a4c2a782f505ce077482b87ad0346028c14488d501f206c62138c38828718c400380df0286068e09182d482870b4c051807905860e54094851f23ae041c1098143023104a635783d501da04a206fc0df020a02c405980a70696054c0c184f3183618cc1e680d908fe068c40189388347068c57a89ef0126471c379854c83470b240c7c24513c9060e260932b02d30634163811882cf109c28f86e1090a48e422940f9894212d43418101093a000c6d440df81be0414059839501024af402183fb01f2059c325818282cf317c0688d450742350a07ccf890cf1037e08280b3072a18c406f816701f244947c4818f0ca1059e00386af276202c41a581672106012426a816881bf147427980df0a71059e058834b000e4ec4357804925e61354051816881bf041405983950c62063c7c480f901be001c9d886af0dae028c84192f281bf0e5408280b3031e3e2407c864b0c920014058834b02a614742798fdf030240c40b382e7046607540d881a31e560fc406f82d8836313cc28e834b2722085c26a83eb0acd059e082818f072a02cc7c480f909e63f7c818864b0c920d2c0b381a31e7e07548d341a381f24bcc9d8418f81660e541a58c13224a1f542a7864d0a3e0b9c301818106aa1a8c8bc86d682d303b44524105874a0e540828b6f25aa0f5443380ed0d3e04a61ca84b30706128c7554105869604147cd84c0820b0d2c08282d51f36048a082c3a5072a0d2c082851d030a038408fc00f1f6d04161d28631010f001c357808681f30cf46738ce50746399206cc3230209027e1ef81290115021e36b847501da3a0201bc6af0c62001c1a483290a06054c09192f5006e472c2b1809f0f72046c0f9927d01b2237c1b382790cba1dcc16081c1010d036608d800b002e158c1a4832902a613441f586b7030a07fc03880650ee61a1407c80b987b62074045409f82460ca497a803723961abc318800706921aa408f84d107ce063c82d809f03e605a42e380d904b6061416082290171027e1a4809f0b95063e3578631239e001a0b4c1f30c06205a08fc60306524bd4281815302461aa408f851f10363ebc16c931b0d09047e091832925ea472c3cb84af0d3a416c41d8f69034500de19486af0c62001c2818037023604540b44037806e0ca4301811f07ea02cc032818f24ca022c25184b32665063e3578631000e0d2489f4161856a022a08fc6af0c6242b4003403786524bd43578631000e054c35492d9023e147c2138f8d06e605841f2845903de07cc01b869923460b620bbc85525b9058608f92d90dc21d9c812415f880a384a084c10924610506167828a81430b24199830910a61f943d785d709ca05dc432408b81162b5c0b0808b15ae057c4a08307160e06c40508997048228ec0c789f722aa181c58284ef02824dd4048870d1dde43c43a487851509063e045824515ad02860458ad70142022c56b815f1282063c1208a3a831f06c48aa8b0501162b5c583876f10b22a120b0c24b1601057e0458ad71db2028612289f6811706c40458b01014225040b08a3b047e3b644fb40a18362022c580815f13ee21ec0508b05062a13bc36881410122166c27986070ca60ff432785af052d057e0508b05062a13bc0d8808b1602024c21c8141960e265c9bb815e8143022c96a8b00811706c40458b050d9e2e1412489f681172c1c00286af036206e44cb81530a3a0d14051940712821d4c4fb84f322f202843e38ee9011628ec89f915708e20f52045c1b1280e054c0028b0701164d6c55a40a1836206e44cb851d014625048bc84f30ea627dca038153000a481c2f6814101163d340c780a1011905060d881b9132e2c1c05189410ea6)))) (q (q (q (ReplayFast.packedGroup 6 0x61e1468212801f13c4040800f094a064a045c4f3211501ce01d85e080c7193425c82da80770ca42c485dd00763de40ed805d866a37f201dc58b065237640dc85890b0a161c2ed85dd0aa201cc7398e911d86396401d91050e2e18b4031838f0526360479a805c80c706e4194858500e639cc2c38ec30b1637642c48e910076441438b862d1cb2176c7508063224e3eec19d405d80ba343473a904101163b148068eb680e7162c1948dd9037216242c285870bb617742a8856f03ca0e3c79a8073043e232c0c340738412067438b862d00e639348938e6a80e708240ce871b0f521c5c3168073224e3a8c31a901880e7397472a8e5b04ce102c31a8d75154201cc87c419d85f20674a068e668677087c7f58ec085af0b5c74a42f980762d3c233910504123b0a139c05b1f6d09762d5865704e506e60ec833b03c616142c4858b06520be46ec85db0bba01ec685825d19de33ec66f81b9224e087c7f5433b83c617742a88293194d0c2e239838a837306e467d8cdf21ce34320dcc1b90616198c72a4335998a06e470543298bba0802192ccc1039a37ea113c111044d0c8e0ff8cca86230b9c1fa42ed880e2d92145c2ed051633040fe8cc88517067c145430f99d639a40ff8e78861706e40ff8ea2851738040ff828a85ff4cec03a813285fb452484a8cb704750bee17d81a7039a33e217dcd0503fe3a2a144c2891d4a343c0dc8e9285f337649fc803b19dd0a261448e89039a33da144c1ff05110a3e167828e85df075466242ed85163312175cecd033e3ae206fc0df12710b867048e27034e3862151ce091c7207f471341b5836a0a8c70081a71c1d0a8e0fe81c31bf509ee13d91e8851b039425f422783de01ec0a441bb8d5e048c7ab8ed901e20a3431886cd000e130404d81bb09260d3c3a48ee9054609141138312851b3b64138426b817a09aa138c28d05b509a60b480e5031a094413482e1001909a618687010e6a09a4138840d02e90b8696582da85b31a0c00181011b5106d67058dfd036a387216bcd1303723a9a163c6590b250a667819207238e0a6215fc34303ea0c641c842b585c64142153cc410025058e0b1935d0205080e10187068547025c122826a817f02fc3e4429f853e0a8c23084631af50a8e5c88d52853f35f46c2845f1aad0a5e03c8ca684df192411a421b817618ac1ab821b1ada139c52c421d864a08fc221813905ae0874137428d849205d2145ce1d040e37f2144cd03034e343a11cc49d047108ae100822a84ff07ec0fa80a484eb0afc13a42798d3e22c4000824109b1043e406810f146909de4618b38836f06dc24342759e360af2139c019053e1efa12fc00b06fd033e18180ce81f707bc07d42598e1a3bbc15187490f4904de65f8df3026e36d2126c05b27da158211ed08d24c6040211cc683199908ae02a8e0a845312dc1d8422192b22bcc5508b1f01ca20f210bc3c721d506a671781a91b7d08361ca836e81170ecc0454207876a022a100c415011507fe1d7808a83fb0eb404541f38772022a0f7c49b011507561d4808a839f0e9c04541cd8746022a0e1c3a1011507061cf808a83730e7404541b58736022a0d9c3990115069e1cb808a83470ef4045419f8776022a0cdc3b70115062612f88e480bb017429441858b120f4a0c1d0a1220202c200bc017111105fe1d5808a82db332470e80c91ad1006e00d8bc682cf07d418c834305fd01ee03d808a82a70d641a180ba8287056418740778b8201dc28d8f688253086c45841058d3e156c000408790ae022a02bc08700ad03e68e58f8081bf039c56e40d98782137c27340b987b2070c04540b38c32043439440b183fa0f8404540878c8606d202bc8711c3901561c1808a80a300745e2404b811601ec100812302b203940258cad211a3272025c4971a5e4d4c82b4039892a2b72008c011011600e40288ff700aa028c025807117424fb202ac05500a200e4008808b0f22012a02ac0510c62068c04340518072004404585df0a3e0d2c3e5818100fe11ec0d3404f800e1abc36b817e8097430c9718f688073004404585df00720dec3e540398022012c02788e50022022c025804f09e6306c28e86310bbe193434f821f016602c4116822b005a079c0f6812d00a218cc02a8def0b522e8c1e8856b1bda363401c8df480ab38ec73d8e4f0ae2506c736405186961dbc3788050809f18c404585df0c9a1a7c10f818301da39dc7368e7b1c76032c2b88d79283608b4727404b8096004404585df0c9a188c3108653009e0b543b78437279a14742098051869601440c2822d115248dc0f44051a44a003c052404f8d3e10e405192d505a618940768101093a000c6d8404b8022022c2ef86530c620d2c932837709a20f9c1eb80b9095601f403f8007004e1abc36b80a325d60d4c02a88a880230d2c0a98395020a02cc06f804b09e6306c16a83cd009e00441c6869f096247ac12c805106e20df495e8ff5009202e4295827280a3188c2ea85c28023013c02580df09e6306c1a582d501b2054c1e6851d020a1294232843d01f2078c00892f300a2105467d80cd1a8d01460a9804b0a3a037c2798c1b069603e42ea85db0472041416a80d9009e12942328395087a004408e837f00520f3497981df03b2078c131821f00a2376402b868103361c5c3169127019a350208ec22106e1) (ReplayFast.packedGroup 6 0x6240014169991a000a0b1c8790005058643e800282bb144c001415b8b9a000a0a7c4c9000500d601a80028287173c001413d8fea000a09cc8e5000504de42680028257501c00141258f6a000a091cb6f000504867a380028237455400141198a6e000a08acffd000500c601880028207404400140ffa002000a07ed005000503ce28d800281e314bc00140ed894a000a075c4ab000503a6254800281b71b2c00140c78a3a000a05ac6d1000502b63678002811314ec00140858a72000a041c535000501be299800280cb13dc001406189ea000a029c4f3000501468bc8002809f013c70581b31bf9013e0e0817f1bf5011e8398ff7046900a659c869315a100962a580ae804709847ed401180d6430a006c3dd02c100263d38002800f0c2409240038012008c31880290426011c0018007001a0c6410c8187158617b401280111e4d00360148213001218c40238003000e13bc3528123097e05a4006818d02ea2a6c19c82510405011e01484bf04260024011804704fa045c168917b043a0b9c0b581af00a20034380822301e1011e01484bf042600243188007001a05ac023818c805300a402780f100420032027c0230146087c091804f1f864bbc0b18fdb00a60194038806f00da020c04282950046018c0338239198632f46598cc5199a10cc27e85ad216606f4392872b0eae1d840308cc7088e33040d3857f041902160118063014605ac1728cb28107008c09180670d0613f4859912f0106031c10c4083895a008a027c00900460d0c091831b1faa019c28686310052053c65381d7046a08c430981f1095a001c08c8489243e1c3438980830fba464c21040298286008e0f58ed90246008c0278187005203f47e1804f030e0214091802300520b5425f808904263eb4048908d02b618a4380826d1dde03fc1144029805201ec65690f91a9e032c6c840299b22034c656807d01a2032c6978fdb1a9d008e0c380ad004601fc6c880d31959008e00480230866021405680290016061c03d8cad03ba078c95e80431b1636546978d8f0aee3d3c87b40ad807e01149d84085830e13046c68085008a00fc0e840858246013c26081871b1a005c8048db5254602b405a80850bd102d60048373004502b603d88c0809f00243188003009d025e44181ae801303cc04b812303f21b6c3698119001209a41094085821a05aa031c4ad010a028c03180d3024e126434f80ed1b95018e042812300c602b4253807a815b02b4042807900ce12743418480815b0c6c3c980850246432405180ad1f86040a056d0c900c6021403c8067094e14fc224844700e202b41444063810a01e418d80a300c60a5c9c282d1016a04ac04d8121050e048c1fa9230816f01c47c14063863602dc86480a301b6018c7ba807500f2074c03d40db810a048a05bc085024643247a9808500ce026405b86830522031c1c4807a818f48e424540b780f206b4056c49d262201ea042c07b048e02b403d91292272011403c806701460f5406d808509560b4c0818fc3194d0216093869f0eb6031c04280b700e2006a063c0c71aa1036e89c807b015a028c093809b095644a402280db020601e488e8ca706864b3a06dc0ad0d3e3eac000932b0ab6090c45840ad96c60b3403d8079227244a40518099194e02dc3dc80710f4d026e03c8137026a04f2033c31b00121abc1ac834100ce07e4318800680cf3d140048f5707da028c18d835906860d04195835b20ba140c35e919b0b1a026c30180668137002429d40678c560b0c07181510922437c8258faf0a0a146c3cb8067016620b430c40678eb6374a004c00900ce028c367821f0c1e06ea033c6cf0d9a09c2004c0a301761b3c36682db0146002410f81bb00ce028c124826b0625019e39e933f1741002636786cd014618ac16d849f001235b2031d0c90f263f9a025c2fb05ad011e28c8336805b371c2308eb2803b4cec82b401386ae35ba007c067001d000e00982d10136000c00e81bf00a204e48d580ad056a07ec08d81152702009c2a1802c8007036c009809b008e048c051821300064b54031804b097d018e2ef926506ee08f403184d707ca30e446a862e809705d4049804a81b7045c009409b8a12004a04bc7ab05ed011e023817500260b441a8835a808f004c168823f01e23b9400e81bf046a47e41ad4013801a03cc001809b02460464023821310b2004c122824102ea03ac0784047808e03c4120809a808f026c09181190606130400181bf0692107c3098233235648fc18840378cae0a62001c003006e03ca001c1230146040400191cf0d3a011a01bc0db012e00dc35791cf0325036e01b8ee1239e1abc36b869d0899025e0518022806f008c1a482a68047048c08c809b01b60574091809701d2008c08091cf0bd212540234023812e008c01b80128047057409180970d5e1494208833310b22f3c109874b1dea090420b8023048a082a0aec631000e05740ce8631000e057406d84eb0cda05c20cec42116ee10720aec631000e1abc091832e812f048c102819d0c621abc00380890426000c04b816b0372057427680da83730db4380409786be10641d8809726ce14643808eef0d0e1b8c16f419d833a0ec404b82050c0600840dd419d840a130430181bb0232124c181834f0e923bbc0b5922b0019064e24e84af0d3a0b6201dc03b214d)) (q (ReplayFast.packedGroup 6 0x151c852844f005a00ee1bb8f3c805b03cc00685df229202243248060801b002407985e9018e00340ec805d007617542ef8055071600b41378202807740fc01d405d898a133c227855908a100ee079820a801b03cc2f48009001a1314267803b037640fc22784d124ca410c044403b81720ddc03d80fa801b03cc06385d50bbe0b141c582028013031c079812705520a94158800d0076002407980f1018e174c9b8403b81e616cc0f84009801a031c07985d30012022401d8060801b03cc02e800d06ee04ba02ec0eb00b9003607980c7098a133c22881db001901a611a8ff700c3071c176815f1ad9017e05b807107863f6c1fc404b88620202013c07f00fa009a021cad114ba0ba4553402f880636f422f8e2c80331ff410b400b8016006400b802f03760a8a017c06b1e1a4384328401985c2005e017800b00861eb404090f900d200640f1804b002e017a025c00b0032078c02190f901021eb4815819300960644061405f80be391c6d28e571afe3ac40308eae80bf017c0e18d831b4e397c7638dd900c303e483a405f9da6361c7318e4b1b5e136c2d690fc8033002c021808100d200bc00c8119030a079a00cc0170016010c040806921f21eb40178dc301ae022481081250222006402a8da4803304c47378e7f036a394200bc05302ea0064005804301021eb400b9077009705ec0f781fe8033002c02187ad010240c40c98018805f002c021910d0232077401787ad0102111c00cc019002d00be00581e10f5a370c02f8dc302aa070c6d281311cdd0066100817a801702946e1800b0b8a01bc00c804b1a2607f467c85c500de00bc258845b08f234a47bc8f8119c640ac12e8d268097370c103819f1d2a4034764804b05e23b1a025c19f005e12c422d8f7904ba397a017c1190715006600585c500de02946e185510032081c0cf8e95216a06e200cc5c500de16f42e085b9000a344c5af8d2519c634a40fe863719f200646938573039900662a8855d088a472c33f84b100c206b41f4910a8017006468f802f0032347c052807316be344c002804b05f6341400581bd08de03cc1f8888c809702940298120805f344c2d785b31a4a100c6824019814a080475f801920620fba005c00b0f3606f40798119023a088c2474019814a012c8068ec9220204647bc8e5f1f123a540178dc3026a0fbc00c830f0f721c940ef82630e32149c6ec412186160212052c1c1014a04840cd8ebf03e6347a0cdc1a30336344a090c1c1014a0bac68d40a5a20203cc090400b9f1244040058119279d011602293f5014900f67db85a5007a428a118cabd0f3908a6085899283b701d47f640178f2e1c741ea80170bfe4cea092c5e9024a0f520dec0550f6d06d607c9032834f0e040da8649037a069c0e340a183b626dc40a82530142260c4c6814112e20b7477486c722fa210c4184223a7b215b210fc0ab0f9101b618b812b024601b4953421d9c5238b431b8e1a843312545884217962a30fc4ae41fb8daa02120cbc235068e08cc17a81fb1e46065a109c2ff1ed10176351805c841b17d44c9420b803617a2016c02d1d5902a64d380a9136d00ce01981bb0515082605e8b38840b4284043420386ae0a7a0ffcead03863b320b2c0e30dfd00c60b2803f0b4a43e401841f9925e024c4f241f180ee3da403a82c083d732e40648d5483b70cc43e6416f82de13648388af682df47a40b7895e825f32dc04f4013817e004a094c7eb025100de1848333083e145430d834f0c3a139447e88150e96175c3818ef5006d017609781da806700cc02e41e58d3e16dc34d8661056d07362ce85c91f8a0062097c12f039a067c70741db9c160bbc70e41d5818e324a0adc8a31b85000e0ad815d00050126024804d2145074612a8f1b232a4b1a0d0c79712a5030666080ed01d6331401981fd2202332204ac0ed01d62cfc6628095038603044028cc2825f33240e18cc280df04bc0e8806f039a347a097cebf1d4e0754689406f83860742019c32503fe069c661402b8056332c0e68e1e8057384401583231c3d00ae01981db00de380c0f28f791cc22fdc0f586a3201a373c71d80190e4a1c640f880f308da03b409783f1221a36b46a68e49216a00ac2b7855103423e0413187b883e307ac3518dcf03a6111c0978dac83d73b2c0f98eba83cb380c8808f890016040c9e741db990e31442c4848281f31d4426d406f806633d468e80530b6616248808f89052603cc0058cab06fe03b4685806f078a0792019c1db19ea00cc68b819b1a1500ce0f580ed221a335c2bb847b197611e471d846d01e6116c5ab8bf707e2328c7bc803319c2006439287190342098c12e8d23205603e20f5cd0b100a32ac84a81e5880e34820edc19f1c3d074e1c6838b0aa2097a0a8c15107e2414a0e8ceaf033e34120e7caf71172264a0e5c307086907060e581cf1a0a070468941cf83e6073c75341cb9d72346c0e68eac837b38146fd840b1ac106ee2d98072837301e41f7819f0a0106de48a8a5d09d2290a0d9c64b1e7906461ea85e90f2e063424b412983220e140e5408b846a03cc094404f809e37fc70681a71c35000e0458002835b3d64001400f801e000a0cec2170005064e0db8002831b0efc0014189853a000a03bc0770005061e123800282cb0594001417f967a000a0bad185000505c61b4800282d7) (ReplayFast.packedGroup 6 0x4afc0d780e3002e002c0fb83431441005e00382d31551004600880068027001c1c38319001a02ac20d80f303424e1c38886f500263d4c03188948027001c079829b00230d04168800a801b031c4db400b86aa001a004ceef0e921c343c282591541001e00480ab01e617a4004810d0022482c38987dd00160cfc00380c71aa2049c009850523561b2400640138016004c0038d5f01e617a4004810d1aa200bc00b802c805f359410080f3018e329c89b8d4f013a04fc0788d66805b27bc00dc241138d005e06382450a0d004e0098011001203cc2f48113017a2b32009c011001203cc2f48549000e03cc0638689002601dc15e888f04b60ae41a3810e8027004c05580088027002c0098d63001603cc2f4845d1acd004e009800b818e02ec016822d01e63fdc00b85d3000e17a4005875b1b8603c400d402d802e001c07980c70ba60af401680bb014e0024008833f0bd2482c77787130e921f747d9914109b209145e789e5255629b2016c0a7002200240799141229618542ad40178d12029c0089141001100460088af6802703c46b94011802e001c004801301e617a49f7801105962aa438687030c02046c2858b3901c64afc2fc895e80230044011c24114bd005e00480f30bd2043400380c7024e2bdc6218ad28027083c57b4011868e03cc063800b037e188c006854703ca416c02d85d30c520ad40708273226e177c8b78554801b06fc1a380f3018e467c15c85d30565002e07980c723561e0c2e98040801300240638993018e3b6433a4009818e264c00380f30bd2141447e824b1362002406d80a11369002606380f30152022400480eb00f608041158cc5196e09d2004c089018e03cc258809d0ce9001e06382c30012002c003899f001a23f44c984ed01ce216a006c0c7136e001e00384910016002416180f30bd200340868af712be313c58b400d800e03c424882c301e617a4713810d01a605ca003c0c70016022400880db0c620b0c00389b5132600dc4db4007818e002c044801101b6002400393a9058603cc2f4810d270e02ac77787130e921f740b782cf017e35bc2e98dbe800f003400885df0112036c009800901e6423c7b4875f00ea001a008c0130016002407980110b66078c10940118016004c006800901e600443af82130026031c00582c301e617a428285bd0002005c14d875b09b2072c0544017802616e400480f30bd20b3c011821d005a036400b8e20805b031c00985b90b7a01dc0cb4023818e002c00482c301e617a410c82211361004603b80f3018e02c4265908f0022000402b855b032e086a009c013018e03cc011802b8ba6329a011c013013e00342ef80228027031c0058089001a002416180f30bd2141401580db00fe004c00d869f0a8e3d7416781a90f92087c3fd827b0049004e04480db01e6031c26884c5099e049c2e982b1059e018400986830c462f1412b827f0fc500ae063800b01e6008c02d81270ba6043c5e2827f1f59008e00480f30bd2006c62b901b01e617a400b802f1c19005e20d8218801b03cc00484b1018e17a4044800d009e021c9ec93cf0b12050c02d81b3003500360798016801703cc004800b0962003400bc1d30305003607984b1001a02e404f8049279d002e00b81690012005c00585df004600ac32380f300c201a403b808b059e004a015c0170112002400585df0046194401585e71c3100ae07980770f82430c88b81e9049e0a043dc4023818e13147e192ef1e0a0fcc99e40178016008c0048ed902ae3dec26886df01e6031c00b81270ba60aa41678fe721b60b9c11b842e802f002c011801701e23b640ab80f30efa1a6c7bd85e9018e370c71f80b301e2370c06384c500021d6c0ad81bf00be08ea011c01701e2002c00480f3018e41747fc82d5107646648e58fc31ef6416c9bc8ed9085d005e00580f3022a3d141f984cd23ee183c00b8047085d005e03b81151e8a031c2d98023046a10ba005c00b018e03cc09382cf0012002c00b84c501e6031c02d8127055a13447f3881307ee022499683cf07a207a200bc0090016005c07980c7024e0ac42e984d1099e03c408a82cf0d06095c214812900271a0c0638012802f4b9441d400b801203cc2f484d1098a0fdc1fe83790132002c07880170daa466c972879f0f720b1c8e58f690035005e07880db001203cc2f480c7098a001c246807d08fe1a0c05f81a8800f0b0c07985e9002e04346dd849500722c5c0038b14802f04cc8a880c7133e12546dd8e2f0eb60b3c3e4400b9eae131426883f701120f4400480f30bd2031c6e1824f021a45443ad82cf0f92390a004c4d1002e499400b80090056002c07980c7099e00b42e991371ed60f1c044864700c100b6004802b002e01f400581d701e617a4063808901b6191c016801b00c21a7c1558ef3017500b607984c5099e1d7c0ce8f69089e157414285fc8057005c26284cf0016134404482110229005e004800b01e600360f182048017002407980c701e203ac139800a8013002400680f101d6002a006c00d001202c41bb809f00ee03cc2f480c7100a07bc6b3835705fa1d6c0f58dc8801b002407985e9001a2d6c00d80f3001a2d6c05c80090bd21a7c2d88295055e077c34d8655005a177c02a80170c96192401582011bb23a8c72a857d063d00b62c4803a801b03cc26284cf001a))) (q (q (ReplayFast.packedGroup 6 0x141a00bc01500ca00d48e7807b0156080466288771ac90056001801112720054008800300162bd200ac00700a2000c008801501be000400180111562005400c92bf0e023ba400580030022005c12a82cf158605042f6804507f613844458fd280334afc380800b0002000c0088ab1002e0954167850b24ee19948b7828f05c606ac57b89ef0576024c4c9815d1a5d005e08084dd0d061fec6cc4015800e1244277800b0002000c0088ab101fa03b403d83d5002a29ec0d880e526d21bec3868145002e073a00ac00701da03f400a4011800e004200bc10703a9005600c800704aa0b3c07e813701da002c1ea81c905c607441154003800e000c07e807b026e03b400583d5000a0054115875f2202201404a816c802b001c00180fd00f604dc07680188027001c07e813701da001400c80070882111c0a840038006014c009800b002a1a0c8e780bf006a080471140158026000c8e78255059e005400b88fd00ca0c8486e80f5006a001400e87a0802f004c12a82cf0006005400b80650642437407a8035000a006c011801d84aa0b3c0df810910123fba00dc013002a005c12a82cf069a482476c82450059005e12a82cf12be48240144003802a004c00583d5002e006c001895f11fa009c120892306c22452001c0070036005c00583d50026019404184b1003a009c55481790482000a013c5250ccd00761908b890132004c16790dd01de177c032802708fe07140f6401b800e004c00b800b07aa00541a6895d16722c544da8065021a112c0418aa709620b3c19090dd06c24a2c2ef8245171203bc01686130329005e00a80130016005c4ae8189048a285a00bc00b0026005400d81d5020e0f5400e89470312005a00ecb7708aa1a2400e89230c4e00a61208914803b06240b881788037257c59c8b1702e21494554401980160f54258822b0796030200ac00702b2004c0058015003603f400e801905e61aac62e83c90bda090463381b6803b2ce458b8141272e2aa200dc007002a004c005800500322ce403d84ef02822aa429282cb162e06c424881368033004c00c814104822164001ca1f0fbe181c11280031305006600c8333002600040058b6b154e0b3c12080428033004c00584ef0c0e089400189b504821f7c52e4015802a180412280130016285c42c89d900360954167800b0c4e0d847e9897120ca473c11583d4802b180400380fd002a005e12289fe802b0ccc2ef80130016039c27692df0fca09041228b6b0e020b0c50b89c713b249dc0df86870cca10b40b5897080270004009892f031e001c00a80fd0002002c55c80e704822b445149397158607d43ae8a6c802b001c03d834d00160804662801507aa047c13c8db916da1d6a00ac00700f60d34009801704023314081801d1b22014c3038225010a012c87c8fb7002a01ac2618d651b72382c09881a71be20d5c8868edf05a9005e00980170402004c00081f91a6d005e03d849704023312009c0011db2063a000c0070002004605a813c801b3664117852c8003002c0008af515ee003449c86bf062a17a40818add01be4b7438087051dd21bf402980070672020c01a849100f6052c28a86c4801b000457b800b15ea01940068a7b23d62b7497d85e9006a01ec1008cc5007a00c41148db8801b0a843de85e902062b72000c00705920004081832d052a002c0068065010600d4248807b00222c5c58a83090dfe0a0c071899f21ba00c416a8cbe8023001c03d806501061244164832d0016033c76c8011154e285c86e830502c90046164832d019e0c2427586ff0c7a038c86e80ae801b00040c38053000e01ec00593a505920004081832d052a020c248936300321d2c008800d128e091442c89ff0a7a2a3a006c0070106124403d82c900164e949b1874d0dfa05240858107065a0004081829500321f943de88fd12462db4006890080232c5c3f2895e8003001c14a800b07aa1a7c35f827700020c24164811100220a6c3d9824509de2c5c50c813701fa124411388510df614f45544011800e002c1ea829502220b2413b86bf00ca020c2488bd30e9a1bf4113814701fa038c58b90dd0c7e2aa2006c00725a60602005c0ff000f001c006834101e6002c2a9400d801a03cc00583d5000e1d1c2ad8249031a2812006c0f30f6e002e0798007018e002c05a800d024e00446e1400d8016058c003400b818e0034086800b01e226c420d8e26801703cc009800120360034086800b018e26c420d8bc08027003408680c708c2386c20d89b08023031c3ad400d81e6031c0068127020a106c6dc400d81e6031c00685d3194e001c07980c70ba644dc08b90c9049a3eb2006c00d1b7232cc06380d1019634c498c8d50801b0034008800705a2026a008c07901e6031c015400d81e6001c03d806300f2031c07880eb183e0404006813b022e0b441b5824d0ba60312006c0f3018e36446c480c90ba6353a005c00b166e002c006800701e6031c0b181270eb636e406580d301a2354465993191a61003600380f307aa4b54591400b81e6001c0058387063200443a3400b801a0e1c00b93870e221bd4003800d070e0c64009801700224e1c38687030016063401480cd1729005e00380f3002d002e0098387001a02ac20d800701e6090c06a80910016005e0c683d48017001c18c93870e1a1c0c008818d0052) (ReplayFast.packedGroup 4 0x36646c8841b0299002e0bf8005239e0f541a280148007001c8048101007e013407e8002800b05fc09580a3001a0014005400d800e03f4007820100f63312005c00102021a0c00585231b3200940a6830d001a4b749cb870116724b2c568400d962a2ae404b8b1680171a0c0808923154e29b405784ef00190016005812d000a0b4c0c3806c8017001c09183450256014c877922725f24894046800a8027001c000805303f500460088ed90856004476c80bd070d00460088013041226d2009c01311fa02f44af40138ea625c405e8a1880230044106841b0032185400980a7002e0d5a009c001002635b400b862a8033106c009824314be005e0479082802700045f58fc3017603dc8418167057e3cdc9ab4011869a0024003800100ca07ea004c00700020d349d280110012092c4ac8013159a0d248e781d50bd2041c287824114b2005402880fd09222c44132817710862a8200ac7d50455004e000824b12b200440008007065a0d3416484e30fca1d2c3a68b110dfa053c07e82270bd10026008824b000225644d89291001205f2008c00104962cd2005c00700a1000e0198001800e005400080fd00f6004a000c0030022000455880030022002c8e780171325002e001801115ba2bdc0058af5002a0f5431f8a7b02e20b3c12a89932412)) (q (ReplayFast.packedGroup 3 0x2cdc000937500421c3452c87031efa471c509400d8002000c4d880ab00122bcc005c0ad063a054c6b94009800200140018009049626c4948817d04821c4c193860f1e4a29643ee8665166e07d48c98613042a1e0c0cc81a5159a007c5504005800a092c00080051db205f2002c001000e0194001800515e626c4055806700c63d4c18d8b37012200843878a5904020d0c04180e906aa12441ea82c304610016001820d0006019c0084003800600140008007021e062c5b68139064e07d402c80dd06021002002c0130007001c00080a3025605fc0028ee10006002c07e8683001a2a84057841b1c45003600086830a46) (ReplayFast.packedGroup 1 0x3800300120004002899302c20042002c001001202f457b80ab000a000c00540058002000c008400180020024002800315e625644d8800d166a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28076 : (runProg 6 (evenMask 217) (s28076,get4 s28076 0) p28076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h39 h60 h64 h76 h80 h84 h88 h102 h103 h104 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4184,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z5493 u127 127),Z1095,Z1095⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6344 u16 16) u80 80),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2773,(R (R Z7447 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4506,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1347,Z5610,Z1347,Z1347⟩,⟨Z2233,Z6632,Z2233,Z2233⟩,⟨(R Z2994 u124 124),(R Z7732 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z508 u76 76),Z5088,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1500,(R (R Z5783 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6852,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3451⟩,⟨⟨(R Z773 u80 80),Z5242,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R Z7147 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4314,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1154 24),(R Z5520 u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u8 Z2050 8),Z6428,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2817,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u102 Z292 102),Z4576,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1383,(R (R Z5647 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u12 Z2257 12),(R Z6723 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7771 u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z558,Z5123,Z558,Z558⟩,⟨(R u93 Z1532 93),Z5858,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6874,Z2435,Z2435⟩,Z3496⟩,⟨⟨(R Z907 u20 20),(R Z5297 u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1824,Z6156,Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R Z7257 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4366 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5568,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2164,Z6534,Z2164,Z2164⟩,⟨(R u24 Z2856 24),(R (R Z7486 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4684 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1412,(R (R Z5695 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,(R Z7808 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5154 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1580 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2493 49),(R Z6963 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3591⟩,⟨⟨(R u84 Z968 84),Z5425,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1843,Z6256,Z1843,Z1843⟩,⟨(R u113 Z2617 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4446,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,(R Z5586 u127 127),Z1304,Z1304⟩,⟨Z2199,Z6578,Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z7618,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,(R (R Z4722 u60 60) u124 124),Z455,Z455⟩,⟨(R u29 Z1483 29),(R Z5737 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),Z6813,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3319⟩,⟨⟨Z714,(R Z5192 u127 127),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6036,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3649⟩,⟨⟨(R u84 Z1031 84),Z5448,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1870 u104 104),(R (R Z6312 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2675 u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(R (R Z3963 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4211,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1108 24),(R Z5498 u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u39 Z1990 39),Z6366,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u102 Z2777 102),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z227 65),Z4531,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,Z5632,Z1354,Z1354⟩,⟨Z2238,Z6660,Z2238,Z2238⟩,⟨Z2999,Z7738,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5099 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1504 29),Z5839,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6857 u104 104),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5252,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z6114,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩⟩,⟨⟨⟨Z35,Z4330,Z35,Z35⟩,⟨Z1186,(R (R Z5529 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u109 Z2115 109),Z6440,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2836 u103 103),(R (R Z7468 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z308 8),Z4583,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1392,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1392,Z1392⟩,⟨Z2273,Z6737,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7776,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),Z5127,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1536 93),(R Z5862 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6883 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3503⟩,⟨⟨(R u84 Z922 84),(R Z5302 u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1828,Z6184,Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z7275,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4384,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5573,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2178,Z6542,Z2178,Z2178⟩,⟨Z2871,Z7552,Z2871,Z2871⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4698 u60 60) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u12 Z1419 12),(R (R Z5699 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2315 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,(R (R Z7817 u64 64) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5176,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1591 93),Z5992,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),(R Z7011 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3614⟩,⟨⟨(R u84 Z972 84),Z5429,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1852,Z6268,Z1852,Z1852⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7370 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4458 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1323,Z5593,Z1323,Z1323⟩,⟨Z2212,Z6588,Z2212,Z2212⟩,⟨Z2953,(R Z7696 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4727 u60 60) u124 124) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1487 93),(R Z5742 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R Z6831 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3333⟩,⟨⟨(R Z721 u80 80),Z5212,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6052,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3707⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5458,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u102 Z1956 102),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2720 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4231,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,(R Z5502 u127 127),Z1140,Z1140⟩,⟨(R u39 Z2001 39),Z6392,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2782,(R (R Z7456 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨Z247,(R (R Z4542 u60 60) u124 124),Z247,Z247⟩,⟨Z1358,Z5636,Z1358,Z1358⟩,⟨Z2242,Z6680,Z2242,Z2242⟩,⟨Z3017,(R Z7743 u104 104),Z3017,Z3017⟩⟩,⟨⟨(R u12 Z522 12),Z5109,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1508 29),(R (R Z5847 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),(R Z6861 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,Z6130,Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4343,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1195 u88 88),Z5537,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),Z6500,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,(R (R Z7472 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z340,(R (R Z4662 u60 60) u124 124),Z340,Z340⟩,⟨Z1396,(R (R Z5660 u60 60) u124 124),Z1396,Z1396⟩,⟨(R (R Z2292 u76 76) u124 124),Z6757,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3180 u64 64),(R Z7795 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z5137 u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1556 29),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2473,(R (R Z6917 u16 16) u80 80),Z2473,Z2473⟩,Z3547⟩,⟨⟨Z927,(R (R Z5307 u60 60) u124 124),Z927,Z927⟩,⟨Z1832,(R Z6202 u104 104),Z1832,Z1832⟩,⟨(R u113 Z2603 113),Z7290,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3843⟩⟩,⟨⟨⟨Z87,(R (R Z4411 u60 60) u124 124),Z87,Z87⟩,⟨(R u29 Z1255 29),Z5577,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2184,Z6552,Z2184,Z2184⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7587 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4704,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u84 Z1444 84),(R (R Z5705 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2319 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3310,Z7833,Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5181,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1639,(R Z6000 u104 104),Z1639,Z1639⟩,⟨(R u113 Z2506 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩,⟨⟨(R u84 Z1017 84),Z5436,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1859,Z6284,Z1859,Z1859⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7387 u64 64),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4466 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1330,(R Z5597 u127 127),Z1330,Z1330⟩,⟨Z2219,(R Z6608 u104 104),Z2219,Z2219⟩,⟨Z2978,(R Z7706 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z492,Z5060,Z492,Z492⟩,⟨(R u93 Z1491 93),(R Z5746 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6841,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3375⟩,⟨⟨(R Z746 u16 16),(R (R Z5219 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1735 u38 38),(R Z6072 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2523 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3713⟩,⟨⟨Z1042,Z5462,Z1042,Z1042⟩,⟨(R u102 Z1968 102),(R (R Z6324 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2749,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2749,Z2749⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4243 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5507 u60 60) u124 124) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6416,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u39 Z2797 39),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4551 u127 127),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1369,(R Z5642 u127 127),Z1369,Z1369⟩,⟨(R u12 Z2249 12),Z6704,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3045,Z7750,Z3045,Z3045⟩⟩,⟨⟨Z554,Z5116,Z554,Z554⟩,⟨(R u93 Z1528 93),(R Z5852 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z6867,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3489⟩,⟨⟨Z883,Z5275,Z883,Z883⟩,⟨Z1820,(R Z6138 u104 104),Z1820,Z1820⟩,⟨Z2575,(R (R Z7199 u16 16) u80 80),Z2575,Z2575⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4358 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1199 u88 88),Z5547,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2158,Z6520,Z2158,Z2158⟩,⟨(R u24 Z2847 24),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4668,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1408,(R (R Z5690 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6772,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,(R (R Z7802 u64 64) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z5145 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1566 29),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6939 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3566⟩,⟨⟨(R Z959 u20 20),(R Z5312 u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1836,(R (R Z6235 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2613 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4422,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2188,(R Z6570 u104 104),Z2188,Z2188⟩,⟨(R u113 Z2921 113),(R Z7607 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4712 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1471 29),Z5732,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z6802,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3314 u127 127)⟩,⟨⟨Z671,(R (R Z5187 u60 60) u124 124),Z671,Z671⟩,⟨(R (R Z1656 u80 80) u88 88),Z6014,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R Z7067 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩,⟨⟨(R u84 Z1024 84),(R (R Z5440 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1866 u104 104),(R (R Z6300 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2666,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2666,Z2666⟩,Z3883⟩⟩,⟨⟨⟨Z141,Z4496,Z141,Z141⟩,⟨Z1343,Z5604,Z1343,Z1343⟩,⟨Z2223,(R Z6620 u104 104),Z2223,Z2223⟩,⟨Z2990,(R (R Z7711 u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z504,Z5067,Z504,Z504⟩,⟨(R u93 Z1496 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6847 u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3412⟩,⟨⟨Z767,(R (R Z5232 u60 60) u124 124),Z767,Z767⟩,⟨(R u102 Z1750 102),Z6088,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2527 49),Z7126,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3719⟩,⟨⟨(R u93 Z1077 93),(R Z5472 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6332 u16 16) u80 80),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2764,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2764,Z2764⟩,(R (R Z4178 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4188 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1096 24),Z5495,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u39 Z1983 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u102 Z2774 102),(R (R Z7448 u16 16) u80 80),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4510 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,Z5613,Z1348,Z1348⟩,⟨Z2235,Z6640,Z2235,Z2235⟩,⟨(R Z2995 u124 124),(R Z7733 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z5089,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1501 29),(R Z5785 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z6853,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3452⟩,⟨⟨(R Z774 u80 80),(R (R Z5244 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u39 Z1770 39),Z6108,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2532 49),(R (R Z7151 u64 64) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1155 24),Z5522,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2083,Z6432,Z2083,Z2083⟩,⟨Z2820,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4578 u60 60) u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1388,Z5648,Z1388,Z1388⟩,⟨(R u12 Z2260 12),Z6726,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3051 u127 127),(R Z7772 u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5124 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1533 93),(R Z5859 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2456 u64 64),Z6875,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3498⟩,⟨⟨Z908,Z5298,Z908,Z908⟩,⟨Z1825,Z6172,Z1825,Z1825⟩,⟨(R u49 Z2586 49),Z7258,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4368 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5569 u60 60) u124 124),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2171,Z6536,Z2171,Z2171⟩,⟨(R u24 Z2859 24),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4686,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1413,Z5696,Z1413,Z1413⟩,⟨(R u45 Z2312 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3232 u64 64),(R Z7809 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5173,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1581 93),Z5976,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2495 49),Z6983,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3593⟩,⟨⟨(R u84 Z969 84),Z5426,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1846,Z6260,Z1846,Z1846⟩,⟨Z2626,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2626,Z2626⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4450,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,Z5587,Z1307,Z1307⟩,⟨Z2209,Z6580,Z2209,Z2209⟩,⟨Z2942,(R Z7622 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z459,(R (R Z4723 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1484 93),Z5738,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R Z6817 u64 64),Z2329,Z2329⟩,Z3320⟩,⟨⟨(R Z718 u80 80),Z5208,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6042 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3656⟩,⟨⟨(R u84 Z1035 84),Z5449,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1871,(R (R Z6313 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4215,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1111 24),Z5499,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u39 Z1996 39),Z6368,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2778,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),Z4534,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,Z5633,Z1355,Z1355⟩,⟨Z2239,Z6664,Z2239,Z2239⟩,⟨Z3011,(R Z7740 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z518 12),(R Z5101 u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1505 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R Z6858 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5253,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),Z6116,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4331,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1190,(R Z5531 u127 127),Z1190,Z1190⟩,⟨(R u109 Z2116 109),Z6444,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7469 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z4586 u127 127),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1393,(R Z5652 u127 127),Z1393,Z1393⟩,⟨Z2279,Z6743,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7780,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z563 u76 76),Z5131,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1553,(R (R Z5863 u60 60) u124 124),Z1553,Z1553⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3505⟩,⟨⟨(R u84 Z923 84),(R (R Z5304 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1829,Z6192,Z1829,Z1829⟩,⟨(R u49 Z2590 49),(R Z7277 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4406,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5574 u60 60) u124 124),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2180,Z6544,Z2180,Z2180⟩,⟨Z2877,(R Z7556 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4699 u60 60) u124 124),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u12 Z1425 12),(R Z5701 u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2316 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3304,Z7818,Z3304,Z3304⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5177 u127 127),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1593 93),Z5994,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2500 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3615⟩,⟨⟨Z979,(R Z5430 u127 127),Z979,Z979⟩,⟨Z1853,Z6272,Z1853,Z1853⟩,⟨(R Z2651 u20 20),(R Z7375 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4459 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,Z5594,Z1327,Z1327⟩,⟨Z2214,Z6592,Z2214,Z2214⟩,⟨Z2964,(R Z7697 u104 104),Z2964,Z2964⟩⟩,⟨⟨Z478,(R (R (R Z4728 u60 60) u124 124) u127 127),Z478,Z478⟩,⟨(R u93 Z1488 93),Z5743,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),(R Z6838 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3335⟩,⟨⟨Z722,Z5215,Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6060,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3708⟩,⟨⟨(R u84 Z1039 84),Z5459,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u102 Z1957 102),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2731,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2731,Z2731⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4239,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1142 u88 88),(R (R Z5503 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2035 39),Z6408,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2787,(R (R Z7457 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4543 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1359,(R Z5637 u127 127),Z1359,Z1359⟩,⟨Z2243,Z6692,Z2243,Z2243⟩,⟨Z3018,(R Z7745 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z531,Z5110,Z531,Z531⟩,⟨(R u29 Z1509 29),(R Z5849 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5265 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),Z6132,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4350,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),Z5538,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,(R Z6504 u104 104),Z2136,Z2136⟩,⟨Z2841,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z343,(R (R Z4663 u60 60) u124 124),Z343,Z343⟩,⟨Z1400,Z5661,Z1400,Z1400⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6764 u16 16) u80 80),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3181 u64 64),(R Z7796 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u12 Z569 12),Z5141,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1557 29),(R Z5868 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2482 u104 104),(R (R Z6932 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3559⟩,⟨⟨Z934,(R Z5309 u127 127),Z934,Z934⟩,⟨Z1833,Z6212,Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3847⟩⟩,⟨⟨⟨Z88,(R (R Z4412 u60 60) u124 124),Z88,Z88⟩,⟨Z1278,(R (R Z5578 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2185,Z6556,Z2185,Z2185⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7589 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4706 u127 127),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u84 Z1450 84),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2320 109),Z6796,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7841 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5182 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1645,Z6004,Z1645,Z1645⟩,⟨(R u113 Z2507 113),Z7059,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩,⟨⟨(R u84 Z1018 84),Z5437,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1860,Z6288,Z1860,Z1860⟩,⟨Z2660,(R Z7394 u64 64),Z2660,Z2660⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4467 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1335,Z5601,Z1335,Z1335⟩,⟨Z2220,(R Z6612 u104 104),Z2220,Z2220⟩,⟨Z2979,(R Z7707 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z495,Z5062,Z495,Z495⟩,⟨(R u93 Z1492 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6842,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3393⟩,⟨⟨(R Z747 u16 16),(R Z5221 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1736,Z6074,Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3715⟩,⟨⟨(R u29 Z1044 29),(R Z5463 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1969 102),(R (R Z6326 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2755 u38 38),(R (R Z7437 u16 16) u80 80),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4244 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,(R Z5508 u127 127),Z1146,Z1146⟩,⟨(R u39 (R u8 Z2040 8) 39),(R Z6418 u104 104),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨(R u39 Z2801 39),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4552 u127 127),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1370,Z5643,Z1370,Z1370⟩,⟨(R u12 Z2251 12),(R Z6712 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7753 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z555,Z5117,Z555,Z555⟩,⟨(R u93 Z1529 93),Z5853,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R Z6868 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3491⟩,⟨⟨(R Z904 u20 20),(R Z5276 u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1821,(R Z6140 u104 104),Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4359 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,(R (R Z5548 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2159,Z6524,Z2159,Z2159⟩,⟨(R u24 Z2850 24),(R (R Z7481 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4680,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1409,(R Z5692 u127 127),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6774,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,(R Z7803 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u12 Z579 12),Z5146,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1567 29),Z5956,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6943 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3569⟩,⟨⟨(R Z960 u20 20),Z5420,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,(R (R Z6236 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4428,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),(R Z5583 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R Z6572 u104 104),Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R Z7608 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4714,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),Z5733,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6808,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z692 u16 16),(R Z5189 u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6016,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3641⟩,⟨⟨(R u84 Z1025 84),Z5441,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1867 u104 104),(R (R Z6308 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u84 Z2667 84),(R (R Z7404 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3884⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z4502 u60 60) u124 124),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1344,(R (R Z5605 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2224,(R Z6624 u104 104),Z2224,Z2224⟩,⟨Z2991,Z7721,Z2991,Z2991⟩⟩,⟨⟨Z505,Z5068,Z505,Z505⟩,⟨(R u93 Z1497 93),Z5775,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),(R Z6848 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3433⟩,⟨⟨Z768,(R Z5234 u127 127),Z768,Z768⟩,⟨(R u102 Z1751 102),Z6092,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2528 49),Z7138,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3722⟩,⟨⟨(R u93 Z1082 93),Z5488,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6336 u16 16) u80 80),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2768 102),(R (R Z7444 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4202,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1105,(R (R Z5496 u60 60) u124 124),Z1105,Z1105⟩,⟨(R u39 Z1984 39),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2775,(R (R Z7449 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),(R Z4511 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,(R (R Z5614 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2236,Z6648,Z2236,Z2236⟩,⟨(R Z2996 u124 124),Z7734,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),Z5091,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R Z6855 u64 64),Z2382,Z2382⟩,Z3454⟩,⟨⟨Z776,Z5245,Z776,Z776⟩,⟨Z1789,(R (R Z6110 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z7156,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1158 24),Z5526,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2084 45),Z6434,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4579 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1389,(R Z5649 u127 127),Z1389,Z1389⟩,⟨Z2269,(R Z6730 u64 64),Z2269,Z2269⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7773 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z560 u76 76),Z5125,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2457 u16 16),(R Z6880 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3500⟩,⟨⟨(R u84 Z920 84),Z5299,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1826,(R (R Z6173 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R Z7264 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4378,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5570,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2176,(R Z6538 u104 104),Z2176,Z2176⟩,⟨Z2867,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z357 8),(R Z4692 u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1414,(R Z5697 u127 127),Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3234 u64 64),(R Z7813 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5174,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1582 93),Z5980,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z6986,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3595⟩,⟨⟨(R u84 Z970 84),Z5427,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1847,(R Z6262 u104 104),Z1847,Z1847⟩,⟨Z2628,Z7323,Z2628,Z2628⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,Z5591,Z1321,Z1321⟩,⟨Z2210,Z6584,Z2210,Z2210⟩,⟨Z2946,Z7688,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4724 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1485 93),Z5739,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6829,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3328⟩,⟨⟨(R Z719 u80 80),Z5209,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6044 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3680⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5451 u60 60) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2708 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4216,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R (R Z5500 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u39 Z1998 39),Z6380,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u102 Z2779 102),(R (R Z7454 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z233 65),Z4536,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,Z5634,Z1356,Z1356⟩,⟨Z2240,Z6668,Z2240,Z2240⟩,⟨Z3012,(R Z7741 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z519 12),Z5104,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1506 29),(R (R Z5844 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R Z6859 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5255 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1813 u103 103),Z6118,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4332,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z5535,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z6448 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7470 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R Z4588 u127 127),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1394,Z5656,Z1394,Z1394⟩,⟨(R Z2290 u76 76),(R (R Z6749 u16 16) u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7781 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z564,Z5132,Z564,Z564⟩,⟨(R u29 Z1554 29),Z5864,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6900 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3506⟩,⟨⟨(R u84 Z924 84),Z5305,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1830,Z6196,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z7278,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4408,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5575,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2182,Z6546,Z2182,Z2182⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7580 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4700 u60 60) u124 124),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1440,(R (R Z5702 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2317 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3305,(R Z7822 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5179,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,Z5996,Z1606,Z1606⟩,⟨(R u49 Z2502 49),Z7022,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3616⟩,⟨⟨Z980,Z5431,Z980,Z980⟩,⟨Z1854,Z6276,Z1854,Z1854⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7376 u64 64) u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4460 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1328,(R (R Z5595 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2217,Z6596,Z2217,Z2217⟩,⟨Z2965,Z7703,Z2965,Z2965⟩⟩,⟨⟨Z484,(R Z4730 u127 127),Z484,Z484⟩,⟨(R u93 Z1489 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6839,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3337⟩,⟨⟨Z724,Z5216,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6064,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3710⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z5460,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u102 Z1960 102),(R (R Z6321 u16 16) u80 80),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2734,(R (R Z7434 u16 16) u80 80),Z2734,Z2734⟩,Z4163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4241 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),(R Z5505 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6412,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u39 Z2795 39),(R (R Z7458 u16 16) u80 80),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4544 u60 60) u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1360,Z5639,Z1360,Z1360⟩,⟨(R u12 Z2246 12),Z6696,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3023 u60 60),(R (R Z7747 u64 64) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z550,(R (R Z5112 u60 60) u124 124),Z550,Z550⟩,⟨(R u29 Z1510 29),(R (R Z5850 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6863,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5273,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z6134,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4354,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1197 u88 88),(R (R Z5539 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,Z6508,Z2150,Z2150⟩,⟨(R u24 Z2844 24),(R (R Z7475 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4664 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1406,(R (R Z5669 u60 60) u124 124),Z1406,Z1406⟩,⟨(R (R Z2294 u76 76) u124 124),Z6766,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3182 u64 64),(R Z7797 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u12 Z573 12),Z5142,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1564 29),(R (R Z5869 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6935 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3563⟩,⟨⟨(R Z957 u20 20),(R (R Z5310 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1834,Z6224,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4418 u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1281 93),Z5579,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2186,Z6560,Z2186,Z2186⟩,⟨Z2893,(R Z7597 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4710 u60 60) u124 124),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5711,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),Z6797,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5183,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6008,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z7061,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩,⟨⟨(R u84 Z1019 84),Z5438,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1864,(R (R Z6294 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u84 Z2661 84),(R (R Z7398 u16 16) u80 80),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4469,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1336,Z5602,Z1336,Z1336⟩,⟨Z2221,(R Z6614 u104 104),Z2221,Z2221⟩,⟨Z2982,(R Z7708 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z502,Z5063,Z502,Z502⟩,⟨(R u93 Z1493 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6843,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3395⟩,⟨⟨(R Z748 u16 16),Z5224,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1737 u38 38),Z6076,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2525 49),(R Z7099 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3716⟩,⟨⟨(R u93 Z1070 93),Z5469,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1970 102),(R (R Z6328 u16 16) u80 80),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2757 u38 38),(R (R Z7438 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4247,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),Z5516,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u8 Z2048 8),(R Z6420 u104 104),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u39 Z2804 39),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z290,Z4563,Z290,Z290⟩,⟨Z1376,(R (R Z5644 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2253,(R (R Z6716 u16 16) u80 80),Z2253,Z2253⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7769 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z556,Z5120,Z556,Z556⟩,⟨(R u93 Z1530 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2412 109),Z6869,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3493⟩,⟨⟨(R Z905 u20 20),Z5294,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1822,Z6148,Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4360 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1203 24),(R Z5550 u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2160,Z6528,Z2160,Z2160⟩,⟨Z2852,(R (R Z7484 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4682 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1410,Z5693,Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3207,(R Z7804 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u12 Z580 12),(R Z5147 u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1568 29),Z5960,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6944 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3575⟩,⟨⟨Z962,Z5421,Z962,Z962⟩,⟨Z1838,Z6244,Z1838,Z1838⟩,⟨(R u113 Z2615 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4431,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z6574,Z2197,Z2197⟩,⟨(R u113 Z2928 113),(R Z7609 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4715,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z6809,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R Z694 u16 16),(R (R Z5190 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6024,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3642⟩,⟨⟨(R u84 Z1029 84),(R Z5442 u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1868,(R (R Z6309 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u84 Z2670 84),(R (R Z7405 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3885⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4503 u60 60) u124 124),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1345,Z5606,Z1345,Z1345⟩,⟨Z2225,(R (R Z6628 u64 64) u104 104),Z2225,Z2225⟩,⟨Z2992,(R Z7722 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5070 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z6849,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3434⟩,⟨⟨(R Z771 u80 80),Z5236,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 Z1755 102),Z6102,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2529 49),Z7143,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3724⟩,⟨⟨(R u93 Z1083 93),Z5489,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6340 u16 16) u80 80),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2770 102),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u102 Z2770 102),(R u102 Z2770 102)⟩,(R (R Z4180 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4207,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1107 24),Z5497,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u39 Z1987 39),Z6360,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u102 Z2776 102),(R (R Z7451 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u65 Z226 65),Z4527,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1353,Z5615,Z1353,Z1353⟩,⟨Z2237,Z6656,Z2237,Z2237⟩,⟨(R Z2998 u124 124),Z7735,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z512,Z5096,Z512,Z512⟩,⟨(R u29 Z1503 29),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),(R Z6856 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3456⟩,⟨⟨Z830,(R Z5246 u127 127),Z830,Z830⟩,⟨Z1799,(R (R Z6112 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R Z7162 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4328,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z5527,Z1167,Z1167⟩,⟨(R u109 Z2110 109),Z6436,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2835 u127 127),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z300,(R (R Z4580 u60 60) u124 124),Z300,Z300⟩,⟨Z1391,(R (R Z5650 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2270,(R (R Z6733 u16 16) u80 80),Z2270,Z2270⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7775 u64 64) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z561 u76 76),(R Z5126 u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1535 93),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6882 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3501⟩,⟨⟨(R u84 Z921 84),(R (R Z5300 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1827,Z6180,Z1827,Z1827⟩,⟨(R u49 Z2588 49),(R (R Z7271 u64 64) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1216 24),(R Z5571 u127 127),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2177,(R Z6540 u104 104),Z2177,Z2177⟩,⟨Z2868,(R Z7538 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4694,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u12 Z1416 12),Z5698,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2314 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3235 u64 64),(R (R Z7816 u64 64) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5175 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1590 93),Z5988,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),(R Z7001 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3613⟩,⟨⟨(R u84 Z971 84),(R (R Z5428 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1848,(R Z6264 u104 104),Z1848,Z1848⟩,⟨(R Z2649 u60 60),(R Z7369 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4455,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1322,Z5592,Z1322,Z1322⟩,⟨Z2211,Z6586,Z2211,Z2211⟩,⟨Z2952,(R Z7689 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4726 u60 60) u124 124) u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1486 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6830,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3331⟩,⟨⟨(R Z720 u80 80),Z5211,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6048,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3684⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z5453 u127 127),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6316 u16 16) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2714 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4227,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,Z5501,Z1131,Z1131⟩,⟨(R u39 Z1999 39),Z6388,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u102 Z2780 102),(R (R Z7455 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z244,Z4538,Z244,Z244⟩,⟨Z1357,(R (R Z5635 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2241,Z6676,Z2241,Z2241⟩,⟨Z3016,(R Z7742 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z521 12),Z5108,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1507 29),(R Z5846 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6860 u104 104),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5261,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1814 u103 103),Z6120,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4342,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1194,Z5536,Z1194,Z1194⟩,⟨(R u109 Z2122 109),Z6496,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7471 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u39 Z320 39),Z4659,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1395,Z5658,Z1395,Z1395⟩,⟨(R (R Z2291 u76 76) u124 124),Z6755,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3158,(R Z7786 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5135 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1555 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,(R (R Z6902 u16 16) u80 80),Z2467,Z2467⟩,Z3545⟩,⟨⟨Z926,(R Z5306 u127 127),Z926,Z926⟩,⟨Z1831,Z6200,Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R Z7282 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4410 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,(R Z5576 u127 127),Z1254,Z1254⟩,⟨Z2183,Z6548,Z2183,Z2183⟩,⟨(R (R Z2890 u88 88) u104 104),Z7586,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u8 Z366 8),Z4702,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u84 Z1441 84),(R Z5704 u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2318 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3306,(R Z7831 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5180 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5998 u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩,⟨⟨Z988,Z5432,Z988,Z988⟩,⟨Z1858,Z6280,Z1858,Z1858⟩,⟨(R (R Z2653 u20 20) u60 60),Z7383,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4462,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1329,Z5596,Z1329,Z1329⟩,⟨Z2218,(R Z6604 u104 104),Z2218,Z2218⟩,⟨(R Z2970 u60 60),(R Z7704 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z491,(R Z4732 u127 127),Z491,Z491⟩,⟨(R u93 Z1490 93),Z5745,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),(R Z6840 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3339⟩,⟨⟨(R Z745 u16 16),Z5217,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1733 u38 38),(R Z6070 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2522,(R (R Z7079 u16 16) u80 80),Z2522,Z2522⟩,Z3712⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z5461 u60 60) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u102 Z1967 102),(R (R Z6322 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2743,(R (R Z7435 u16 16) u80 80),Z2743,Z2743⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4242 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),(R (R Z5506 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z2038 39),Z6414,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2796,(R (R Z7459 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z281,Z4548,Z281,Z281⟩,⟨Z1368,(R (R Z5640 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2247,(R Z6700 u64 64),Z2247,Z2247⟩,⟨Z3041,Z7748,Z3041,Z3041⟩⟩,⟨⟨Z551,Z5115,Z551,Z551⟩,⟨(R u93 Z1527 93),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6864,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5274 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,Z6136,Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4355,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1198 u88 88),(R Z5541 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,Z6512,Z2156,Z2156⟩,⟨Z2846,(R (R Z7477 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4666,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1407,Z5688,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6770,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3183,(R Z7799 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u12 Z574 12),Z5143,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1565 29),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2484 u80 80),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3564⟩,⟨⟨(R Z958 u20 20),(R (R (R Z5311 u60 60) u124 124) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1835,Z6228,Z1835,Z1835⟩,⟨(R u113 Z2612 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4420 u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1286 93),(R Z5580 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z6564,Z2187,Z2187⟩,⟨(R u49 Z2895 49),(R Z7604 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4711 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6801,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5184 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u88 88),Z6012,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2509 113),Z7066,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3633⟩,⟨⟨(R u84 Z1023 84),Z5439,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1865 u104 104),(R (R Z6296 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2664 84),(R (R Z7402 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4476,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1337,Z5603,Z1337,Z1337⟩,⟨Z2222,(R Z6616 u104 104),Z2222,Z2222⟩,⟨Z2989,(R Z7710 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z503,Z5066,Z503,Z503⟩,⟨(R u93 Z1495 93),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6845,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3399⟩,⟨⟨Z750,Z5231,Z750,Z750⟩,⟨(R u102 Z1749 102),Z6080,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2526 49),(R Z7120 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3718⟩,⟨⟨(R u93 Z1076 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6330 u16 16) u80 80),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2763 102),(R (R Z7442 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩,(R (R Z4177 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,(R (R Z5518 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u8 Z2049 8),Z6424,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u39 Z2807 39),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u102 Z291 102),Z4568,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1380,Z5645,Z1380,Z1380⟩,⟨(R u12 Z2255 12),Z6721,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7770 u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z557,Z5122,Z557,Z557⟩,⟨(R u93 Z1531 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R Z6873 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3495⟩,⟨⟨(R Z906 u20 20),(R (R Z5295 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1823,Z6154,Z1823,Z1823⟩,⟨(R u49 Z2578 49),Z7250,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4364,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5567,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2162,(R Z6532 u64 64),Z2162,Z2162⟩,⟨(R u24 Z2853 24),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4683 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1411,Z5694,Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3208,(R (R Z7807 u64 64) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u12 Z581 12),Z5150,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1569 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3589⟩,⟨⟨(R u84 Z967 84),Z5424,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1840,Z6252,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4442,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1299 93),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,Z6576,Z2198,Z2198⟩,⟨(R u113 Z2933 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4716,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1476 29),Z5736,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R Z6810 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3318⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5191 u60 60) u124 124) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6026 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3644⟩,⟨⟨(R u84 Z1030 84),Z5443,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1869 u104 104),(R (R Z6310 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2673 84),(R (R Z7409 u16 16) u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3886⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4504 u60 60) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1346,(R Z5607 u127 127),Z1346,Z1346⟩,⟨Z2230,Z6630,Z2230,Z2230⟩,⟨(R Z2993 u124 124),(R Z7731 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),Z5071,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6850,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3437⟩,⟨⟨(R Z772 u80 80),Z5241,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1762,Z6104,Z1762,Z1762⟩,⟨(R u49 Z2530 49),(R Z7144 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3733⟩,⟨⟨Z1091,(R (R Z5491 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u102 Z1975 102),(R (R Z6342 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2772 102),(R (R Z7446 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z4182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28076 ok28076)
