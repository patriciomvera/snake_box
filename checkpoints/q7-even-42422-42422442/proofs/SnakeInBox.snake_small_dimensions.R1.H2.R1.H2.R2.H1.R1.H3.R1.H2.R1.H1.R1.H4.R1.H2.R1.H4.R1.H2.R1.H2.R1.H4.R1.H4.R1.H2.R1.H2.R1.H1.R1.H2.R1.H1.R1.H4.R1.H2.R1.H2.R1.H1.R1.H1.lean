import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s33271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424531) (lf 6125057699778824273932) (lf 57349)) (node (lf 990878240020267148) (lf 954875276826345539) (lf 1108015266275442796) (lf 990878240020267148)) (node (lf 8389107741) (lf 1008893184392560670) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1008918474234003532) (lf 1810525) (lf 1810525))) (node (node (lf 40134926082057) (lf 3227975) (lf 1044942875622146068) (lf 40134926082057)) (node (lf 31338833174565) (lf 94568200896536) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 963882476215304232) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 1130534357884059662) (lf 1925315) (lf 1925315))) (node (node (lf 1171593) (lf 3441023) (lf 9076680879959936892964) (lf 1171593)) (node (lf 16308953267) (lf 6715326497336932417564) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 963865983540789294) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 1130537659237564472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985504407) (lf 963877533244899358) (lf 9076861034940148318264) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 7822338307344378200092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 7896125297933001785398) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913337) (lf 1130537662861443182) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1597579) (lf 3309861) (lf 1153040261258608652) (lf 1597579)) (node (lf 4362330141) (lf 963886874261880899) (lf 4362330141) (lf 4362330141)) (node (lf 4228243487) (lf 138549069316126) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 1135030259722092640) (lf 16980353237) (lf 16980353237))) (node (node (lf 2885804043) (lf 3539285) (lf 7231862349700968775702) (lf 2885804043)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 810742495222071340) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 1130511268676403222) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 10201096216) (lf 8781623046772594769956) (lf 12013723795)) (node (lf 101716973740197) (lf 963856087935942684) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 963865985285799982) (lf 16309215443) (lf 16309215443)) (node (lf 16040902830) (lf 140750642962500) (lf 16040902830) (lf 16040902830))) (node (node (lf 7896026205551489900678) (lf 94562496806956) (lf 1071984267817238596) (lf 7896026205551489900678)) (node (lf 3825639465) (lf 1008892085954936860) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 13690830912) (lf 5973401625) (lf 5973401625)) (node (lf 1711436585126035516) (lf 7969660047360073564168) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 8781388847497343172622) (lf 11074084997)) (node (lf 417827) (lf 7822122132363240767512) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 94565516541992) (lf 1728707) (lf 1728707)) (node (lf 6510338137) (lf 1062934733338279944) (lf 6510338137) (lf 6510338137))) (node (node (lf 10537246859) (lf 3539297) (lf 1044949472826228758) (lf 10537246859)) (node (lf 15906218125) (lf 918817891968090136) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443753096) (lf 7822320301741961707564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 140748495478820) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 810737553593761820) (lf 1044942876830105638) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 95667980976156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 1135006070465888308) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566549) (lf 1062963871671484496) (lf 8389566549) (lf 8389566549))) (node (node (lf 48929945329673) (lf 1135006073083625524) (lf 1062977068696698950) (lf 48929945329673)) (node (lf 499739) (lf 94568603549726) (lf 499739) (lf 499739)) (node (lf 123709622493337) (lf 117655261069376) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249042656) (lf 7969822176946659196936) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 7969669061156398088212) (lf 4764852231)) (node (lf 1026919682631049378) (lf 8264852997332330070040) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412634141899923931268) (lf 112155286831144) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 1130511268005314572) (lf 843877) (lf 843877))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 7231952429390097743908) (lf 7527046286980775231620)) (node (lf 11745419407) (lf 116558433779736) (lf 11745419407) (lf 11745419407)) (node (lf 100344237589254090412032012) (lf 9298122878036193493036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 1107976778201088038) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957683957892) (lf 774706001822973982) (lf 8781532985775163473976) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 8264961085922410414108) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 963869283820683316) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 138004683096174) (lf 2023543) (lf 2023543))) (node (node (lf 972861642219094152) (lf 10939662400) (lf 9076861048134287851600) (lf 972861642219094152)) (node (lf 1466539) (lf 7896017198347805163550) (lf 1466539) (lf 1466539)) (node (lf 12765570287955020955674) (lf 954873079682203720) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3547567) (lf 1044953869933281288) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 7674584201973245181964) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 14362001443) (lf 1108019664321953908) (lf 1302559)) (node (lf 12684992669) (lf 8265042151815214858270) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 123159664394326) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605869319544422404) (lf 3375437) (lf 8781541973183208931348) (lf 79791760605869319544422404)) (node (lf 1333096278779019300) (lf 774702706307989528) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 48933166964745) (lf 15033172008) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 127553751908372) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14026907785) (lf 734172511369134104) (lf 8707755005684329529380) (lf 14026907785)) (node (lf 31339638579237) (lf 86871887822876) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 7822320302841473335342) (lf 62128917192777) (lf 62128917192777)) (node (lf 1067481769849749676) (lf 1130517868833275972) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782161559) (lf 1134996726899245086) (lf 1153055657374416952) (lf 118209782161559)) (node (lf 31339772813353) (lf 9298077833243826683932) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571222) (lf 8265096208204882935862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206716105818168) (lf 140753864188020) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1153051256375050252) (lf 1089541)) (node (lf 6510092319) (lf 1135023667417153620) (lf 6510092319) (lf 6510092319)) (node (lf 12819292319) (lf 9298113863140357341214) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 738675560167014408) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624254603) (lf 3490135) (lf 1044925283570057238) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 8264952076524132401176) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906181) (lf 819749694476828716) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 140754333909014) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801122323) (lf 954870333587488792) (lf 1099005863434027044) (lf 46732801122323)) (node (lf 134702322573477) (lf 774704902110019612) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 819754092523339828) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171728) (lf 127556637646918) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13745439023113) (lf 95662008434734) (lf 8781713136357328388164) (lf 13745439023113)) (node (lf 4362543129) (lf 819741997224230942) (lf 4362543129) (lf 4362543129)) (node (lf 5973385289) (lf 112157702848576) (lf 5973385289) (lf 5973385289)) (node (lf 141304224653533) (lf 6789077433839769534472) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 8781478919489890746382) (lf 13221601413)) (node (lf 1466531) (lf 9297861658262689251352) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 1008901980485435432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600517712) (lf 1098953083653939208) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479093899) (lf 3309923) (lf 1062977065475473430) (lf 112710479093899)) (node (lf 25841409253391) (lf 1008889885857677336) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053954476615417994) (lf 9298059827641410191404) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 1130511269750145062) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525703317) (lf 900827138327379996) (lf 1044953871946547238) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 810733699129049116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 8265042163909842763828) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576213) (lf 1130538760359821392) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48932092846089) (lf 12215148598) (lf 9076861042636729712710) (lf 48932092846089)) (node (lf 417835) (lf 774706004842872862) (lf 417835) (lf 417835)) (node (lf 8265118743802991411352) (lf 138546787516480) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2105568) (lf 9076626821371245559816) (lf 2105568) (lf 2105568)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 7305649324896429572116) (lf 10134560903)) (node (lf 1368103) (lf 819738698689347608) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 123151745286184) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 843811) (lf 138004279689228) (lf 843811) (lf 843811))) (node (node (lf 1215988393071165446) (lf 3187075) (lf 1044936279626022948) (lf 1215988393071165446)) (node (lf 16040452239) (lf 138548666662936) (lf 16040452239) (lf 16040452239)) (node (lf 112713566560397) (lf 810743594733699118) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 891813891691561016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832447000599) (lf 89620801388574) (lf 8781587028970692018232) (lf 47832447000599)) (node (lf 105015777091735) (lf 10469507100) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 900819985864589366) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974903) (lf 138005219967094) (lf 974903) (lf 974903))) (node (node (lf 1269787) (lf 13423108168) (lf 1071984269159415896) (lf 1269787)) (node (lf 2056363) (lf 819741997895434270) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 9298122893429356281928) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 1062977064535949320) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 8781388846397831544844) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 15033720928) (lf 1153052362329145452) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 7896125284738862252062) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 138553498501216) (lf 8389369933) (lf 8389369933))) (node (node (lf 13490004103) (lf 3490125) (lf 8781623037976501747732) (lf 13490004103)) (node (lf 3154485291) (lf 7527055291976643887128) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 116555749425192) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 1071941933398343700) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 878288798956634136) (lf 7969930278730879074340) (lf 1204243)) (node (lf 64325255864357) (lf 711654510547943452) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 112161863598126) (lf 14027432137) (lf 14027432137)) (node (lf 7584211051) (lf 138004280148036) (lf 7584211051) (lf 7584211051))) (node (node (lf 100615985488007) (lf 10939269160) (lf 8781541999571487998020) (lf 100615985488007)) (node (lf 35737953558553) (lf 10469900316) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 1008906379606097974) (lf 1777753) (lf 1777753)) (node (lf 206715971371064) (lf 8781280757807751200776) (lf 206715971371064) (lf 206715971371064)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 6051207674188580175886) (lf 4630585349)) (node (lf 6510092313) (lf 5829873772398985314328) (lf 6510092313) (lf 6510092313)) (node (lf 1441187619047702584) (lf 1008893185466564638) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 1130504670667014152) (lf 6510338079) (lf 6510338079))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7969741119849947774998) (lf 7453250302387237781643)) (node (lf 11611234469) (lf 7379517368183718068248) (lf 11611234469) (lf 11611234469)) (node (lf 119311039013001) (lf 11543248940) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 936838892849070116) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801187861) (lf 1008913529116033048) (lf 9076861023945032040484) (lf 46732801187861)) (node (lf 134702859493557) (lf 7822194192156302082076) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972254741) (lf 9297978767246163886132) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 1130534361642156102) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825410071) (lf 819754099167117364) (lf 9076870048736472842308) (lf 3825410071)) (node (lf 12416630964) (lf 10603528222) (lf 12416630964) (lf 12416630964)) (node (lf 5973286937) (lf 15033172032) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345131196) (lf 1153003977105915912) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7231862348606289805445) (lf 3408183) (lf 1044953870335934478) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 6641539518842936737816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 954862082686615592) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 1107970729612066824) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13758472325) (lf 3375473) (lf 9076861016248450646038) (lf 13758472325)) (node (lf 11142328850567594852390) (lf 8265042148516679974936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710789) (lf 8265060173910305767468) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638249700) (lf 1130522264866586662) (lf 15638249700) (lf 15638249700))) (node (node (lf 99516339626117) (lf 954852741669879836) (lf 1108013062823002150) (lf 99516339626117)) (node (lf 65424767508519) (lf 7822230220953321111580) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 7822338320538517733428) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 1062968269717995608) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715094462601) (lf 1335360) (lf 8781623070961850581072) (lf 101715094462601)) (node (lf 1548467) (lf 95668115193886) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 918844282663174216) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 8781532959386884407304) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 7969822183543728963604) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 10200875032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 13422362664) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 140754333827084) (lf 1990885) (lf 1990885))) (node (node (lf 11745222795) (lf 3416479) (lf 1153022670682914852) (lf 11745222795)) (node (lf 1425580) (lf 963853890657894424) (lf 1425580) (lf 1425580)) (node (lf 130306960629957) (lf 819750793988456494) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 972878684984377400) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84022336846697872777953286) (lf 918821190502998046) (lf 9002983986652628320312) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 85769423683612) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 963870381587300406) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805995245751) (lf 1071986464089030764) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302683) (lf 963880284506996808) (lf 9003074076237361938520) (lf 1302683)) (node (lf 4362575917) (lf 7896026205547059920926) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 117661435084876) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 140753058725896) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 1044942875085275148) (lf 1335431)) (node (lf 999903581552459926) (lf 917571) (lf 1153055660998295662) (lf 999903581552459926)) (node (lf 532543) (lf 116558836432926) (lf 532543) (lf 532543)) (node (lf 15101305037) (lf 1008922872280514644) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187370117) (lf 3375445) (lf 9076861015148939018260) (lf 110511187370117)) (node (lf 11745452171) (lf 783709905562746904) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 1135030259721961512) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443580645) (lf 1130538756333289492) (lf 16443580645) (lf 16443580645))) (node (node (lf 82814444134824463330082835) (lf 83567380529176) (lf 9002947946860493013028) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337380) (lf 900805692213231644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 123156980039726) (lf 5839167571) (lf 5839167571)) (node (lf 16040935654) (lf 1130537660042870852) (lf 16040935654) (lf 16040935654))) (node (node (lf 6715326495144419672198) (lf 1597480) (lf 8707836088069808390212) (lf 6715326495144419672198)) (node (lf 35737953542185) (lf 9298113862040845713436) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348809) (lf 963880277192015936) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 6789068426640514777096) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 7305649321597894688782) (lf 4630683653)) (node (lf 1297089473536032792) (lf 702645109048705048) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 680003) (lf 900814488306286632) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 972862740790706184) (lf 15101321431) (lf 15101321431))) (node (node (lf 9887652997285959254020) (lf 3440993) (lf 1044942875756363798) (lf 9887652997285959254020)) (node (lf 11611185293) (lf 7896026202248525037592) (lf 11611185293) (lf 11611185293)) (node (lf 7969930299079227113608) (lf 94565516705836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 1062939682415673380) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321931657363) (lf 734173611149213724) (lf 1044936279760240678) (lf 86321931657363)) (node (lf 103915996881045) (lf 9297933718055750565916) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 954862082686713908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 140754334302278) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677893641) (lf 13087703092) (lf 1153035867104346182) (lf 1677893641)) (node (lf 12416614552) (lf 1134993975837786142) (lf 12416614552) (lf 12416614552)) (node (lf 123709622509769) (lf 1008922871206674496) (lf 123709622509769) (lf 123709622509769)) (node (lf 210014640652382) (lf 1153011673687425032) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 140753058775054) (lf 2617319431)) (node (lf 99517413499013) (lf 7526983234382605828120) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 918834384642424872) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942040) (lf 1130484879725854732) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 95118293049477) (lf 3539313) (lf 7674593222366639472676) (lf 95118293049477)) (node (lf 11745452199) (lf 7822338305145354944536) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140365) (lf 7896161321232462676012) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638233288) (lf 1130533259983028262) (lf 15638233288) (lf 15638233288))) (node (node (lf 6641530511650192507012) (lf 1008913529384468508) (lf 1153051258119880742) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 7379517370382741323804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 12080513076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980596) (lf 140754334449752) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 119307280490633) (lf 116561319460928) (lf 1099005866386817104) (lf 119307280490633)) (node (lf 1564851) (lf 9297942726354516951070) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 123158724870216) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 1153030365385375752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 9076626827968315326484) (lf 13356032135)) (node (lf 1035927981531652258) (lf 6715389545532692463640) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466154191170060422) (lf 109958679560232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 127553751859214) (lf 1990887) (lf 1990887))) (node (node (lf 783713206178758790) (lf 3539325) (lf 1044942876695887908) (lf 783713206178758790)) (node (lf 12282405043) (lf 711654505716105244) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 900815587818078254) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 1062950677531951160) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87421443301523) (lf 954852741804097566) (lf 1071984267011932216) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 8265042150715703230492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 109963377180726) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928128694) (lf 1108015258624950299) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1946329101) (lf 13691543628) (lf 1153052360986968152) (lf 1946329101)) (node (lf 4094074909) (lf 918821190502973470) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 8265096220299510841420) (lf 1728667) (lf 1728667)) (node (lf 3211535) (lf 9076870015751124008968) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 6789140486433576091660) (lf 90117)) (node (lf 990895282651873428) (lf 112163273179212) (lf 140753327947884) (lf 990895282651873428)) (node (lf 12685058221) (lf 86868935311390) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 9298167931624653324364) (lf 6510321749) (lf 6510321749))) (node (node (lf 9740061028098481635332) (lf 3260743) (lf 8781532965983954173972) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 7822194189957278826520) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 112157702848552) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 1130511268542185492) (lf 1925283) (lf 1925283))) (node (node (lf 14026924169) (lf 3473791) (lf 7674737337554715590692) (lf 14026924169)) (node (lf 16308920467) (lf 711654507326717980) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 1008901980485582894) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 1130538758749208632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171548823) (lf 1008895937332641822) (lf 1153051259327840312) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 7896125283639350624284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 117659958689846) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986683961) (lf 1130538762373087342) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1335443) (lf 3326245) (lf 1062977064804384780) (lf 1335443)) (node (lf 6509813789) (lf 963886881576763476) (lf 6509813789) (lf 6509813789)) (node (lf 516143) (lf 7896161313535881281566) (lf 516143) (lf 516143)) (node (lf 14832803997) (lf 1130480481410842632) (lf 14832803997) (lf 14832803997))) (node (node (lf 5033287691) (lf 3359063) (lf 7305649325995941199894) (lf 5033287691)) (node (lf 24741897609229) (lf 7527082313574408159256) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 7379508371979579588652) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 1130517865746268182) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 13087473688) (lf 9076770951952484466724) (lf 14161207443)) (node (lf 101716973740181) (lf 1008892084880736284) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 9298122879135705120814) (lf 14430134419) (lf 14430134419)) (node (lf 131407344877742) (lf 140754334285892) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551422750854) (lf 11544059948) (lf 1099005865581510724) (lf 7896026205551422750854)) (node (lf 3825639449) (lf 9298167905236374257692) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332425) (lf 954875276826345536) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088509751603462204) (lf 1044916486537379848) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 9002749776382260445198) (lf 13221568645)) (node (lf 1351843) (lf 7895909108658213191704) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 1135001672419213352) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 1130533257969762312) (lf 6510338129) (lf 6510338129))) (node (node (lf 11610988683) (lf 3162467) (lf 8781587010278994346006) (lf 11610988683)) (node (lf 130303739076749) (lf 10201071640) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 7896107278036934131756) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 140754334023716) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 89620667170844) (lf 8781532975879558823974) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 7822203199355556839452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 7527172400960118521908) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566517) (lf 1130533262801600592) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410057) (lf 1135014320561684532) (lf 1071984267951456326) (lf 3825410057)) (node (lf 516147) (lf 7822194193255813709854) (lf 516147) (lf 516147)) (node (lf 119311307448473) (lf 1135024762163740736) (lf 119311307448473) (lf 119311307448473)) (node (lf 2105596) (lf 1044936277746974728) (lf 2105596) (lf 2105596)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 1153003977911222292) (lf 4764917767)) (node (lf 1026915284114751620) (lf 711652311524687896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 524328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827459) (lf 1130512367516958732) (lf 827459) (lf 827459))) (node (node (lf 1171471) (lf 3449251) (lf 7305739405685070168100) (lf 1171471)) (node (lf 16040452263) (lf 117657945423896) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947084) (lf 1008900882047959084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1130538757541249062) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957885309060) (lf 810737553727979550) (lf 8781541992974418231352) (lf 7822230220957885309060)) (node (lf 101717107957911) (lf 9297978754052024352796) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1008905280094470196) (lf 48934106488855) (lf 48934106488855)) (node (lf 974963) (lf 134155989114996) (lf 974963) (lf 974963))) (node (node (lf 972878684850667668) (lf 7516741696) (lf 1153051260938453072) (lf 972878684850667668)) (node (lf 1466523) (lf 8264952079822667284510) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 9298113886230101524552) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 8707836055084459556872) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 7969732107153134878732) (lf 1106053)) (node (lf 2080563215) (lf 14362632278) (lf 140753864818804) (lf 2080563215)) (node (lf 16980091053) (lf 900806794409476126) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 14362214486) (lf 6241820749) (lf 6241820749))) (node (node (lf 9740205152083657170950) (lf 3391821) (lf 1044949472692011028) (lf 9740205152083657170950)) (node (lf 10920724715757726105608) (lf 9297933715856727310360) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933703852101) (lf 917544) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 138004279754772) (lf 1876069) (lf 1876069))) (node (node (lf 1712269) (lf 878287699444989976) (lf 8781541981979301953572) (lf 1712269)) (node (lf 29140480991253) (lf 7822131141761518780444) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513262256791060552) (lf 7896107279136445759534) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135037413930401964) (lf 972885277557686299) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 100615985488019) (lf 1134993975838007326) (lf 1153056756886061112) (lf 100615985488019)) (node (lf 31339772813337) (lf 116558702215196) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 8265105215404137693238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338862694456) (lf 140754334679156) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 872488965) (lf 3309863) (lf 1153052355886694412) (lf 872488965)) (node (lf 4362313753) (lf 1135024762163740739) (lf 4362313753) (lf 4362313753)) (node (lf 12819226783) (lf 8265105202209998159902) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 747682759421771784) (lf 1826911) (lf 1826911))) (node (node (lf 11476787339) (lf 3359067) (lf 8707601875600417259542) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 810731503327019032) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502109321) (lf 100067101294636) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 747687708499165220) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 963859940656201752) (lf 1108013062688784420) (lf 29139004497941)) (node (lf 134702322573461) (lf 7379472334386467536924) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972369477) (lf 100067638165556) (lf 48933972369477) (lf 48933972369477)) (node (lf 202317723713616) (lf 138004280164422) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 31337759301653) (lf 11678277678) (lf 9003074065242245660740) (lf 31337759301653)) (node (lf 3825541145) (lf 86865713889310) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 1135019264605519936) (lf 5973385241) (lf 5973385241)) (node (lf 141304224653501) (lf 7969669054559328321544) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074183301) (lf 3473717) (lf 1044942875219492878) (lf 11074183301)) (node (lf 1351717) (lf 711652306692849688) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 98960341893160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 1098963530357309448) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552835723) (lf 3244397) (lf 1071984264730230806) (lf 112711552835723)) (node (lf 61026049810471) (lf 83570400428056) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 112161729380396) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1130512369261789222) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190661) (lf 10940022812) (lf 1062977066549215270) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 7379508363183486566428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 900818889037381684) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576181) (lf 140754334384208) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122774184073) (lf 12214362166) (lf 1153051260267364422) (lf 84122774184073)) (node (lf 352283) (lf 9297933719155262193694) (lf 352283) (lf 352283)) (node (lf 1008925627905638552) (lf 112163608428616) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17249042656) (lf 1153022668803866632) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 7674584206371291693076) (lf 11208302727)) (node (lf 30239724216359) (lf 83567179005976) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 7516717096) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 106994141370981130044981282) (lf 1062934733606715404) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1215997189164187654) (lf 3219847) (lf 8707691955289546227748) (lf 1215997189164187654)) (node (lf 131403384938639) (lf 7896161310237346398232) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 98967723868206) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 1130512370469748792) (lf 1941613) (lf 1941613))) (node (node (lf 47830836371475) (lf 86865915412510) (lf 9002947957855609290808) (lf 47830836371475)) (node (lf 135802505339063) (lf 954848888547180572) (lf 135802505339063) (lf 135802505339063)) (node (lf 103366625961301253300994070) (lf 918834384642506806) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 17181769883) (lf 7986667575) (lf 7986667575))) (node (node (lf 237595) (lf 13422362691) (lf 1099005866923688024) (lf 237595)) (node (lf 9224227824150015983770) (lf 7527091324072197799966) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 1008916275210747976) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 1071984263790706696) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 9076536751577721241612) (lf 1597573)) (node (lf 105014031999119) (lf 15033172035) (lf 9076897092324469669996) (lf 105014031999119)) (node (lf 4362592311) (lf 8265060166213724373022) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 16912449648) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370119) (lf 3178833) (lf 1153040261795479572) (lf 110511187370119)) (node (lf 11745468587) (lf 95667712540696) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 1135023662652096552) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564517) (lf 1130534358286712852) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 810737553325326360) (lf 1044949473765752868) (lf 1543675923)) (node (lf 64325255864341) (lf 9297870667660967264284) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206733) (lf 8265060175009817395246) (lf 15101206733) (lf 15101206733)) (node (lf 7584211047) (lf 1062957274601717828) (lf 7584211047) (lf 7584211047))) (node (node (lf 118208171532423) (lf 112155286634531) (lf 1044949475913236548) (lf 118208171532423)) (node (lf 4362543159) (lf 138548935098396) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 918844280247222336) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 1044913188002447368) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 6125057700878335901710) (lf 1409392645)) (node (lf 1297071879068287000) (lf 702645107438092312) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 565315) (lf 9298167906335885885470) (lf 565315) (lf 565315)) (node (lf 778327) (lf 891797947497889800) (lf 778327) (lf 778327))) (node (node (lf 1155085) (lf 3318163) (lf 1044936278686498838) (lf 1155085)) (node (lf 11611234445) (lf 7527091320773662916632) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035209) (lf 954857684640202796) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798663) (lf 1130517866685792292) (lf 7986798663) (lf 7986798663))) (node (node (lf 83418980732527781374738436) (lf 1134996726496591896) (lf 1153051257985663012) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 7895981168451274506268) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 900818886352961588) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896947) (lf 1130537660177088582) (lf 7986896947) (lf 7986896947))) (node (node (lf 5972893719) (lf 98966985769012) (lf 1153052359644790852) (lf 5972893719)) (node (lf 101717040857240) (lf 954849988058611742) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622509781) (lf 917568) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345000124) (lf 7674584199774221926408) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1062977064938602510) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 6715326495137909162008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342661) (lf 1008905279020367912) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474265) (lf 1130538755527983112) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11611119757) (lf 3408241) (lf 1153052356557783062) (lf 11611119757)) (node (lf 11142328842320922066958) (lf 900803495874592792) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 51132727140421) (lf 117659287601196) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108541542600) (lf 127554490163238) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108525670533) (lf 954870333855924252) (lf 140753058971686) (lf 117108525670533)) (node (lf 65424633258023) (lf 7896017197248293535772) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406084) (lf 8265060178308352278580) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 1130533263338471512) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119307280507017) (lf 548928) (lf 1153040265822011472) (lf 119307280507017)) (node (lf 1548459) (lf 7822203200455068467230) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 9298077857433082495048) (lf 761939) (lf 761939)) (node (lf 3219847) (lf 1044943974328483848) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 1044936278552281108) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 963853888912687128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 954873077803057192) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876163) (lf 828747553117241358) (lf 1876163) (lf 1876163))) (node (node (lf 10671480967) (lf 3441021) (lf 7305793448880598712356) (lf 10671480967)) (node (lf 1466419) (lf 9298122867041077215256) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 7379517380278345973806) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 1130522266074546232) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84023517438318590189256710) (lf 10940039198) (lf 9076770962947600744504) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 1134992876326354972) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 1008906378532094006) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805189939383) (lf 1130534364192292972) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269907) (lf 1008916280780783688) (lf 9076861052532334362712) (lf 1269907)) (node (lf 4362575901) (lf 8264961087021922041886) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 123158993305676) (lf 1826971) (lf 1826971)) (node (lf 3260685) (lf 8781713103371979554824) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597575) (lf 3244321) (lf 1044943974596919308) (lf 1597575)) (node (lf 999903581552459918) (lf 16912769148) (lf 1153056760509939822) (lf 999903581552459918)) (node (lf 4228309039) (lf 117658348077086) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 1135023662652325972) (lf 16980386013) (lf 16980386013))) (node (node (lf 13490135177) (lf 3391829) (lf 1153052356423565332) (lf 13490135177)) (node (lf 15772016811) (lf 9297942723055982067736) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 138546787516456) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 140747891441684) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 107212584779800) (lf 9076734923155465437220) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 918820090991149084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 138550143057966) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 1107993268392067099) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7895918115861830975622) (lf 10939662376) (lf 8781623064364780814404) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 8265105201110486532124) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288983) (lf 1008916274136809536) (lf 6510288983) (lf 6510288983)) (node (lf 1711436585663037532) (lf 7231790284410349322248) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 4630814725) (lf 3522861) (lf 7674584203072756809742) (lf 4630814725)) (node (lf 303139) (lf 7379400274593406222360) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 918828887084204072) (lf 1614019) (lf 1614019)) (node (lf 15101321375) (lf 1130522262853320712) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887797112474035109892) (lf 3473761) (lf 8781532967083465801750) (lf 9887797112474035109892)) (node (lf 15906218149) (lf 8264961083723387158552) (lf 15906218149) (lf 15906218149)) (node (lf 8560226109437932765320) (lf 1135001672419377196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 1098968479434702884) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190675) (lf 878288799225069596) (lf 8781478932684030279718) (lf 99516071190675)) (node (lf 134702859460773) (lf 6715398554930970476572) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 963869282075672628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 1130522267685158992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410069) (lf 954862087988478004) (lf 1044953874094030918) (lf 3825410069)) (node (lf 516157) (lf 6641602572536254922782) (lf 516157) (lf 516157)) (node (lf 123709622509721) (lf 116555749425216) (lf 123709622509721) (lf 123709622509721)) (node (lf 210014640652350) (lf 1044926382142177288) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 9076861011850404134926) (lf 4764803079)) (node (lf 125906229502117) (lf 86871619387416) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 963870381587218472) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942032) (lf 738675560435449868) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479093893) (lf 3252619) (lf 7969741127546529169444) (lf 112710479093893)) (node (lf 11745452175) (lf 7896125281440327368728) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 8265096202707324796972) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 1130534359494672422) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 89620667564060) (lf 9076870032243798425638) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 100066027552796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 138550545711156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513849524) (lf 129757942603884) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 119309428007061) (lf 117653516083264) (lf 1108013065641574480) (lf 119309428007061)) (node (lf 1564843) (lf 810734798640676894) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 13422690376) (lf 778315) (lf 778315)) (node (lf 3416479) (lf 1044949471886704648) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 1153022669609173012) (lf 7305658333200028598407)) (node (lf 1035923583015338118) (lf 774702703086764056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 1135017065582231592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 138004279705614) (lf 1892547) (lf 1892547))) (node (node (lf 9597722761) (lf 3359103) (lf 8707745998485074772004) (lf 9597722761)) (node (lf 12148170899) (lf 6346391615862070296604) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 918829986595995694) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 1130533261190987832) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834835) (lf 954849988058832926) (lf 1099005864776204344) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 900805694897848348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 7896107283534492270646) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 1108015261108060268) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663780156267462668) (lf 13690830915) (lf 1153055659521900632) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 10603724830) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 954875278705459276) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 1153052355618258952) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 7231862344203410636812) (lf 155653)) (node (lf 990895282651873420) (lf 14227767363) (lf 1108016365787070574) (lf 990895282651873420)) (node (lf 12685058205) (lf 1134993975837982750) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 123159530176596) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205143286557491204) (lf 3293511) (lf 7674737328758622568468) (lf 9740205143286557491204)) (node (lf 31338833174537) (lf 7895981166252251250712) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852103) (lf 1135019264605519912) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 1130512368053829652) (lf 1990851) (lf 1990851))) (node (node (lf 1712271) (lf 3506559) (lf 7969885242734605287460) (lf 1712271)) (node (lf 8929043885775664726162) (lf 7379409283991684235292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 95665028333614) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135037413930598604) (lf 140754334187576) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 100615582834823) (lf 1008913529518686238) (lf 9076870042139403075640) (lf 100615582834823)) (node (lf 1515577) (lf 8265060165114212745244) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 123157516910646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852466233) (lf 140754334629998) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1597587) (lf 3162407) (lf 140753058758668) (lf 1597587)) (node (lf 4362330137) (lf 1008922877850550356) (lf 4362330137) (lf 4362330137)) (node (lf 516127) (lf 8265096195010743402526) (lf 516127) (lf 516127)) (node (lf 16980353229) (lf 1130484879457419272) (lf 16980353229) (lf 16980353229))) (node (node (lf 9597722763) (lf 3408215) (lf 7674584207470803320854) (lf 9597722763)) (node (lf 59926403915789) (lf 98966247473176) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 98967589650476) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 127553751924758) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 954852741401444376) (lf 1062977066414997540) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 85769423487004) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309182611) (lf 9298167915131978907694) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 1130517868967493702) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253401) (lf 11543273516) (lf 1108013064836268100) (lf 1253401)) (node (lf 35737953443865) (lf 1134992876326748188) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 963882476215304256) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719085) (lf 8781316786604770230280) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 9076536752677232869390) (lf 10000375941)) (node (lf 1368227) (lf 8264843990133075312664) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 95661806960680) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321753) (lf 1071941932593037320) (lf 6510321753) (lf 6510321753))) (node (node (lf 13758472331) (lf 3195235) (lf 1044953870872805398) (lf 13758472331)) (node (lf 8707709974640019669132) (lf 954846689523925016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 8265042159511796252716) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 828753601303609382) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657349) (lf 85766403784732) (lf 1044943976341749798) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 7895990175650529263644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 109963242962996) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 1130534362313244752) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893705) (lf 100066497396790) (lf 1108013064970485830) (lf 5972893705)) (node (lf 516139) (lf 7895981169550786134046) (lf 516139) (lf 516139)) (node (lf 123709622395033) (lf 123152819290176) (lf 123709622395033) (lf 123709622395033)) (node (lf 17249042656) (lf 8781478916191355863048) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 6125057704176870785044) (lf 4765048839)) (node (lf 1026919682161262724) (lf 9297870665461944008728) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 116553870213160) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827427) (lf 1130517865075179532) (lf 827427) (lf 827427))) (node (node (lf 25840603750411) (lf 3506553) (lf 7674674287159932289060) (lf 25840603750411)) (node (lf 12819226767) (lf 123155503644696) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939107644646129676) (lf 9298167914032467279916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 140748629696550) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 810734798842003486) (lf 9002902921859335503928) (lf 1237015)) (node (lf 135802102669491) (lf 900805692213428252) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 9298167918430513791028) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896983) (lf 138005085749364) (lf 7986896983) (lf 7986896983))) (node (node (lf 972878684850667656) (lf 138546787147840) (lf 1153052360450097232) (lf 972878684850667656)) (node (lf 2056371) (lf 810734801861902366) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 8265105225299742343240) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 8781623031379431981064) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1044925282898968588) (lf 1138821)) (node (lf 4228112399) (lf 14362001475) (lf 140753999036534) (lf 4228112399)) (node (lf 16980091037) (lf 112160789856286) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 138552827412566) (lf 8389369941) (lf 8389369941))) (node (node (lf 9740205152083657170948) (lf 3440973) (lf 8781587009179482718228) (lf 9740205152083657170948)) (node (lf 1333096278779019272) (lf 783709902341521432) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 44535120437257) (lf 16912449576) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 1062934734143586324) (lf 7852630117) (lf 7852630117))) (node (node (lf 1712265) (lf 734173610880778264) (lf 9002902910864219226148) (lf 1712265)) (node (lf 64324987412517) (lf 7895918118056491204636) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513271053890756680) (lf 900815590502498350) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1135037413527748780) (lf 1130522266879852612) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118208171532435) (lf 95668450738216) (lf 1044943978355015748) (lf 118208171532435)) (node (lf 3825655861) (lf 117658213859356) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 963870383332311094) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693418338862694456) (lf 140754334695542) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1153055654421626892) (lf 1409359877)) (node (lf 6509797401) (lf 1135024766928781398) (lf 6509797401) (lf 6509797401)) (node (lf 105015575691422) (lf 963857189192777758) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338135) (lf 1130494775062216712) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3391835) (lf 8781388851895389683734) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 9297969744653746339864) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 7896026213243641315372) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986864231) (lf 828752501791981604) (lf 7986864231) (lf 7986864231))) (node (node (lf 46731190542357) (lf 963853888912908312) (lf 140753058955300) (lf 46731190542357)) (node (lf 103916265447589) (lf 7527046286976412385308) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 7896026217641687826484) (lf 46734814781461) (lf 46734814781461)) (node (lf 202317723697232) (lf 1062958374113345606) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 48929945346069) (lf 11677491246) (lf 9076861041537218084932) (lf 48929945346069)) (node (lf 101717107974297) (lf 900806791724859422) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288969) (lf 14227767360) (lf 6510288969) (lf 6510288969)) (node (lf 139104664527037) (lf 1044917586049024008) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221666949) (lf 3522869) (lf 1044943974731137038) (lf 13221666949)) (node (lf 29140078370853) (lf 6346391613663047041048) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 900818886352863272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490649) (lf 1130537656016338952) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10537246853) (lf 3285391) (lf 1108013061749260310) (lf 10537246853)) (node (lf 34637770711055) (lf 1134990677303099416) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 7822338316140471222316) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 1130517866820010022) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235077) (lf 10469531676) (lf 1071984265803972646) (lf 117108257235077)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 9298059832039456702516) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706483601589) (lf 127557845606488) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101715094462613) (lf 963877534855512118) (lf 1153052359779008582) (lf 101715094462613)) (node (lf 11584834534455200006170) (lf 783713200876404766) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 977398781112287384) (lf 7822338331533634011208) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162371) (lf 1044942874816839688) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 7969732111551181389844) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 900803493189976088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 138546787123240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 1130533258238197772) (lf 1892581) (lf 1892581))) (node (node (lf 1215997190170861574) (lf 3375485) (lf 8781478931584518651940) (lf 1215997190170861574)) (node (lf 8781505959233624260750) (lf 954846691403137048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 7896017207143898185774) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930667) (lf 936849887965347896) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 47832446984211) (lf 107212987432990) (lf 1044953873154506808) (lf 47832446984211)) (node (lf 101717107859607) (lf 963856087936139292) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 12214337590) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 17181925608) (lf 7986896951) (lf 7986896951))) (node (node (lf 253979) (lf 13423370312) (lf 1108013066178445400) (lf 253979)) (node (lf 1548349) (lf 100066161770526) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 9298167929425630068808) (lf 1827027) (lf 1827027)) (node (lf 3178765) (lf 1099005861554978824) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1044936278015410188) (lf 1138823)) (node (lf 855771350710796430) (lf 15033983072) (lf 1153055660864077932) (lf 855771350710796430)) (node (lf 4362592303) (lf 918821192918990878) (lf 4362592303) (lf 4362592303)) (node (lf 8389369885) (lf 963886876006727764) (lf 8389369885) (lf 8389369885))) (node (node (lf 10268778629) (lf 3244369) (lf 1071984264596013076) (lf 10268778629)) (node (lf 11611234443) (lf 7822203197156533583896) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 1008923970718318632) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 1098963531162615828) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422740499) (lf 819744752580083736) (lf 8707800041680603316260) (lf 3422740499)) (node (lf 64324987297813) (lf 810733698323644444) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 116559910174766) (lf 15101206729) (lf 15101206729)) (node (lf 7584210991) (lf 1130533261996294212) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782210711) (lf 112163272884264) (lf 8781587035567761784900) (lf 118209782210711)) (node (lf 3825655849) (lf 8265096193911231774748) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 13422362688) (lf 5973401685) (lf 5973401685)) (node (lf 2056435) (lf 8781289765007005958152) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483134469) (lf 3440941) (lf 6789140487533087719438) (lf 2483134469)) (node (lf 1297089471254331416) (lf 6346382606463792283672) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 581699) (lf 1134993975838375966) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 1130512367248523272) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932939) (lf 3375457) (lf 8781478923887937257494) (lf 42333143932939)) (node (lf 15906218155) (lf 100065759117336) (lf 15906218155) (lf 15906218155)) (node (lf 128107668906121) (lf 963864884029161516) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 972867689868099620) (lf 7986798631) (lf 7986798631))) (node (node (lf 83418980840616371656237074) (lf 1134990677303123992) (lf 1153052357497307172) (lf 83418980840616371656237074)) (node (lf 134702591025317) (lf 8264916049926136627228) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 918833285130879028) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 1130538759688732742) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 98960543318068) (lf 1044949476047454278) (lf 31337759301641)) (node (lf 101717040857240) (lf 963857187447570462) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441764553) (lf 16912449600) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513899808129212) (lf 1044925282630533128) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 1071984264193359886) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 711652308303462424) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377215173) (lf 1135006070465789992) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345441489) (lf 140747891343368) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13758603405) (lf 3457393) (lf 7231871364596804927524) (lf 13758603405)) (node (lf 11142328850567594852366) (lf 9298059816646293913624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 123156845821996) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 138004279902246) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136348821) (lf 963877533110681628) (lf 8781713119864653971494) (lf 117110136348821)) (node (lf 65424633159703) (lf 810733702350274588) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 117659824472116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705544077493) (lf 1130534362850115672) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119309428007063) (lf 1597504) (lf 1062977069367787600) (lf 119309428007063)) (node (lf 1548443) (lf 8264925058224903012382) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 116561655005256) (lf 761931) (lf 761931)) (node (lf 3260675) (lf 8707754990291166740488) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 8781478922788425629716) (lf 11208417415)) (node (lf 100617059360903) (lf 1008889885857480728) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 963880277192015912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876131) (lf 1130511268139532302) (lf 1876131) (lf 1876131))) (node (node (lf 11745222791) (lf 3473789) (lf 7674728330355460833316) (lf 11745222791)) (node (lf 3691421747) (lf 1008889886931681304) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 100067235512366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 127555698122808) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546404981246148614) (lf 10603749406) (lf 1153040264211398712) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 7527172387765978988572) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 100063074844726) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259798) (lf 1099008061853302892) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1269899) (lf 1135017070347386952) (lf 1153051261475323992) (lf 1269899)) (node (lf 8389140541) (lf 9297978755151535980574) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 13691125836) (lf 1728715) (lf 1728715)) (node (lf 3326221) (lf 9076861008551869251592) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204363) (lf 3277089) (lf 1044949472155140108) (lf 1204363)) (node (lf 8191210140077751713934) (lf 16912449603) (lf 1153056760912593012) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 123155906297886) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 1008923971792142422) (lf 15101304989) (lf 15101304989))) (node (node (lf 900803497552822404) (lf 3424597) (lf 6125057705276382412822) (lf 900803497552822404)) (node (lf 15771984011) (lf 6715425574329711493144) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906183) (lf 95669054717996) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 140754333892628) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 900827138058944536) (lf 1153035864822644772) (lf 12013707411)) (node (lf 93091568007182266614972436) (lf 10469310492) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16309199059) (lf 8265096203806836424750) (lf 16309199059) (lf 16309199059)) (node (lf 131407344877742) (lf 1130538759554515012) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551489900690) (lf 13087146024) (lf 1153040265016705092) (lf 7896026205551489900690)) (node (lf 4362543157) (lf 963856089681149980) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348761) (lf 109958679560256) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436585663037500) (lf 7305577260705321746440) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 7969732108252646506510) (lf 9463472261)) (node (lf 319523) (lf 7526974227183351070744) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 963864884028997672) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 127553751810056) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887797121270128132100) (lf 3490145) (lf 1044943975268007958) (lf 9887797121270128132100)) (node (lf 12684992653) (lf 819738702581776408) (lf 12684992653) (lf 12684992653)) (node (lf 8560262138234951729288) (lf 7527172396562072010796) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 1107975676205760539) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108257235091) (lf 89620666974236) (lf 9076626837863919976486) (lf 117108257235091)) (node (lf 134702859460757) (lf 783712101364776988) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726246480931749908) (lf 1008905279020466228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 127557308735568) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 954870335466537012) (lf 8707836089169320017990) (lf 5972893717)) (node (lf 499763) (lf 774706001621647390) (lf 499763) (lf 499763)) (node (lf 119311441666201) (lf 1135023662652096576) (lf 119311441666201) (lf 119311441666201)) (node (lf 210014640521278) (lf 8781397851398063046664) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1543626759) (lf 3440955) (lf 6051207677487115059220) (lf 1543626759)) (node (lf 125906229436549) (lf 7822131139562495524888) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167502018) (lf 1008906378532012072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564909264) (lf 828747552983023628) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112711552835717) (lf 3375481) (lf 1044926384021225508) (lf 112711552835717)) (node (lf 16040452267) (lf 918817894384107544) (lf 16040452267) (lf 16040452267)) (node (lf 59928551661581) (lf 954857686519414828) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1098969578946330662) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309074) (lf 1135014318951071772) (lf 1153052357631524902) (lf 7822230220957885309074)) (node (lf 93696104703966975552176150) (lf 7822239228152575868956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 954862084565925940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1103514964915290292) (lf 138004548878444) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119309428007049) (lf 123156241842240) (lf 140753059315792) (lf 119309428007049)) (node (lf 1564827) (lf 7527082316872943042590) (lf 1564827) (lf 1564827)) (node (lf 778267) (lf 7896161336625625464904) (lf 778267) (lf 778267)) (node (lf 3449251) (lf 8781587002582412951560) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 3162439) (lf 7305793440084505690132) (lf 1122313)) (node (lf 1035927981061849222) (lf 7379472332187444281368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 13690830888) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 1062934733740933134) (lf 1892515) (lf 1892515))) (node (node (lf 1171597) (lf 3383707) (lf 8781532974780047196196) (lf 1171597)) (node (lf 16308936883) (lf 6420178592157042720796) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 11677466670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 1071957876786708536) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118207768879251) (lf 954870333990141982) (lf 1108013064030961720) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 9298059818845317169180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 8265042165009354391606) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805122822326) (lf 1130538762238869612) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 103914386137229) (lf 13691805772) (lf 1153056759033544792) (lf 103914386137229)) (node (lf 4094009373) (lf 954849988058808350) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 9298113888429124780108) (lf 1663131) (lf 1663131)) (node (lf 3260687) (lf 6051171644292049518604) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155659) (lf 3162391) (lf 7305649320498383061004) (lf 155659)) (node (lf 8117414155484147122316) (lf 14228676692) (lf 140753462165614) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 109961766567966) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 14227996756) (lf 8389402717) (lf 8389402717))) (node (node (lf 9740205152082650513412) (lf 3342663) (lf 1044943975133790228) (lf 9740205152082650513412)) (node (lf 31338833158153) (lf 8264916047727113371672) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 14362001448) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 1130517865612050452) (lf 1990819) (lf 1990819))) (node (node (lf 1155209) (lf 3539327) (lf 1044943976207532068) (lf 1155209)) (node (lf 1482805) (lf 7526983236581629083676) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 109962840309806) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135037413930598572) (lf 1130512371275055172) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118207768879239) (lf 89620801781790) (lf 1153052358839484472) (lf 118207768879239)) (node (lf 35737953558581) (lf 918820093407363100) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 12214730806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716105818200) (lf 1130538762775740532) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 9076861010750892507148) (lf 7158066364012550996100)) (node (lf 6509813785) (lf 1135023665269669972) (lf 6509813785) (lf 6509813785)) (node (lf 12819292335) (lf 954849989938020382) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 698140414741495816) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476770955) (lf 3424599) (lf 7969732112650693017622) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 7896017195049270280216) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455598217) (lf 9297969755648862617644) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 1062934734277804054) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 954846689523949592) (lf 1071984265669754916) (lf 1220629)) (node (lf 99517816152213) (lf 6715389547731715719196) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 1135002771931398190) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 202317723713644) (lf 1130522267014070342) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1677910037) (lf 95668450885678) (lf 140753059217476) (lf 1677910037)) (node (lf 4362543145) (lf 810734797835272222) (lf 4362543145) (lf 4362543145)) (node (lf 53332287332377) (lf 1008918473160097856) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224719037) (lf 1153002877594271752) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 8781397854696597929998) (lf 11074117765)) (node (lf 1400995) (lf 702645112269930520) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 11677319208) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510288977) (lf 1130534357481406472) (lf 6510288977) (lf 6510288977))) (node (node (lf 95118293049483) (lf 3260771) (lf 8781623039076013375510) (lf 95118293049483)) (node (lf 1433647) (lf 963853888912883736) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 900814490990870572) (lf 15772246155) (lf 15772246155)) (node (lf 16577781959) (lf 1130504672680280102) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339658901) (lf 107212853215260) (lf 8781587019075087368230) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 8264925057125391384604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 7822320306140008218676) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 1130537660848177232) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5973155865) (lf 100060054945846) (lf 140753059233862) (lf 5973155865)) (node (lf 516123) (lf 8264916051025648255006) (lf 516123) (lf 516123)) (node (lf 1008925627905638600) (lf 1135030259721961536) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17249042656) (lf 9002839845076273135624) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 7231862348601457147924) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 810731499300388888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 117653516058664) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 127553751842828) (lf 843843) (lf 843843))) (node (node (lf 9961448981879698046982) (lf 3539321) (lf 7969822192339821985828) (lf 9961448981879698046982)) (node (lf 16040583343) (lf 10201464856) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871749) (lf 1135001672419770412) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 140754334040102) (lf 15772246187) (lf 15772246187))) (node (node (lf 47830836387863) (lf 878300893987373086) (lf 1044949475107930168) (lf 47830836387863)) (node (lf 105015777091751) (lf 918820090991345692) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 1135006070466281524) (lf 65426780905495) (lf 65426780905495)) (node (lf 974935) (lf 135255500742774) (lf 974935) (lf 974935))) (node (node (lf 972878684850651272) (lf 138551552344128) (lf 1062977069904658520) (lf 972878684850651272)) (node (lf 1400987) (lf 9297969747952281223198) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 963880278936961096) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 1153040260990173192) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 8707601870102859120652) (lf 1204357)) (node (lf 34636696838159) (lf 14362894422) (lf 9076870070726705397868) (lf 34636696838159)) (node (lf 1135011022027194524) (lf 7822338308443889827870) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6241820701) (lf 15033303136) (lf 6241820701) (lf 6241820701))) (node (node (lf 10268778631) (lf 3457357) (lf 1044953870738587668) (lf 10268778631)) (node (lf 1400875) (lf 7379481339386699038744) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 1008922871206674472) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 1130533258775068692) (lf 7315693637) (lf 7315693637))) (node (node (lf 114358739894408) (lf 711652308504789016) (lf 9076689887159191650340) (lf 114358739894408)) (node (lf 33538930286629) (lf 8264852999531353325596) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556937) (lf 9298059828740921819182) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 127556503429188) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 100066497314856) (lf 8707755023276515573828) (lf 118209782145171)) (node (lf 35737953558569) (lf 123155772080156) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 9298122883533751631926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716105588792) (lf 1044912088490803208) (lf 206716105588792) (lf 206716105588792)))) (node (node (node (lf 2483101701) (lf 3457321) (lf 6051198666989325418510) (lf 2483101701)) (node (lf 6510092317) (lf 1135030264486920288) (lf 6510092317) (lf 6510092317)) (node (lf 4362592313) (lf 9298122870339612098590) (lf 4362592313) (lf 4362592313)) (node (lf 794719) (lf 828747552714588168) (lf 794719) (lf 794719))) (node (node (lf 13624500363) (lf 3440987) (lf 9002749780780306956310) (lf 13624500363)) (node (lf 11068532865973856010252) (lf 819738699360550936) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668971721) (lf 918828887084367916) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927751) (lf 891802896575283236) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801155093) (lf 1008895936929988632) (lf 8781713118765142343716) (lf 46732801155093)) (node (lf 103916265447573) (lf 94568469331996) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 8264961099116549947444) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 1130533262130511942) (lf 1990771) (lf 1990771))) (node (node (lf 1677910025) (lf 13087653934) (lf 1153051260133146692) (lf 1677910025)) (node (lf 101717040857240) (lf 918821190502776862) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288921) (lf 14362001472) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513900345131228) (lf 8781325793804024987656) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 1044949472289357838) (lf 13221798021)) (node (lf 55528357437477) (lf 6420178589958019465240) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747322053) (lf 918833285130780712) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490641) (lf 1107960283042897928) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11610988677) (lf 3309935) (lf 140753058840598) (lf 11610988677)) (node (lf 61026049777679) (lf 109961363914776) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921869) (lf 7896125292435443646508) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108541542600) (lf 972868789379727398) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136316053) (lf 13087506460) (lf 1099005863568244774) (lf 117110136316053)) (node (lf 31339772698647) (lf 98966515908636) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 112162266251316) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 138004280311896) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307280507029) (lf 112155286855744) (lf 1044953874765119568) (lf 119307280507029)) (node (lf 1564861) (lf 7527055295275178770462) (lf 1564861) (lf 1564861)) (node (lf 1008925627905540248) (lf 8265060189303468556360) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3187075) (lf 8707745983091911983112) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 1044925283435839508) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 918817891967893528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 918844280247222312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925349) (lf 1130534357749841932) (lf 1925349) (lf 1925349))) (node (node (lf 10671480971) (lf 3391869) (lf 9076626836764408348708) (lf 10671480971)) (node (lf 1433773) (lf 9298113859841822457880) (lf 1433773) (lf 1433773)) (node (lf 114912724033677) (lf 8264952088618760306734) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 1130517868027969592) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47832447049751) (lf 918823944785068062) (lf 8781623057767711047736) (lf 47832447049751)) (node (lf 135802102669479) (lf 1008892084880932892) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 954863182198341686) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 1071986461069115419) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286299) (lf 963880282359513160) (lf 140753059381336) (lf 1286299)) (node (lf 4362575925) (lf 7822239229252087496734) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1135017065582559304) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 1108013060809736200) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 8781478918390379118604) (lf 1204359)) (node (lf 999886538786652302) (lf 1335408) (lf 1153056760375722092) (lf 999886538786652302)) (node (lf 4362592287) (lf 9298077834343338311710) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 9298122900026426048596) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490004101) (lf 3342673) (lf 140753058824212) (lf 13490004101)) (node (lf 15772000427) (lf 7895990173451506008088) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 123152819290152) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906709733) (lf 1130537656821645332) (lf 15906709733) (lf 15906709733))) (node (node (lf 5570453523) (lf 89620398735384) (lf 8781587017975575740452) (lf 5570453523)) (node (lf 93089501971846011145191444) (lf 85766202261532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 117659421818926) (lf 123159329734856) (lf 123159329734856)) (node (lf 13503521126143666995246) (lf 1130534361507938372) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145159) (lf 1335336) (lf 1044953873959813188) (lf 118209782145159)) (node (lf 3825655833) (lf 954848890426392604) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603545) (lf 954873077803057216) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 5534689829625983565832) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 7231862345302922264590) (lf 4630618117)) (node (lf 1297089473536049176) (lf 6715317487938654404632) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 614467) (lf 94562295316520) (lf 614467) (lf 614467)) (node (lf 778271) (lf 1130517864806744072) (lf 778271) (lf 778271))) (node (node (lf 42334217805837) (lf 3408225) (lf 1153022669743390742) (lf 42334217805837)) (node (lf 12684992677) (lf 7822239225953552613400) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769540) (lf 1008900880973955116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 127554355945508) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980840616371656237060) (lf 1135014318682636312) (lf 9076897052742051069988) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 774704905331245084) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 12080119860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662547) (lf 140750777180230) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346057) (lf 900827139937992756) (lf 8781587036667273412678) (lf 48929945346057)) (node (lf 12416630936) (lf 1008893184392364062) (lf 12416630936) (lf 12416630936)) (node (lf 119311441764505) (lf 963886874261880896) (lf 119311441764505) (lf 119311441764505)) (node (lf 9335178535360133824700) (lf 8781388844198808289288) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3522871) (lf 1108013061212389390) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 7379409281792660979736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 900819985864507432) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714764496) (lf 140754333794312) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13758734477) (lf 3482023) (lf 7305658340891777351716) (lf 13758734477)) (node (lf 11142328850567594819598) (lf 112160387203096) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388872717) (lf 138550008840236) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638249672) (lf 1062940781927301158) (lf 15638249672) (lf 15638249672))) (node (node (lf 117110136283269) (lf 1008895937198424092) (lf 9076861025044543668262) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 9297969746852769595420) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 123157382692916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980628) (lf 140751985139800) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101715094446217) (lf 116553870237760) (lf 1071984268622544976) (lf 101715094446217)) (node (lf 2056381) (lf 783713204097630238) (lf 2056381) (lf 2056381)) (node (lf 761883) (lf 117661166649416) (lf 761883) (lf 761883)) (node (lf 3326211) (lf 8781541966586139164680) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 9002839851673342902292) (lf 13355901063)) (node (lf 819750800901554310) (lf 83570400231448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 1008916274136809512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925351) (lf 1130517865209397262) (lf 1925351) (lf 1925351))) (node (node (lf 11745353871) (lf 3506557) (lf 7969876235535350530084) (lf 11745353871)) (node (lf 92487031301390908245950482) (lf 1134990677303492632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 7896026214343152943150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016382146554406048989228) (lf 138004280049720) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84023517546408279848181766) (lf 13087522846) (lf 1062977067757174840) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 109961632350236) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1135007169977516086) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259766) (lf 1130537662727225452) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1286173) (lf 13690830883) (lf 9076870059731589120088) (lf 1286173)) (node (lf 4094074925) (lf 900806791725056030) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 138552156323916) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 1153051256106614792) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 1044953870201716748) (lf 1335435)) (node (lf 2080612377) (lf 16913031292) (lf 2080612377) (lf 2080612377)) (node (lf 516151) (lf 10604118046) (lf 516151) (lf 516151)) (node (lf 14832804045) (lf 9298167937122211463254) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 3490133) (lf 6789140491931134230550) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 810731500105793560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 8264925065921484406828) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443613413) (lf 828747553654112278) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 10939990040) (lf 1044953871812329508) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 954848888546983964) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916691) (lf 8265105211006091182126) (lf 14295916691) (lf 14295916691)) (node (lf 16040935598) (lf 140750642249755) (lf 16040935598) (lf 16040935598))) (node (node (lf 7896026202252887867526) (lf 138551552344104) (lf 1062977068562481220) (lf 7896026202252887867526)) (node (lf 31339638497305) (lf 9298122869240100470812) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973401673) (lf 1135017065582231616) (lf 5973401673) (lf 5973401673)) (node (lf 1711436585662906428) (lf 7674512142180183867400) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 10000343173) (lf 3408175) (lf 1044925283033186318) (lf 10000343173)) (node (lf 352291) (lf 85772107743256) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1008900880973791272) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 138004279656456) (lf 1843297) (lf 1843297))) (node (node (lf 9887797121271134789636) (lf 3514795) (lf 8781541974282720559126) (lf 9887797121271134789636)) (node (lf 15906349229) (lf 900803493190172696) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443769480) (lf 109962706092076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 1107975678689460260) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 1153022670817132582) (lf 99516339626131)) (node (lf 134702322458773) (lf 7527055294175667142684) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400518164) (lf 98963563216948) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566579) (lf 138004280246352) (lf 8389566579) (lf 8389566579))) (node (node (lf 31337759285257) (lf 963877534721294388) (lf 1153040265150922822) (lf 31337759285257)) (node (lf 499755) (lf 7527046288075924013086) (lf 499755) (lf 499755)) (node (lf 123709622493385) (lf 1008923970718318656) (lf 123709622493385) (lf 123709622493385)) (node (lf 210014103650366) (lf 1153012773199069192) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 6789077440436839301140) (lf 2617368583)) (node (lf 810742502000967812) (lf 7895918115857467949080) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7822338331541218279556) (lf 109955995140136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214430691536) (lf 882790748511567884) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112711552966797) (lf 3408249) (lf 1153012775078117412) (lf 112711552966797)) (node (lf 12819226791) (lf 9298077831044803428376) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114947140) (lf 963864885774172204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 1130537658029604902) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230218758660702340) (lf 89620801191966) (lf 1044942878038065208) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 7896026204447548293148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 8265105214304626065460) (lf 1761367) (lf 1761367)) (node (lf 1135041811574325428) (lf 130857454231662) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 828746454143238280) (lf 123158389325888) (lf 8781713142954398154832) (lf 828746454143238280)) (node (lf 2056383) (lf 98966650126366) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 8265096218100487585864) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 1153035862943596552) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666164741) (lf 3211591) (lf 7674728321559367811092) (lf 22541666164741)) (node (lf 8486322024707295297670) (lf 7527046284777389129752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 954875276826345512) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 1071941932995690510) (lf 1990891) (lf 1990891))) (node (node (lf 14026924173) (lf 3408255) (lf 9002893903664964468772) (lf 14026924173)) (node (lf 12282388627) (lf 6641539521041959993372) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 954858784151830574) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 1130534360702631992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87421443301511) (lf 963859941058854942) (lf 140753059119160) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 112160655638556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 112162400469046) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913369) (lf 140753327317100) (lf 7986913369) (lf 7986913369))) (node (node (lf 846763051944411276) (lf 954875276826345507) (lf 1099008067020685420) (lf 846763051944411276)) (node (lf 8389107757) (lf 963857187447767070) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 8265105227498765598796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326223) (lf 6051207673089068548108) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p33271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaf415983eaa73f0b3c88b539d90c6221a9cdc8b310554cee0d281dd03ae44448358563022605ca2b8c6b70912071499d456f8ae215bc2ff539986e2446a9cbc1c501154e5633f87568b1b10cc348852f0899162e2c585ed0b194e4e03c92a4a72316dc28d8588a71f1a942a39300a47b10ec91e538d805e00ac8044173886a11b40b9937d11054e2e359856708d94e2645987e8a70f074c1c0c06901390dfe1bf83d907014e1646d87faa70715d423c53818016066a9bfc23d050a09bc98c808888e710f4239537d919a20221a5c07308ed0d1e1a583d1068d4dee30b93798c72195a945c07925154dde0c1863d0b114dd60a486230aad4dce2b98472a6e312949b7c69b0d9d329e0d08d4107fe32820d0c3f507de0fc4653419d8342005c0ce536d87324d9a9b5c243008e097a9b4c39f07120e64557536787560e9c54f5365823605623afc6170eb716fc32b470d8ebe19c43ad470b8e1a19bc385536391ea20de46b8836a6c31d0c3a28dbca6bf1f0c32e483b90de20ea9aec29105a94d6e3548266a6b31b7438d53578e6a1a943ac421b87aa0f3c31d821aa6ab186c3e1427f885210ac13f5353884e0de29a8c11b03354d2e337871a90674d2c419534f8236057a9a6c7930f891df639a875c8ef31de433c877ca69723c447f526183e249842ff534382824d0a914c7152451197e21d86170c32119232ec65f0bc619729a4c90710c30f344378860a68f0d6c480885391c6214a9a2c43b0d4a11943118551243d4d0e311921ea68319b438d420583de081299fc63b0cad1cee28e873a86470c8c0ac533d848e0a54013533ba6564ce6985808a9c97392c3bf8e38a61b016c98653378d721c6299ac35104e14cce163871ca6630064344532f8d6e4caa996c2e30d8a1c72995c43508d54ca6173871aa64f1b0c38c5325886a0194236532385f20faa990c7810efe45b298fc04d02b54c7612286c50d114c6e13893198e421f8a98bc1230ade149a98ac087103f207c989c8eb0fc94c464129309010d4c3e9778892a61b10d42358087261721f4984c8e90fc523ee47d88fd11314c1e3a08e96a60b14dc981c8f3113b238c44e5301887612ac0218462904b10d411e882510fa09c43b5846ca5ff12a436752fd8d721b4297dc5bf0f954be620a8430a5ef23cc470c78b0fbb1f7447052f587ea1e72979c6070f354bc6219844aa5df23a443e52ed8bd617f427b42538476094a582cb65160a089451d505f837206bc0e1905ea5d31e5497452eb856a0faa974c7370bfd4b9e3a987b2a5cb046c0ad524188524902971c61f089e13da970c74f0e921a2296fc7670f714b761ff86f50f4108660f88218a5b7180c2d18648a45318443779228902b229c40a47b58c4a1ed20b1c7930f661ed439a869f0d1105760ae800f02c51f4e026845e8fa300243e987d08dc71b8c264447b80ee11ea96cd223116911ee21e85830d8e11ea96bc69b08b94b5612292d4a56710f495952d586da09f2969c54b0b95153624d86d68a87150c2a685fea5a3091435f827aa59f1a6436852cd85f20dea965c04d02bd4b2600e819aa58f046c0cf4475887a11d2962c43b0486013c01352c38a3617fa960c6a109e2119273fce811cfe17fa95fc6a9009e118295ec8b310f14aee475881ea5731cd43bd44758aea126423a52b789364ad635e92aaa56715d424c8478904704741f547d98fb2208a958c027016307d405852af85be0b641f552ad887a11d2955c43d08ed4a9621e92a4a55300740d152a78dba1c62952c6cb08ed4a8e364827ca543046c0cc450f8a1e195a94fc40904054a760a98141004d4a6e09e814d004d080e3118202a533187c2aa5297887a11ea94ac43d0d9611ea949c2450d9609fa948c8750fe3236c3f84805919a2012465c8db1195213630c84f68fc31f84426528f8f261ed2946c8eb10e54a2e365827ca513232c46d8874914723f4451528791e220ca454c8bf1151229e3ee88a690ab22a445f8854a50b07bc942482190f222cc41040df8c4e037a942c629081a0812941c74307f61e7a940c6dd0e0d1ca693b8728a4ff1aec36746d98cda1dda36bc6d70cda1b6293ec6790cfe1c6293dc66d0cde1c62477c6c10eed1f6e47786f10fb649e6469872ca4ef23ec47e88d0a4eb1ae436b48d5a4a21bc447a87290fbf1f7c46a525187fa4942939d22311d949a61fc9268a4e30e0c937c3e105d949b6123824907d549ae3c9840b0e061eda934c6150e861e7a933c413248d2036478880ca4cb4934218526387ea0fc466452618246086292fc867108f23c4423525d887e11042ff525b8b2a146429d52598a3215b206ec0dd04b20b1292bd2270e5949561fa841724a71bc492752518c2a1bc43d0429385f20a4c20183eaa49f0e743a184310f3a49369128866a49710140a3921ea4930814100840502bd491e17a835aa48b18543cf5243829e079a920c1f10302086291fc6990d9d48f635284628e4323a4412471f8e3e19dc390523b920e48e6218886d8fc221b2461c7150ed21eea3e7c7cf118619aa91bc7bf246b0b54481884191ae2102919c715246318dc3df483d91fa20f2917c11b004d48b60f8821aa457146c2ab52298e521e84913c8d3244b23c44774817917e205a911c8fd11f5488647d88fd10c9037e0f780df08120812101c1ef0292080a90fc1ef0405) (ReplayFast.packedGroup 6 0x440c02d84e90cc71afc35d90d922364eb499c931089d3016c88a868f21ea1a3488c868b25fe44442bb87eb10c6221c9d5911b0e6a13a22bbc1c5000113a633186610fd61fa443188b3110e20ac23693af0abe158c2bb90d880ff444c03f84e88e5f06dc02b872e889706dc35993cc80ff01fc34b844b25d71af4368444b80fe1c5c88d869700fa440c02d86b3279219ec33b86bf21b20a1487286d70896209e88884b92756221443e88b311d220ac3f1882707620edc0d28085005200b49c6906b09e6053c2324827a22208f41a68273058e0bc4160938d27a9112e14290e508964f7c97d444b8dae12a487a9339047a446c359805b086a1a5c7598eb1069a4bec9e982c7084e09cc413882d11d6218c439888708964e2c26590a50e120d8c15f92ea918b23ac462866a8f5b1c1438487ad25d54f4e0d28eb31d620bc41dc82bf056a0be41f5836927ad4bee99c93d2919f1e9497d87568e2f1a5c9dd454f848a09f203fc07f0d7a1c5c888854f22361b4434c877f2231153e9e790f50062444446790d900b20a14872854f10e623ac3f293d5838a0212467c6bd048a233c13e53cf8d7a4e5624a936e919f44441b7837721ca42940e48057272e1a6c34c90f522321cbe018858d2626021238bc72f00fd11ae44287171166233a03fd10300b6445423590e5272a43649e786790cda1ae435d91170db64f5403f93df27ba071488853df834a0eda9eed1150d72445c35b823d086a0d34997887f110a23ac4598873105609cc167903b27b243d422584dd01fa40229ecc4a90dad4f5688d86b7047a016c21a93d522224eac43f887d11d623a446287e30cd602143988031005a446487a906b0aa20cdc3ae53d5a2361adc11e805b086a4ce404287e50fd623ac43188c5110e4f729e7d3d52222071402d93d9272a436435b93db279e1dda9edc1c5069a016c9e690a506e24f6688d93ab10fa23a43f18085006243d434d86d0a79b016c21a856308da21f444188e9119a1f8c40493cca7ab4f540d283b7222a4f540d29339272a436435b823d00b610d41a693d922361b4433986750cde1a6c34c90f522321cc49ed887911662324415866b04e61b6c9f053dba2364464398834d21b21adc11e8435222a112c22684dd0a6a402483593df0cd62314475882727b609cc9f0d333222d4f7e88a8eb31d621b6c88b804526520ee417c832f07060fac08d80a7004d4f76335876508d94f6e35b823d104e09cc16780fd20754f661b893d7835e42929ead339272a43649e9c05b010a4f463f58863110e4cba9e7c6710da14e5602d8435048a1afc96a827d214a0d341b7911b2716159c43e888311d223343f18809272a44440db93cd810a00140ba539580b64ce40d7808488d7440c02d8435050a436412286bf04f64ea417082c7222e40ec357846b10fa220447488db0fc61fec075800303860212274d11309d24e549e5c6bd27931a5c3685335847a0164046c6b52669022e36e87088003022c000808ca78b0dbc13e52c7839a4b1a9dfc6b90e394e56889939509d14c6e21d931aa72b440c34b866721b24e5499c93ad27771aec36853958d6e4c323bed3950e09199e34b93968aef1dec1bb90a489d3444c88a85770e5e44449dd90d900b24efc87284e90fca23ac4398667256a125487a843300621134225858d0a62153c29484dd223241ac88d9009066e0d5402290a5039a4d3a2a7c4330ef913a635e843d1d663ac40458087036e07040148031271a429483590f5092a1a6c231846108f2146c2a784e90b0217fa333c059047a1f943f488eb116621cc41582710cce1ad488d92b5092a43d43bec031089a1634298877d22320cdc83553bf8e5e444402c81c901161f9447588730fd222cc41580590f06446c9df834d069e4f142c190a4a77f08f4138826d0d620b1c38f9116a7771cbc88886bd048a4efc872827d06de446c3bf93baa78f0a6c1f553c58d7a10f423c877b092a1cd487a93c122314f0e24a8476a6274c4c43941fd83fa05829e0c0310b191df6018844d0b1a14a488c86990ef94efe3979111277b1e149ddd119276f1a649cb472f8d7a10f424e84768aef444c881872f2226016c99c80870fd222cc4158577069a23bc86c86bf276e1abc88b93b9a4f61b429dbd11326724c329dac7350ee94c6e026931aa72f1afc36848ef847a1adc138457780b64ce404387eb10c6221c21a8577214a4e2c88d88ef21b21adc9cb45778fc623a42bb48258d7e4b522bbc57722361acc41290d9048a1afc13e53a58a52152422690f491df1afc47793a50d5e49f488b53a5886a4e5e9d2846c8aef15dc3bc5339805200c4016906b21ea152421d869b263712a4231530b847a06d41a7931b01151cbe881805b222a44449d990e50e5e436412286bf25aa09f4852836f036e446c045930b27551cbe888910300b610d435b93ad26724ecc872805b06e24e5c35d872ea7671e0c3c2911b22324ec635d92ce91df10d43bd88ef0abe445c357846ca75f10d411e86b704e211b41a6855f0ef54ce68528563036e4ce4236472f8d6e08f421a87e50fd61fa4475886311662314443882b08da09bc2af82c70e5d4eb6881911100b6446c9d5887d11d21f8c9cb472f8ef619fc397871d0cd61b6c88b53ab886a1acc2b0846ca7530b8c96853a7869a446c9d2c55f0ef14e8e1a683b6a743)) (q (ReplayFast.packedGroup 6 0x7642b8c03f013913a62a385cc82671a6c099444b88fa1b52003c00702e101fe889807f063b11f436b41338a924c6a046c8fd10b20f3203fd11300fe02340368fb300ee429435e938322221cbc368408d80fe014c8899103086a0234099806900d6019c85290d920761adc99d831d2222158c2368883119a202410581b3274605da18ec4b50dad05ce0d9817285bb295c2b88a8e8267444c03f808d1f660c7486c9103089604cc274806f00a606e483582dd076d0cbe33b86d085bb0d341b483630d6e08f47598eb107720cbc1f5880304e620b44318887053e445c35c82dd0dca1c72401ceb31d620b1c17887fba742043a274c13300de40ec225831d21b23ecc04680530ff613a443e88e90fc644447d99103010a00c487a869b076e4bf49cf939c89d3444488193ab09d11fee8819339010a1fac4318887053e445c3bdc6b9277104ce7d990a5035e0c7485290d90266440c35b91110ef63eca099cfb326720c7403d90a50896440c86c86b7086a014c00580171d6202143f287eb11d6218c4398803110e4e2c236911b0abe04cc835911902b6172c30e80fd2491112e0d291031f660234029844b03aa061c0c281cd222241ac01680850fd6218c44393ab0ff5112e881831d21b23ecc0468053214a01ec2258fb322061adc88881a50ef74f341aa84e9a2361aec9c6444b834a4ce404281db20d642940d284350fca1fac47588631006221c9c5911b02671aec089933901fa40240fc81330da21a6c34c84e921e90c767d9808d00a601d418e8075214a1dec888808d2206112c1db47e9a7a60a7a225c34d06de112c88d477b80ea42940d7808d267201d4852910300a610d404287eb10c6221c9c5911b06de0eda18ed0a50d7e3ecc881831d271915c62158214863b069499c80852666157c2b3911b06de1de2046d3b321ca440c7d98807011a0c7486c8285220644447d980530ae10c768818fb3100e023488893bd21c902368728053063a01d403790d920764ce40e186b7050a10d49bf8089058e0b3c3f587e9222e218c45986b9110e20ac236808d11de157c88d834d0e3a19fc3bd431da672439402990a5223a0c7486c511d836a4e6218ed0e5214a06d499c843500a6002c00b80712076082c04287e50fce0c7447588db10e6206c88c815b03ee08d431f87c922394bee34b808aa2334bec9d2431d8d7e10d402987e50fd623ac4318873110e4e2c88d831d095243d4999855f223214a422693a78cc24caa999c7eb10c6221c234c43508d10c7635f923f0639201e8818053100e01d486c90e51f660a140d293d10001201e88181e500a643947d990a526664364038903b0d7e069400c9339010a1f8c47487f7100e082c9d380712076014c1a68171000e03a29d3c279058e03b288cd06b274e4464348853508994e9e34c87350eba1d5c3bd82f9080e0d029ccc28501124c64550472f8d361a6487a872f22314cce14286b726152a861a788ee822b1cd43bb407f80fe3ecc889811510f310f435e84a108ed212e122928a8abb072c04e45598ab217942ae431da0d6439488c834706262a8208ad10300fe3ecc88993b3022a21e4852882521b21b5c25a84ad222243d435b8065034a10d40de906b0236212c236887f11d621cc0839009006e163418e911890f321e425a81b3222121e60d2809d007e069c835484b8abe15849cc819e822b444c03f8fb322064ecc36b84ad21ea12d48888107201200dc08a882521b21adc08093d5222e1ae4368866f0d3244642c6933310f10a2e34c92fc822b444c03f8fb322064ecc36b84ad21ea041c8048037013612d48888435214a018c2b181150d6e11b443f88eb10e6200c2c69119051641ac18ec33707710a2e01b81130a6207e40994115a2064444852856300c6444c03f8385086a436412286bf04fa0d341b7911b0b164e2c539888305161dfc466882f2232202446b817510960454089831d20d60cdc553539d8d6e08f41a6837104e6446c416939d275521e635b823d2076018421a887910e222cc474882b10fa09cc23693ab274d1fee3bc911a82e7018421a8563041611b40b98881000e236c3fd80e688c710ec231533b84164cea9eac065020e0404804903b013e0b3c99593d381d64f2e9c28880a7674ecc87253c38c4608029d9c6d7096a4ecc888536f8d7e12b49b753af91d2201a413c43b0092209a97dc5490a964bec87a53ad866e152c3ae408d847a02329cdc6db0ded4e3636886d70d3612e29c1c49d0dad4c4635e843d093a4e0a88ac2e125a1233e33d867d004d22169cd8884904f13cc23045798af217fa274c53522310a7e357932a80ff444c03f868b25d64e3488d84e92622436414290e500b21a2c330807d220644549e486790cf61b5c413828521ca445436b868b095243d43489119119e4472055c2db056a02ac14f5115a236016434586650cc24454346868f223243d436886b9222e4f6488893ab0ac2221443e88b311d220ac3f193ad223601641a6835527be4294042802d20d60cdc0e683b4a75b09cc38a911d0f921f0c30d86570c72382a9c6c4e92622436414290e50d16198435d87170daa4454346868f223243d439a84a9092a444488193db0eed4c463459396a5f71a4488c466380b64eaa274c4e927961984881805b0cc61a2c36844e9a22a1a3c87a843b09d21af49e144e98cc2) (ReplayFast.packedGroup 6 0x2418993d727bd0c4e47e806d11ae4c2c88f40098086002482e8ffd27d607640ee938f205e40d4821834703f20c4c5a593b90402189c22f53eba0ba002481f93e1a07a201c81893d520724ac62b18dd6a0bb1b5c00480430876201c9f081d903ba4e3c1a389e91a8a023c82e90afa13e082c603509f842e17b4958505da0ba427c18990aea7c74f8c7ff53e9844236529f3c63b042d4f9680381f920d14f8e0fc905ca7c3201c9eb800927bf441c6eb911f0ac642a29eec64722094f6e2a8923ca7af01b4956510ba21643a29eac06d11ad4f4e803848520154ac610a821707b20f6c2f781252561002636b8008a7a3429c24290a28013201c03f93d100da01ac004903ea7a340fc403807f255a238c0ec81dd271e43a41a380092152082c9e6912920de0c4c5ef53cd842a0b7c2148276a78b1314058400991c6077487481d9034a441c21a80612152403486e906f069e044c105809f006608f40b8937d001149c62139270a787082c85453a7841642729cec20b213d4e2e26b92f0a613018480090d52732027c07487f9270a4a34440906da74e4bc2403d39d00d2201c007819f033610a49c5803f007a01fc916863b261241b29c5c0692716235c4038043001e01fc47e81d30336067c214930924594ef681c847f206d4e2e9ce8069100e003c0cf819b085201fc021803d271600fc567922d0bc618ec1008dd9045a2dda9cec095100d4e2e034938aa733400426b90d4a007438426b9002a7174ab4973d2e7220d4c2e24590f8900f1b5c0348807013a07448744885910a23ba973c47f21f1442626584d709b643cc88492df8d421182885c7832255201e03492ad270e02740e5880725bd41b66ec864720da402c0fc8b77040207fc2f1910aa5bf31c41d38d94a2170f3c9168dd91b2a08a46034b1998ee2a8458c480780fe238c47e869b08c2132c47188fd0d36041c45e88070d7e1b4a403d2df21ae40e483490072216017c40352dfa73a121481e90db20da402c8908807813e07e40198806a4fb03040135119a4fa4462933c11b26a2067c21492498c7648b2872cacf1b2a08ac118839b16ee37646a290658c3a10141024aa18c3a0802471c8e3223d29861718a458d8a09ea47ec8fd220a11fc87b48fd8916121487948f1a0ca07e480048eb8c7e173a474cac914c2088452248e3890a441a46dc6cb08f1235e35e8478919b497487248c9850a4c2a463c1ef249109fe0f8827e917f10ec9cc48bd8d721b4a458c435271522be0328aa08647047419148ad8f264b9a455c63325bd095e11d825684a308ec1284255847609520fdc1eb03f5111e2198446889310cc224486f870e499a108c1ed042109ce11e827284db08f4136446d886a11b2137c23d04dd11be21a846e90af21bc42b481390de204a421c8bf1085227e45f88bc912322fc44f4863917e22423ebc8630fad1ffe43187fe8feb218c3fa47eb90c61faa447c8d7111d20be46b882e8233238c08c484991c62122400c8f110011f5647887d4911723c4445485b91fa216a427c8fd109d0bde46682f6903b233440e489591b6225240dc8db10351fbe47587ee8f9b23a43e6466b919219aa42ec8c70cd5178645785e090b722ac2f0484391621782400c8ad0bc10f3642e83cc8fab216c1e642f790860bda08cc801023100263ea80088f9b1f3400447d78fae00229dcc1ef27854ece3618472853f018414f53a58c3a4cfa9bdc5b326f523be03288ee8cc71224331434b887a0d2a9adc24326b51cee3ca873aa62f110498b532f80ca4cba371c43f0dc51ed63c987b48fa710ec3e9447580ee11d2960c43b25814b5e21d92d6a73f01d496a52b380ee4aca092c1f3024909ee122827a84f3091413c44c9887e13220ffc1ef03fd08060f78200840f07bc10342678486099a132c24304c90986121826084c7090c1314277848a09da22fc43b08bd119621d84648dd31e5c37447b38f261eca3d8c7930f611ebe3c987ae88f310f423c430584920c12293c4410a4d097e121825e842f07c410b421d83e2087210ac1f104291ede3c987b6a48b100492244618876118222ec43b08b90dde03a837690e71b1c439482580ea2092055c247015544560389114a52701e494952bf88764afa935c62524d54e76030806520654e662778460a71b009c33d827aa6ff146c2c2537382f2009a99dc0ef004d4ce619583eaa667127c955485f8bc20f3442f88b0a6371b0c955531180da4a92413c6a1104d4c2631d85ce8527109c149481190220f3442fc8bf10bd4a8e183815ea51701ac459482d90c620b288ec4c509f50d861b083eaa23707e405d51198d821dd23d6c69f0f59445e02184ab270d0dde1228377254509fe122827f0429444e16380eaa2230b1c0ce820901d9440e122836f0d9209e213ec24504fa09ec1b092ae90fb21f447487e3010922ce12288b2a1eb1b1c9b9489b91e2226a872d2e90bfe048c29350d9803a0582852c07925291136219844c84e308f413840ab8dc202aa835c40707d540ee1b683b69f6709147d950098a92076c2e64fb386da4a2a759c0a90bfd3ac6039929691671b249e247f78dbe17fa2bfd3090fed15c60eb85708af315fc2bc488380ee4c42439c43d00ee160c23c48598d7a11de21e806d08ed2026104819a900f02ec16787ed100703ac397c8e90fed1c7600e80f88dcb))) (q (q (ReplayFast.packedGroup 6 0x11aa801d00322461e149db9136a0071e0c800466580120b7403588f1200612ac03f8061086a11f453090f9224e0a7c43f8881110e4a349c28664a00711f4530911f22161b241bb827b058e449c85486af02e5400603586bf04f60b1c0309001053e22049c280eb013e041c805466588fa026c0839109201a044401b84d70cc9400653091209ffb0b1c0764dff8aa21192558c6770e0903b602e80ec91e300244788ab1220e12d48824ab1893e128488f48f180120b742c8806b214237fc88384ad1562209447881c721c53abe16e8dff80d64a52478c07f27ba4024879910500fe4f74834853115ca2b8430b875f0bda1552221c6b9254d03b610580ec85bb0b7400484430fff40f43e6c4b5207d110e16e9033001201fc22190390c8e11f40838ffd207e12b481b84d70a15110e00484a1207d0b7603f800905ba128422190d7095a435425a90db08fa191c8508091020e4e64800809f006e1fd498488f104124d449d3444380be002416e84ad096a11f403f8443265e21fc44087ef270a1f3487b81072016027c01b84d701d202ec111850a8f9b4284004847d00fe110c16e84ad020e191c9978887105a22049c286b700be142c3e687ff09ae1354807869725fa404416793a304e51ffe02f9005013e136c07590fb059e1a5c97e90fc8f9b1ffc80184d709aa1f323ffd0e10f0a1e0c87f93b122011f3680787830d2e4eec809444380120b7425684a1096a11f403f910521e64f7422190e3214202440839007013e135c7578ab100fe43cc80384d726a2499c963836906e248b488785e30bde13dc3b38dfe88871e143c1910d2762443a16ec44305ba446c86e42dd85ba1f34004444385ba002422190a30f9b447c24f91068887074c88f42dda13a41bc16e90dd00fe0024083847d00be1ffa16ec0090b2242748378443096e01b423e807f05ba437402f823d020e1f3216ec0090b2242748378443096e074416e509da15e428488d909d2523158c0d98ae2a2370024030847d265e22049c2810722134f0c88450afa142428e86e8061086a002423e823d265e220444393850221428604d8008a0df0024883849721f1142e997930f0a15419e2988448a013499c5724fff8072027c26b911a9d5f401c01b906927ca14c405d929108911f5e0fc8a32822301a4083900d013e03a4104819b26a2044483780330fad2eb630d87ae9563164403f90a304164f2a475c3d30409225e35084648fff40349e1809f09ae191c07487ff0a15202619b85528f9b1f3480647f58a1602ec3fa88968f9b135c01b809f086620243e685290a621fb483780bb007e07dc97248098866027c26b87cd10e21122403c6c3252d1f3639787cd01d20444404416b82d61f4216ec47b221505c630c84f480130b740048171100e23aa16ec2dd00d605c40048807013a010c01e803f11b601fc55890668287050c09242dd900e0b740b8800911d72ac481848938d22113216ec1710012201c16e8ab121390b76403800902e2224c9ea82dd00c201fc083932f10fe2204946938511d62ac65678dd702d2059c6bc90af180d23ae7ff809f01d60b3c85688bd0d161a6c850803727150b768518eaf21ae23ac10582dd036644149f685ce9127224c81f42dd94ae0b7410a826b08522ac2475d009215e2eb2449d0dd00fe00240b893d725ce041c4498acf00ba4cbc440938511d64426074809f201923ae0b881671bad224e02e90070416027c56780e9034e06cc3979069220a224c01f910911d6142a973c80721512eb65368c7502ce2eb2804ca6d18ea05a462b417182e21b5c81f41718dae05c403588db001201fc973804301391ff61e7838288df010c34d846082e31b5c0b84313859e2f420b8d3d700fe201c004831302e243a423790a88b9317bc32d446f88de041c806446f84160174973809f01d21ff440e85cf201218fc83781a703f208d20b8d2e70086027400b90dd215201741a78107278640340d8809f01d21ff49be8171022641bc2a485c902b618744634313801201fc189846f207e40f49ea848520710c4e189804311c701ac04e446f801201fc40393d711c60c4c34d846e8fff1ffc44b446f80fe4f44105805d11c622f408393d3013e03a49c2888110524f2c24290db22421adc167846f04e605a452d8a93085608529e5d10527ba06cc57293e714b54ef61058a528013041c00450af88520852817c2fb024927a668b816f19e923f635d93b484ff01ac35f827e8ff30bfc0924009834a201c03f800911fa07643fc89e91ffa40dc81784d703f22ddc6e58627040127a603f8807001223f40ec81a50ff24f5c4f490668ccb199497849e993d227b404a808f215d41b69e580e8a0cf3ffc85190a127c6027c01b84d700c202ec3f687f125de21d483647f98ff240fc9ea93bc8ff34f5c9f0805d27d611fc8029067013e00cc0fc820b01d21fe43fe87ef103a02ec2818234a7d70174879900727ca00dc26b809f041602ec3f6872f01d14f86851847f214123f600488fd207e01fc18993e0a56315542fa84f691fb23f49ea807f00120c4c40392b1220a429c1058dd7180e159c10a912308521de2958c07f11fa4f540048313100e4fac95893dd041637649f6d3e7180d4fae03f8fff2142191c26b8dd91b964f7e30c84f7261717bc32b505d80d62982821c2c705420bc247ec07f100e) (ReplayFast.packedGroup 6 0x4c320b9d20f00be3fd40b9802924020c743f490270092011c02291ad2262426414182870d2a455c8c086bf222a209482d90d100aa4024042844b0fca4724946844d070214d48f99213093a48fa401c48f23e51fa690080290016017c7fa87e922ae0a0c898804f009646b484c8803239206e443e5031869a0ec2809c4af0dad200e805805f1fea01644018084a017017c7fa81a90382434444191f290071f9494692b7256a478424e84d70f9a47ca3f4c05f1fea4454968905b058e015404f87e923921b5404288030fc51b5602f8ff52016017c7fa8825110646040e491f282e7483c0b99027200a1b522a6c05f1fea4f3c2a691ad091a4782808c05f1fea121c24191e126e246b236ac05f1fea1b5490080b922620a0c143915723022094805c1af21a102e602f8ff51efa3dec34e826504c6100c80590d10172455c14291810562404205cc0750171404680590d1034a3df47bd832107d60da41db500b80be3fd40da81a923020ccc84c46d580be3fd4015900b23921b5482d8055010a1f943f187ef0e5e4044900432d856e0cb412f501180be3fd404f8055202244c4141915700f2444c96850118d7a017c7fa802b0d3a098c15080bd099640448d684d723c2126c3695011892a118236ac05f1fea00ac900911522ae0a0c02c8285226202148c0869d0fca0994946833524261af436a93cf093a46b42c691f2a01f1b2c13d500b80be21f47fa500385620faa43ec6af00b600ac43e932a9fff4024225c0551ffd05ce02f8ff5200644c414191572402445482d8055050e460441290d1005e483c0b9869b235a06bc80582c70216478424680ed0afe02120b9c05f1fea445482d8055104a434435f920f035e082c80582c702e6153c1a680070fc6112c042500b904a434402f8ff5035e4454968807920164722806c82521a2445435f920f1efa3dec13e807923924024805d05b00be3fd402a810b23c2121c7ff500980be06bc7fa4173a41e445482d807923921abc02f8ff5104a434435f82c702e64784243829f11024e1407641738da611f4257817323e5400e90082b900b93ffe43e829e9d5f22742f04b198d4e099251dc2f9084e0df242cc5e30b11207606b84f88feb053c91547ed82fa0492073c06903a2027202ec69d04c5001e02e872f275e001c073450b8bda195a1c0c53108990a4e2b1848508d902e635f869d0a9e09ec132829304c50186354826480bf04348f080b923e6017c8ab810120b6018403583812132041c813850b235a11fc7ff920123921fb496888830e5e0b1c07690d08a17017c8ab936f240102e6030847d10b1018602f915720ba483c035810120b602e48e48061053e22049c28107204e027c80140bb8d52098a05cd009021a478402f91570d9601ac05c8647266647ca05cc381213207e4080905b23c2017c8ab8033013e02cc03587f50996135c8d68043092e117c46d93b926f62de202fc3812132040482d90050a1647cc086810723c2409c0de81f90c8e00cc02f91c901763abc86880b904161fcc40e82348177040482d9005021a478408390270a1647cc1c09099037a07e4323803300be472475780b90fe6207411c8b19017607441d39180817728ec5508ad081730e0484c8107204e00cc080905b013e07e408691e11ffe02ec8d684cb08de480202fc09f00be4cbc43f88810fde4e1405c904301d5291615c82628a17142c5225009820e409a803c04104bd2166242920110b24722802c47d148b1b5c9004381807e0e048f981d9148a4724036849f013929161c091f3007e040482d8061021a041c8f09027200a401c8ab905d148a0a7c9075007870247cc08691e1200a040482d8107204e018401f8a45265d401623f9201200304cc8d64a45813e22049c280e9041643449c3850b896a48021c0c10120b600fc52290d1039640048e4806100d2043408391e1204e191c242809f0702142c8ab905d241e0a7c4409385200703ac16392d12401142e242850b09ae46b42569200a00301a404e8eaf89424802522ca45021a4782522d2010202416c1058107204e027c52291c910f301b443c4a4580ba12142b1906d08d121de43b880503f204da428c147080a189c90f47ff8076113412a8529254513fe3f287e325761c8412a825304de09c41fb830b0522106c3ea885106b513e627c85e709fd1f3601c906685d7046c99d935085bb0bac522411182223abc81c90a105ba40c43e6929120791f3600481110f990b7608882dd00121ffc1bb9045207e20943c1903491e3046c965450d85f20d02235c6c904f50c06180873a84ff0a6c344411185ba11ac94588f100d6002423e8111096a1afc412827b04fe0b1c9d4807f0a1a448c44a90a694131d9c571411188d604440ee800905ba4a2c478806b08fa44ac03086b3265622049c28a09279a22548544a0986da444413b411185ba11ac94588f100d604448918665214e4f3444ac20b0ace306a332c1d12075044616e846b251644ac4788061086a002423e93ab0ac222044438a09270a026c0838111221111ae47882dd001211f433284b508d514369e4850c88d701ac35f827b058e01fc53093c908d60ddc800850d8c8e400c4409385112a03b428690ad0e4a42aa801c061053e11a42b190ac88d71afc9e4806b14c209ec16380612006439c87790ed21d64eac35987250db6)) (q (ReplayFast.packedGroup 6 0x57c8f981fd009614ac8139131013e0954187811882ef1c6c0bb8239033248b40cc816b023604cc02f8ff520b6015405c91ad0062021c3f192ef1ffe455c31e819f00ee40c211cc16b02ee46040d281cf23e60d3c099805f1fea416c02a80b9235a00c404387e710361f94946858d24260f34226816b0236200c2a685770b4a0e4c11c434f82d604cc02f8ff520b6015405c91ad0062021c3f2928d039e47cc2c69213079a200c2a6811b0e361f8c3908fff22ae3df47bd88ef2392480421e807703fa4adc08741fd808a07f40b0926d24f905de8c0813300be3fd482d8055017246b401880870fc64ebc3908fff22ae4344457834f11924724355920102ee46047ff915721a20d3c02f8ff5036a1c6c82d821527791c6e8c0805f1fea3ffc8ab871b038640e480490d1069e29a2804c71b00be3fd48c081c32072066453482090266416c02a80b9235a00c404387e7103640241c98236a073000c213871e8e374604099805f1fea416c02a80b9235a00c404387e3275e1c847ff91570e364344457834f11924724355920102ef069410581e502ee12742af84728e370694099805f1fea416c02a80b9235a00c404387e710361f8c39087e5251a05ac7ff91570006046c0e791f30b1a484c1e6854d100640242bb823504120b9c81c834d04e21aac900871b0d3240f633f875c8aef05ac0fb857702c140e600182e70859402631f87c9242d06660b5811b0266017c7fa905b00aa02e48d68031010e1f8c9778fff22ae06640ce80770abe472435b846c8a9b0f34099805f1fea416c02a80b9235a00c404387e5257605ac183854c8aef017c7fa80b9235a00c4099905b00aa021c3f2928d25e24aec0b5804b008a44c481380b704a50f3605c91ad02d61a54414913082330f3408c87d08a9b095419f91308267017c7fa80b9235a480424691e1091e404c8f940b982d601340b980b923e604cc900432d811a20c4155417382d63ffc8ab805f1fea0a0c1429131230205cc90040b98172409c0b592010a9a4784196900900be15dc7fa5009a4021f8c97780b9204e05ac7ff915700061a6c2a691e1065a4cbc81c91c88173480482d805f1fea00ac0b5804d1ffe455c02a813323e640fc8e486b7091240f48048887261a1fac1418085017244c281ec69b207940fe34d8495207b22f40015037805a123c1c050118d52013c131500b808e098a0b5d09902d6480236ac6a90da905ae02f8ff5207a402c8e48fff22ae40dc898828300061ae4016905b00aa40440b58086a07b3ffc8ab805f1fea40dc8988283005a416c02a816b063a022281cc495117905ae18e87e325de1f949468fff22ae05ac818d32f239105ae0b5938323e505ae02f8ff5005a05ac345869b206140de00190338d3a4bf2818c3812359403602581728fff1a543ff480380be3fd401885290a96200c226500980be3fd402a847d092a4cac8e441fd808a07f2003c20b000d19a6024845e8b03160494b44698d52013c232416ba5fa000a074d32b08d203a4334816aa0034d2c0014fff80060b8c38f8002917f19fc337875c90bf00ac043482b82360ccc0af482980960cfc58c47e9866a099236ac04f08c5000e00192008aff15243e9454d8d36129426144ff809a4f6a261c049117d0cb602f8ff50922123480091f2841f09f48d641738d3a044e199826481071a5497840038dae044c898832d08fa017c7fa8003204e00ac0418173241e021c3f2928d04fa083c8d6427d8d2a4e2a089c31d022609f2196d1e1063a126c8e4920f0d5e017c7fa8003204e00ac0b9930c84fb1a74368420f892a4724076c6af01d9044e001902702e6017c7fa86ab0d7a4724076c02b261903ae26186e8814721ec3f580868107017c7fa805900aa455c88a905a8007042c8f08173241e017c7fa80a32302020c8ab86bf222a416c02a80ed022647cc0e480010fca1f8c94692ef0e5e0a7c8e4807925a20b1c0758003259e484c2c693952359044e02f8ff5222a416c02a86bf02e6483c08991ad0062021c3f192ef053e4e0c8e441138d364bfa076c05f01da3fd2041d18102e6483c02f8ff500b21ac407e905b059e09bc414882b270a4e2407580030226020c2468491037e46b48f98133213103b6243854d2391028e8f0831d241e017c7fa8f7d1ef6028c15c82bd226200bc10791570d7e445441280ed20b643447ff91c8841f017c7fa91e1063a028c15c9131005e0a840b9920f00b21ac4043805f1fea016401787e50fc64aec390825104e20c1c81841758d7a125491f40a3814605d413e900d041e455a13ec05f1fea00a40178263226105d618e80a302e6483c02f8ff51efa3dec336869d226200bc3f491c901da05d48ab40ed80f209f2051c17300be3fd4051832d226200bc3f491c9041e455c88a882500f2416c86892d10daa015416380890afe03b2107c173241e017c7fa8175822603f482d41138d6201641678087263209ba051c3ed079e0f441c28173241e017c7fa8f79001600a40248047008a46b489890990d2a1fa48e486bd2016028c8ab80590d6202243f284ff2576059412a8383060e0ec2051c695047610cc02f8ff51ef24454968854f104a416c163834d21a2015408980890fca1f8c94692bb0fa24ebc00392f1089a095405180a102ea18d410784d30a5a0c2c42f47e982e6483c02f8ff50d5e) (q (ReplayFast.packedGroup 6 0x2afc0d08b7d1ba637bc6e8cabf198e301c20b84311a96219c91290050c3a1d0c9b88de127e23742868d0d11bb9374e5be8c0704422dea5becabf0342301c20b822107620d341c28d4d14ae2df45954d4d83424fcc6a68cc9086221ac43487df0fba374c9af85910b824f943c84dd38a02144c6e9872ca7e70684218886710d248943ee93f319464a0c3a187910c22164465e93f58a264d7a9f9c61d034241142e0935f208a05240858200a08b1bc42188867244a41143ce53f182924fbe06a8200a4a71f0c32c4b7da4a62df29f6c6390b76195a9f5d27326e14f963a187451bc54f8e427884484f31b2413c53e18c0e4a0a9eec24d055d4f6e05b9028a7ab170492153d380e209da439c87311b60dea829d0c90416414a95ad2b511e548c621292309ba71bcc6e95233884248ca18fc3f7049a0e8418f53d1828e07fa394c5070e514f363518262a07b1a7c81e8708a78718dc21293c2a79718443d053c38f7e4e569ca8902a6931da417a93490f794ef63c588c90f794ede0599398a75f01d413b53a98d460982330c6170cc14e9e27185db0c914e8e1e48318a733049c0ff53958fbe1c9a9c5c6030b4a19229c4c6a70d461eda9c1c71f240d14ee2d2853aa6fb0a4415553718dea18443d1536f881a4a3a9a8c61125b94d2e2068202a6131d1441ac3f12612219c21883c507860aac18d884910694c26943884726114cee21883c306354c660938538a61f14642ca856ca6130aac1e4831aa5cf1a7c045454b8a961732965c43110ca488c86852c78fc2239a55fcabf180d4ad644e853aa54709d49a95291883210c2933c41924cb18cc868522f8ece485e20c87bca42723743c7520f8a9a15b2900d22323e718bc4014abf957e36528f0c40901a607fc09c8145061e179c0478027267a472608080b0a35b14642ca87670a7623ec3de5181884a43428abc5130c32195a893c0cf224d44de1cc8430a2631c543df51278186009a891c2f90689448628980d70e06419a5acc5ef09f52afe1108abf16b242b288dc4cd0a6d444e27d911189ee443e3508462a21b210c47b506b8ed621ba55fcabf169641aa885c867086144263f088a0a0d710241148417044241ac5688205250a07fc94f86011bda051c6ef8d490e8e44141cc8c76a20b0fd4932879ea2030bd487fc747215143ee306878b0aee1e7a87bc431249a1e82879c22116ed43be91d88028a5714ac26f5031a1de1cf43a0861508021e846cb814f0aae17b432b8513206143be30b861b1b2e1d046cf50eb8b2216ec2e08d991b2e18d40b7876b24b1439e17a90a987f642a2871c6a508c142be462887e96b32ddc5a5c409215d295e52b8b59075a2d2a870c5190c1e1d1409887910a76224644888e4a1b7147c09248139026228286bc86d11cd43569328b04a1a31d9c3de50af8c3a0c3a856d03316ca08a45bc50ab91da4a0a854c31b109223cc3cf50a38dde495c3cd50a18a36161a84ec0d3250942663a2878aa0df09ac1ac506d81a607fa835c0d316f141a631c85bb0cb1419e98584faa0bb053c1a2505b8e2a1ca2822c7410e86351a821c8f7207f227c3244abf834a08941138abe960b18349414abf94ae2afc30e8d9a8e531ca43df4abf957e0c3c52b4abf8812295e5828abf0456088452b4abf957e087c5fb50398c764902819c2230442366a818cd9d0dde364a38dc42b0e35409e3638472a01323fc9129282a00b18343a0879ea0031d049224fff82aa487a7fac6f517493df6939879e9ef31e2c464c7dd120122be42189049127227429b48838ede1ef2401c41f0ed21ef2330c6390cc11c761fb860b016e04c40fd471b81ee4922330c5b30cb115de3ee88f28a9b22a448244778d8e11da295c86311ed130e3538260879b23cc3ee8790876b414410590c4869f13242ff430f81a60812182c5570aa60bce02692de85bb012c12f42cd8a2a1b5a164c69d04c109c630e820484db01dc956423983964d42107c69d0082098a0fec4a127a905ae037922e82671d743ab82f920d5046608e83048173146429b405f80de1c740d14003a402000c05c81fd01fa409c802805f1fea04cc8ab805902d60464898802f010e1f9494681990936125410791e083fb47240fe8003017204cc8ab86b7200a017c7fa8119226200bc02c816b01c61c3c7bc80870fca1f8c95d872104a60954477826f07ee0bd420d82910faa20fc16a41fda402000c34592fc833301cc98d41778a6a224a0b9c6a90946130a0b5c0b90006017c7fa813322ae0a0c08c9130826701c416e4119800640cc90040b980be3fd47ff915702d602e41418173009644c205cc05f1fea02e48d6803102d6416c02a80030266021c3f2928d023205dc0ed91f30b1a484c145920082ef48047ff915700be3fd482d8055026602e48d68031010e1f8c390817704e20d3408c87e5257605ac8069131076a1a54183825482ef0464099805f1fea416c02a80b9235a00c404387e5257605ac3309201201a44c412a8307076a017c7fa80b9235a00c4099905b00aa021c7ff915724021aac3f18721069a09b416390010da10466099805f1fea416c02a80b9235a00c404387e30e421f9495d928d086605ac0938fff22ae08f47bc8f7d1ef6460438d8177069a0dfc1bd82ff04e223bc136834f02ca0bcc17c866123920b24166844d240210f403b85291106) (ReplayFast.packedGroup 6 0x135c4ca8b1b004e012c39740b58056016404387e325de1c843f2823d0bfa17ac05984fb03de07c4039806f1e5a3a9c21a86b711de11b40b7816d175e2be405a87d084df09bc7ad540b85c2502a137cdcb1cfa09bc88a8ed684df3ae4a158f130526506c720828304dd0a4ea0d94231c8109bea0d8e4100b200ac6e58e7d03e2021c3f1872125de00240f8849509523cb47a886b711de0a4c236826f069a3a9c2af82c700bd50aea0d8e410056372c73e848d04fa21ec88a87eb1dae0164a14c283010d506e6e581011cf9372ea0d8e410a0217f42f580b309f650a40368f2d1b963c4c048846f1eb5372e26b847f0122372aa14d41b1c8214042fe85eb016613ec0f981ef03ea50ac78984d713f250a2a15c0b307ce07cc1ea81ef03ea4fc4962894b13f20b1405b89a2a85327f45bf8027007e1cbe0fc8e8c81d30b8c02a8a61201e01d47968ea7086a06d404287e50fc64bbc39780e8a84f209435f85f30bf201e445992ab252e12742c4542580ea0db413b5423890e123479694219eb64f3c789541f8fd209941998556a83b07e458e541b80fa038c0598501021d506697e8f70a82f17142dd8472a82b07bc0f8941316d22c241128a3ea827504c5fd821f1585504e115822114b5504600580f8a81f088458d540d84462fe2a05c1f503e2502603880f8a80f31a45918221176d501630a84010f41500e76982cf1ebd24be0f981f503e2002404b809b004e07bc0f8894b125e500648b821f12d124be115892ea01f01e480753ff906e21aa9fec383076d03b624380eca7f71a5c36953f39e1e4fcc79453f98ce619d401352dd8d42010c25392dca7ef1a0433985110e114fce2408f4ca77f1b749df53f183e607d421d8043004d397e23f8f0e926324c44ac821f1309207e0f981f51cb64b1472f4251903e09429f5d27f0b114f4625193d09cbf00ac0188e5ea7d332dc59482231779396e017802b1cb54f7623e848326363ca29b8c6a126e14f462a3845ca73b07e458b537189da022a404c1f303de17ac2fc815b101205629b7c36f0eed4c460f981f10aea066a984c6a109464b76276846093bb260c11089dc919f07cc0fa88cea5970b3c688525583e20022051c0a325e13aee3bf8ebaa47315cc1be48ad8c42101c4565181866a0982889c6a10d3e154a886c623015a02942ff83d7040943ce94280451b9d064e0c68193004d43be31781eb0c122002875c51b0b6a1552868c74b0ea21a22856c4290c7a065410c50998cf219b43ae5045898212e435e9296a06b10a40c08214a06318f40c182169bdf18f40c18218855f10a40c8821485530abc1df82a893df16dc4f74deba3263f6c24191b4998b08a4488492f921a08a44974c07891a3fc25bec405016609c2004cc071b2a08940048ace957f10343d94009980e2afc00490ad1b2a08a46628b7c9ba718a49b74cc5882e33126e7c6291bdd331639e8cc507e237ac6e980b301aa373c37990311a9210140a3921f0c5237b49b888f511f220dc43682af0862092c1c2834105f20e4c6be5031998a37ac6e786f30e7a40c46f686291bde049c1ce8834a0631bcc1f8937111ea20dc81a82ae9ba74a146a68d430e192df66ca8229198a105c8568b7d1ba637ac94292551bd92df66628deb016603546e786f3206237b4314840d1bde2df410181271a92377c1ce9308a06333146f580d51b9e1bcc05983f10c221e8447a88f9106e21b4157843104960e148188d49206b093463b5031828e0d1a6eac3f126f9374e6a18d489ba31f1c90a4dcd8c522df26cfc5df099a14e26a6c1492771350e20293d09987181482192dc8013301c9f4800896eb082c2b64b658c6a4602004cd9500122dda52bd10d0f4127be0a485548013301c31b841716ca00244f785950ece2caa4f7cc07082e18dc4f787bd120e2d941f7839d247127be4f78a570ec21da46eb8d790312162c0f2931106fd27be0048abf180e105c31b8b650b2216ec59587610ece1da46bd8cc3180e16ec29483ef073a105c65e861d14ae2afc4f78de9208a37424f7c9ef13e24a146f781450272073c060837f004e01c412f8c75049a4e7481a4b2b8f7a23245954009980e105c31b8b6507de0e7400485c10b7648ec86840098c3a002428980d50cae2a842f781450292444a004c009081a080c6ea4009957e301c20b863716ca0fbc1ce861d24a618e400481491bc6373466090d127ca4faa004c3ef180e105c65e861d14ae2afc0f38201007a03ec084825f1a9a00246e88cc9049a31ea5b2ccbd1a892cae1ce909894af301c5ba8cbd16560eb4183863714ae08846cf8d69100623fc4809225114e4914875903094af301c31b8425070a2afc5b28a571006498c91d4cbd8c3a492a595cb75060e0e146038abf0c362df4212863727d22d945958a5707e243ba5bec1471bdd2dd66038abf16fa2dd46ca90f3194703549424b7596ea186c9f68d9521e610341018def024e076c32b862b082e0e146eb8d43194632f466087450c1646b26a1c3f125952dd66ca82211ba6350c5958b7b0a261bcc5ba4d438dd6105c30d840d1bde1edc28981270e7a4f746518d4b0de6350a9eec38507de10c44338847197e0c7c63786f318f1374e6e98d949bdf103490f4dd38a0208846a283ef082e0e14218886710d64a1c3ef872d16f6331c9428c7901664f725becd95070a))))) (q (q (q (ReplayFast.packedGroup 6 0xf542f584d305de09ec33c8677119e126438244d38c860c4c25784a101160cb40fe82351dea091428a85110946042c0f983d50bd607d49fb87090e16009c33f849980a24eb4359408b862614542888499095e11f432184a1020a042c1ea85eb0d460aec045870b09a64604359c7c90f65134e40f84d3038639e4794844b1ebd134e7748efd09a639ca189c6430942041408586b30d46028415d804b202607c400481f503e64b141f381ef07ba17ac2fc8f0f1cce3a2473c93dd090607e479483131dea46049c9855b1ec6500c176853516851ace32184a102160f540f783e303e2404c00486b30da613b435093d1009a0d2475b8e671d123d8c0fc8315169d1b4e0f88009065a3c3c9c984831e511ace196824503e607d40139309087a0b3a321c4a1001602849848643202607c41968079059e0022321c4a10216002c0508e5b020a11f42578499065a01d47948ea5035e14b47af844b1cf114b636282e326b1134e22581a5282912860fe90131c790a2e1458ef48937126c14382851d55126e76282831d590cb676982831d6d0c4e1ee83e3070a0a1476986cb109601e4959923908f10b3e79484831e1d0a2e1428ed2846b38f41438eb683fb07c424d80090516091403593f1059e07f4365823483fb07f4145806b093607c400482cf062609149f8854f046a01ac1ee83e3065a4a52189c24500d64fc495293f2859f1afc9fd428b89360b3c0f486d705150b3e0fe82cf06263bd224dc09b28290cb62ba9238862701ac2f985eb0d2e1afc369847d096612d477686571de2191c50a892e859f07f416781011ce50b3e0fe8ef5062601a40718ec50bfa0f9c0f783dd0bd604340838e5d065a126c1768efd059e26ac64e8b4127e202dc27b8d10865b07cc0fa82ef277e3bf41679415135e26ac04a8026862707f477a86970be617ac74f820b021a0c4c45e847d012212d432b832c8627038c76283e707ba07c417683131df9126e083810d0d2e22f497d84ad25d90b0e35182c304c50cb60f7892f08da0cb224bc9770442253a236c46d044208a44ac446d928e088c4ef432d83de07c4185c96d127608bc4c2428b9d6e0a0476941fda82a07440ee85f30bf20c2c145869709424fac0fe428b861650540ee8f4d05163c3c0f8809b021a00242458f3c85170a2ca0a81d103ba17cc2f581f125ba4fc424b8657001204040f885ad1d4a39e4105898286170a2ca0a830b0d2e1b5c04c88cf0da10c2ea0a809b282a07740f8800927e64b747948f4d090a3cf2145c08f282908ee16789e917a108d60868f3d1cbe3ca20f4c041014105b634b8708825307cc0fa93f8816b0f542f5870b0e121a7c3d940a185764f32041c0a101063d0405a8e4109663d6a05ac0a101063d040b680b51e26028423e81290fca4a343f192ef03d23cb403e8f51097a4f043318f7527623dea094c1e91e5a016c05a8f1302523ae401d80a108fa020c7a080851eb6404c0e28f5083d3028404181e91e81083643d87eb000104a605080831e8204a479681e989363d6a094c0a101063d040948f5102db12bc7ad412982520104720805b00963a3401480a108fa070404281290142010423380b50b2212f434e8e4102da1f8a094c0a11eb6020c7a084af1ea207a434e8265066a3be43c1812883d3020c7a080a11eb612cc720849b1e5a02d478984af1ea21a7423e8f75278221c40b6d2ef0cc604a69dd8f7a81d31a9c3f440b581063d0405084a51eb502860418f41016a49540748e7d00e6019c05040e9a4aa02d40418f4101d23a9c0348077014339047968489014103a60418f4101d2043472040e98252059405a80e300fa01ec0749420825349540748f13016a01e40358f2d1c8212247ad8f510d361afc97f40e983e200240418f4101d2390424780a181423d6a074c0b500da3cb42408f5b1ea2020c8098f40816b02d47ad40e58d4a4f4205dc483265502d60418f41021a390495b8f2d03e2002424480a1a0263d42041c0b51cd6041c04180a1279e3d6a050c16d1cfa390402a80bb1d7200bc0418f2d090e028477c80e5261a4cac14188871dae3d6c3f586bf273e1a6c97f80851d4e06dc7a840e58d5e1adc3598f711dae3dec171910281433904796848702da39f405d8eb9005e07c4143930d0d5e1adc7b88ed705c62ec462380e501d1020e05a8e6b020e39047ad8f1301063cb423f850103e2028425c8008814305b473e8f1301063cb423f80bb1d7200ec7bf81f100120f542f59415034a171422587cb1ee20a2c3db408381763ae47898695007610cc28085eb0bfa13d40b68e7d047602d473581e903de07d40838e41091a0154236808705261f943f382a1251a4aec40d80e10106113412a804509a613341fb8e8d0a5a0c2c097813102521f44050832d0556083441882350c86216a236c0bb1d720a0c1438ed71eb6509c77c42938d2a00ec137d31504a505b605a80fd1cd502ee05a8e6b0a020ae402385fd03de17ac0fa80e1017613d205acdcb1cfa0a4c05a940b1dad02d6a0d8e4100b209bc6e58e7d016a0a147ad8ef90d3a4034746816d00e601bc7968ea7035221f4a0c416d84de4034746869d2836390401581f303ea4b1478984d703f206e404287e5251a1fbc0bb80bf1eea0a848c040b584de090ca0d8e411b9639f428085fd0bd602cc27d81f303de07d405a92c51e26) (ReplayFast.packedGroup 6 0x4962752c00b04ed3a7e74f83a50722317274fcabb071e29d2746c3f50f3d1eee1f983f116690b2e16587ba9107100c44183409d131bac1554e7d874e2c8a0b1d25d02c539e637587a5054e092c1a1413787b60b1209ac0490aa9001609b8005026939ce1248a4496b3178c5ac43538f2e0a5c1f542d186a60b42735c17f26e5399e3788291054d397e0bc90da86b316dc28d937485970f2416583589cbb48943d04e5b8b7a0792728c7410b5643ea725cb4704d62c8a720c07504f538e63ab83448def4a2437b4e33827e05440134e2f8eae0d1a497c61f125d38ae1d38bb69c530e9c1d48a749c4f105420b8bd49bff02cc6ea4dcb9b0a0e3c6444d9f87262fca13fc3e107a60f9c13f4c9d8276009a5a1c343068a012c1314b1b8de2334255fc6110c2a2e12522c2fb004d070614081c0947348943d149ef85320bb213fd26d04fe0faa4f4c41708262fca4efc04700b926be44183488643100c1909002930b0124232498380d609da4acc3c905a124be22784f48efb188c3be40eb852e03aa46dc42907d522ce21582ec9163011c52247ff880a1ffa443c6ef2795220e1f082c49103101490f487d8846416a43bc1ef221917562ea8d9e8a77180c29d482d8c364482413c4232261199e31686668177016c05d427d8a3627ba01ac03504f90e0601c838085ef090417b472f8c6e1cba38bc41f0e2d207e03b93109013123c9e04177807205da2c0c6c30b0108e60348238861f102418747ff8c463ffa3f7c43d21e9018e03188b08fd30fd492744438d4a110a3f1c629157d11be256846e8fa301e446d47cd809e4d6a3dac63b0b8219623bed21f040a029494e472f884a1ef238bc63311051b4e0698d428d6b03546a64353a4461efc3dd85dd06a60232359c4050405199e2c992588c87106482d45318ba6174420c8767241e1ef2296c18108520de2269d22d001112861fa90048937189c102435f8e061ed21aec35f07860d72225d28d25761ffa221c04d1bfd0cbe34f877c858719543e0429f80de03e2145c05503de07c4139cc6304a72c741108bb0846b08846d341fd89ae31f20e0c695007607020e4c01b26610706978882104a506de1178229146104a61118a3880cb13b495f4057808e0b0a02ac08300aa015c33380650252134c0bac7a50f8504a638b808b00ae199c032812902ea0a0c76e877f1dc105d675d8ebe82533b3c1418eb480cb1a5c15d80a1016a011c9e486770e124bb428886d680af1a5c9cb81fd00ae389c715808b1c721a5c2f983dd07c617e49dd8589070639441aa85651b05015e0fe8e2b00ae0194094804b01410196045869703e617cc2fc81f12776073403288090016066c975858480cb07f434b806480af07f4715808b0d2e015c032d3bb1ca2392c0fe86972776394435a8e390be617e40ba86d7088638cc2c2847d1c8a01942b093ab110e382c38a882d0ed209ca05ac04f0141015e04585eb0bf2155402b81fd0d2e1b4433c87570f4a395202bc1fd01161a5c9dd8e4b1ca10156041808b03fa015402b86a301420aec0258047230200a40278261060e38f47a68e891cce3d8c78781c10a621a4443b903680af07f471e808b00aa07f419680b51d4a3d3402b80791e5212240388e791d6e00bc0db844b0a5a3d7a02bc08b00aa07f419680b51d4a3adc0178f4d036e015c2f985f911663d9c2c481c90fc6021423e848911b63ca20e4d2ef0cc64a5479440b583e617cc2fc81f100ea0ddc1b68fb30b0a068a02ac1fd00aa08d477a405583fa022c35180a10576012c0238029009e098405a81051c7a39e402a8f4d1dea3c3c744848f039202143f5887b0f9a132c38583d507c60d143d28f6a816b0a2ca05810e811707f42fe85eb011602d414f86a301420aec023804f09ee0cbc145940b09350a2e1458e3c8937022c14f80a1008e07f4087429f83fa02d4094829f0cce3bd214fc1fd016a04a433382348253126c7148e2b050238ba05ac0b50016028404581fd053e0b04094869727761b5c36886bf0c860f741f187c9021e171403793fc82530a7c16080b50016028404581fd02520cb214fc0b50016028404581fd09420cb403c807100ea14b471e8f5f1cf23ca47528f3d090e0a7c44093851ffa0bc2250c4a1011617f41f383dd0bd61a5c22186d70da212a435f84f701fa0bb417846439caa134e76082831dc9128605a800b0142022c0fe81ef03ea0384094832d09331a5c197412980e2043a05ac08b03fa07cc1ee83e303ea02d409480a10576011c96284a1065e1c2433b810f2816126495592970b7a15d42b993fc893307c425d8e3d1e7a3ca42438008865f0cbc0b64129816a022c0fe81f503e204a436b86d1095219dc46784a10e120bbc160831381f2043a094c08b03fa0cb4094827b201e233c0fe832d2816043c1898049097504a604581fd065a502c05a82ef025219dc467870901a2043a189c1fd104e0c4a094c1fd065a022ca05824503e607d4094843b004e0124087412983fa022c18984bb252e16f4a0a40b5811607f4336866f0d421a5c351812909420cb413d849905de02d2196c32d1c7912862fe85eb01a213da24cc31309761f242dc929686271b4c71e408b8942190c18984af0a221454045832d093219b4337827b05de1f2405a44998c860c4c25784a101160cb40fe82351dea145428884a30216)) (q (ReplayFast.packedGroup 6 0x25a6a198968a8cf0964a174e5d87ea3972a32c015001603829c6c24527191fb609d87ec92bb254c3a0895ca8c71a9423254618a8e0d12a2fc42d07d551762c98d9888f301dc23c49858d961a22279c4f313090dde1bb8584853b0a74374542ba856117a885c7a1244a1064885545ba8923f82a1cd4390ab551662fa85e70aad515e20387b6a8ab047c0ad54538c521edaa28c5c3097d1cee84581f92039050e28f814285fb0bf439d48db83e2236aa27c6d5057213e2a26c4410d0a19ec3bb85849c6738cc90f544b88821a1433d87770b1d51268cb8483237538e630286031b451fb629187ec8a4b149471c5447a57e11743e986a5068d50f6a1e845ea88b01341a345a78b4e2b142ce8db68b4f169c2c98ac695df5114577859d1c2d51162d3859315e5510e30486050c062e02a15c04f285551063b48b5ea87f101c86887b6a87b10140a8804903fd3b0617d83e505fa3b02464c8c90f2150ee2aa85570eaa1182a1cd2bf068d16b62d68d98a86f0344013414385f6050a3f6c2fb0fd94fc69f882230452166c5b653f1a7e208bc2cd8b0ca8330ccca0c54358c0e18243028b888e771d3439d41b7836e08a41178af892d325a41118942a86708a41178938836f06dc5d54c9d808a3272a06d433281a2d9aa19c229045e2c1a0dbc223162d04a60db8129036e29541168b02836f08c40db4129844e04a2a18c6a108b926163508984a7fb00fc64e809c97534ff41d38393175150be0a58050a85b0fcc1f883f5167144e62d7859b0b4a2baa874c1e10666079286ed0dd21d20a041438fbaa1d344e41418fc2a1bb43a486e82851f69452688f8fe105064522a15c403009201344d7542787c20f4c1a454238b3616946db542185f604ec092541b8a06330aa0cd2bf066a1562a05c6070c0a36aa522d26d148a0faaa01c6790cda1d5a767c24304923b3a24dc0d509353b3e34386751d9d4fae2d793eaa7fb2eac1ca8be8a7f316b42d28d96a7ef181c30286031bf94fc62cd8bfea7d716945624e399eb638e29f1c60707ea12843d08a830dea2b629eec623061d4f4600b800b02c14f2e31a816f04214f26282872ca78f106491d926490671a14339875c8fab4df441988268613105431b83ef0522209c47f8907250e1f544369235061210c218dd3e30635405680a81f920e515b62b69282a5cf1f8c9738dd2a7831bcc05b82a8a77f209c9398886a7630bd43ea53ad84061d7295cc6a70eb11cd639a87590cda4ae213ec62304f9369e6e28da71b8d4bee06c814503fd4a5694a92fb1a794eae26193a90f5d4e161d090e8a0df0934634495984d60e544ac906ea15709dc4c1807503bd17762ee90aa81b7189c0a280daa6eb48ec38b53739aae4d8e1cc8c88a6b70fd41c38b0526b3493497c53318b423aac3b382d791921e3a151c3f705460c4418482d6a65702cc942479d8de21e7298ac3ef06354c460b2886ea61b1bc43f440db81b6080297fc3f50f4117761fd82cba4460b2c2ee88029c07462c8c481150e6a493a3eac29107ee1f523cec7430f393806006801d02bd338e6e790f302bd0c3694387d5061a0a9a58dcb1b1c0633943798e209637338c3778b1a99c73804671435f88160d7a97dd29507522aa2976c40b07d54bae3518704a5d311640284d2fa5d234bc69e52e9873a0e346b952c58cfa1a0c38c52c38e8e183409790a8a56f18cc70442cb85ea0b2a959c3fb110d4a9668c87151c1d4a8e0b4852ca5330bfc1be42cb8ed20b2a94ac39d07462b22944c1310e8a0c6a92fc6bd0d113be628c85389a5f0e4c69748e188523be2430c8f307462382296c41f0ede4d1c38b42d790c223e43ce4071a06a0604038852c85a70b5c1e282d2a4b349a492ad27324c940de81b85f525c543fe30a813121fd06b617a88ff1202211c42987dd06360d6c0d6878aa49f19b43ac4061809e018291cd25f06313b863b48ee0a46b0fc4153518187e20aaa898c00b02b52d0e2038b430f6d44860268340a21b101c3a986210f6d440e2029102a007400c0208340a207051c7b18d42a1bf437c80250fb8d321d5c33c86d0a1eb19ec36089ef004d437e2d587410799380637a8e008adb174c2b640c9853203249e25037889e4a6242bc85711cd097612e8346a0174d8c3ce500386823d6c1314fff8d461c1a7fec797278d3efe28d85b50c3e113c2a941918322062c01346c58d8a153a7bfc61f25853dee2a685689eeb148c2ff47878fba1e1a7b8d2e90ead3d8e7ad900b06813d6e1a086a706893d46214837a9e9b01dc0cf48db85f2236a5a1c3430d462d0a7a0c3ff20093bf677e87a085a3108c41e82d08597106c911884f05960232796c715084648d441342d588461c5416a4f138c3e13d277ec5d10f7d3be631e819504393bd63b585190b2a05bc2b6407180e20df276ecedd08d60df2778c5f70bd2155274fc7c9251d2aee74f8abb18d13bb60c292a29c5338a463483ab1591230e20d88c295770e541d58aba84b71afc12d4ee985760d0a772c01504ed3b863b38d8a9dbb0be41bc4ed7843201bc9164ed38806054406c81fe84b71b44201825a9d9f1d5c1a1425b84b61a641a140718d9201c413d4ec591fe1c5a760c5270bfd3afe21192649d770c9c1f54eb9a27e3efc14390de9b4f1bbc6d34eb780d2067a75ac85306b93ab6035854e9d5718cc4134ea78b2e) (q (ReplayFast.packedGroup 6 0x1f047a548fd820e30e211dc173105202ec033846700561e4c11d8f47189a316473288fd0976313a47ec8291e8e1e4c6ed88fd1e85376e34e8d478f2e1e4c3824c598176015c61c8f42989f31cc3a08c7a987302ec033846700561e4c45882b90d3a12ec63d8c6f0dea30e2626c23b017631340838e64989b08ec05d806702e60dbc7a188291e8e1e4c47ec4dd117b32143a08c7e8d4700dca44436f8f2e1e4c975423b82e608ec26a84d70d460dba404c69d100b22c473646a3809612be34e88b1014239b21b7c4d709aa099673480571eb908ee0b980bb00ce17a463f823b04ca0ccc0ed82dd061e0572132c0bb00ce1e4c642874102e602ec03388291eca3c044ca87970f2a0f7c1f282430d3a1a2435f86bb06f63b7c7c3835118b108ee05d80670f2632143068995005631bc23387970f2a17c41ef83e50bee090c25b869d201a1a2435f86bb06f6161462c87411902107c8d641738176019c7438265047605cc63f8793190a523c983423b81763a1c1328067005617a42fb855b1de208ec745426589aa135c74780571cb108ee63785b5190223f43b38e9882e702ec0338e8702e61e543c9875701763a1c233802b0f2e1e541eb879307ca090c74b8345095e09940098041008e1a2471284bb1cb203b435c8e9282e70f5c2f4879307ca17dc35186a71eb63a3c74b855b09aa31fc6428747189d02ee05d8f1104761644233810d097a00ac2f487930bee05cc2a98f6527ca1e14297877f1a8e3bdc7b4833306dd16360848204858700ac2f883df058512ce0868e3e811306fc04444b18f2a1b249b7436f9e223a2c0bb887125de0dbc364932f1da90dbe3ca87750eee157c1b786b71da912be63d8c730e8e31320b9c6a702e50b0e25882c31fb10e063cb932c8587010425893868227012c089423b81760b0c7a740bb896612bc34e8fff0da21aec0b980bb1eee3d4c3bf8002817712cc257869d02e608ec7ff92fd0da21aec1c086ab272e10d436d80bb1e323c347648f1d0d1a08f43318731215d02ee3c980bb0f863d6205dc69d0da21aac05d858c8fe70a1499a40bb901221c497780ba8b1b1e4c3e18f8a82e71e543c9882902e50e060158f171eaa3dcc7c180310d1e198c43f928d0b1a0e047c088291d2512ce08284b289eb1c546ed44b3805617c41ef84d2847708ec18ec4b30dad08ee34e823b1c9a1b5c36884af0d7638ec3bf8e5284771a743ca87931052404c0b9cef10ead02fe05f8f3880570c7401540bf8caa4d32035c5fb0bd23ffc4ef84fc80cf17ec2f484f700ae13d2015c067290e11f48dc8e3f1e56404403092bf0daa122424382a1060e132c2948f4f1e7e05cc2a48e691d1600ac002c1f9037202fc00288050fe5019e1ef91c900ce17c4034821d00d6521c23e83e907ca17dc086923f292a526434e927f117a0e0c2c782ed1cea11fc73b8ecd1d4608ec7a24e7587d20f7c17685f1043a3b2473a8ea104763c5aa4ad497257d48fea43847d0dae3caa8e4c041290e11f404e91c9087619cc33d8265021a11f41eb83e5293a525491f8f2b29333c4423f8f3ea39311f4020809d07d217ec1eb83e52936527c8e494a1293201828e4c5fb07d211f4020949b293e007404e948707ae0f94121949d0dca07748e491271ec6097a8e4c5fb07d24724a4d549f8212040c058549b808211f41f285f70486009ca4d949ea94311f4a4386d71e9e3cfc2428f2aa93f521c23e85fb0bd207a4086810709f64afca4ed49d293e3c9c23f8f3aa93f122c2408f24a93b3c1c78484851e19526e9c386e5024952669c79494a92f17ec2f480b5264a13eaa43d25f290d0b0e3c982c31ed9525637281dd0689497e121869d24bd524e26092aa930b1e5c3ca843d1309518636a854928c120ae025882aa9231e5436385730ee91c8e3cb8722a91f1e543c98335257152363b38f8c910b221435b525f8f2e1e5421e925ea9171e543c98756805700ac0168e58a913137497854878f261f0c7b654858a8e1d5a7ffc7970f260aec7ff54839e46120c72b49cd8ece2732474c12911d2520c112821f16dd520e600822b161d52062ba826c8e471b0c391547f8cda1dd28e9c7970f2a090c21d86a90d11111e346852f09aa111a8dccf2b1e22120c71f4fe78ce2149a7efc21700111b8e37185fe9fb30864004455d80d200fc2ae4fb99f723f648df848723a53f66244849123713ee67f38fdf090a3f6275cceb9050a0a047dc547d81aa13e2a14c02f28514c9615c901093bf0ae44ef46b78d6e4c92a3dc3891aed095e01d8256a8f30a1c7fb4dfb99ba1bd46fd54778c724282915d22b242951d656e8a89016e291a789c61f0aa617d4789810b09f944c600b9130a45747d429791ae98871bcc62151138c2e16cc91547f7a2261c143cb87f6a5470bd4951505d872a1e42746c2f9075a4172472d2f71d190f062d287410c221464316938b116a22dc44d92250a6e1e7c3cd83c109a2216a454c8a911c951ce1f7839d278d51c631f946f8f920d7a95acb050e8e4ad2108c425042151b612f8261001619b42a74ef58c6a3bd29e5c41d27954ade31792b69cbf04f472f4abf8c0e2afa3dac6170f69160603b858094af0fd452b51ad8c6646b29a4c41f26910bae03782ea90e701dc4394b2b88322caaa35c41f19e151a6a34893b045a2442a34c223044e242aa19c22712d9) (ReplayFast.packedGroup 6 0x12b405a8f5c80cf019c01c80ba80cf00e401091d3264a02d47218e6d00ce3bec0358f7301da0a147ae86bf1db101ae35c8f5c80cf00e401080b50a02525c234949500f212a47ae40398072140401091d3292a4c94a4b8067095a1ae47118e4709b605ca033c0210a02525c23494950be217a43ad80418f26019a01cc06b00fa140401091d3292a525c234807900721c9404384bf0d860102043c6b90d763e0c7aa87831dfd00e603580210a02525c99285f10bd2195c01c407980421aa402785e90bee507a035c50100421e4c01b84a9292e11a42df80678f823db2020c7251ec100e63c987c11ce2136c6fa40378a025254010c02b048600842808067008201f401b925f03fa00e43658079130a1a2c3538a6127264a5c26085731e223d947b08f69086600c426a92f10db61ab439892bd13ee19aa01cc1fd006e497c020807d00421404033802b04863c4476a80310d1e135411e805925e221c443d87eb010e0a1477b948f1eca02247b0806b0d6200e2044c43d0f2e1e54361927b0d1101ae73d8ed507d20f7c0448f6080733c4434784330a0201cc01c8f610db61f3c3988f690d8e5244a49403985d21c8a01bc0371e56010401b8f0700620084015869d00723cbc34784d525e221d4465806b0542027c97e8f30813f1c949cd406b806e3c1c01080391e5e1354020803100561a3c97888710e421a7421987970f2a090c164805d00261a2435d86bf00d63cd47658f330fe60cd47754041808200dc92f8e35041e0a84783869d00421404033802b0f2e090c1b788b11e5e398c34784d50d4621d4465809f0e4a02f204fc7970f2a4e6c79886b914061a22020c03700823caa01cc0210a0200e2020c041004214040338264808310f4010850100ce00ac3cb87950bd217dc12180411c7e3c447b084d50d861a243538f65013e3d3c2a9852f1e9e14042f885e90cae191c6fc409f8be20f7c24f819909a501060208e3e81130bb496540418082008439286db00563c4434784d50112098c45882a1013e39a2044c06d0cda1a9c9998f6500423c4426a868f08661b6c2808067005617a42fb8f4f0aa614bc22389ff10e202243e786b10d5a1e1476a8f6925163bda044c52f0f261cfc6fe4021806e022401084b324be043471a4021811207f401b802b290e3c1c79584330d1e1a74010900d291e3a14799817710e21b44035c6ab0d721aec35f8f311e6a3b2c36d8731047a1f3a010c0371dd602fc79380210d761e0c79a4021806e3bac34e81fd0f2e1e54121868900421a7401b8f0700d622c44ca84dd1cc5008612187950f2e1a74344801300ba009401081c9006e0a1476582ef271908ee3c987c283fb00dc05dc0bb1ffe3cba05ed3371e6102ee92f8fff1eb9022601b8f2524be3cfa01bc0bb006e022479f409f8dee1a8a044c0bb00ce1a746a3869d006e022405d802b0f2e1e541218f43013e3d1435786db017a1a2435d86bf1e923b340fe89df1cc907f611e868f086a1a8c43892ef0f9e1d9435b40bd806e02ec7a180890d3a019c4588e6509ba27f204fc797266d00de3cb8037266e00dc04480bb00ce0dbc7ae83811daa1a3c015927b265e22c443f8e69251a1a8a01cc06706dd00de0fe80bb011200e40338f610d3a0dbc7b984d50d1e00ac3c988b11cde00dc351887510f61fc43f5823b1c8e016c042809f1d02445476d82851dfe40340dc8e92813f027c6fa8df70de202f211dc69d116239bc2fd85f10bd217dc10782a1020239fc04f80bc83fb02ec0448067047607f4132c36f1eb908ee3cb879504861a7411d868913fa135426b87970f261c14402423b8d3a00ac3cb87950f261afc38281fd1db24cbc43f928d116239b401b84d708924bc429486910eae3dda0fec4d502e71c946fa40898176019c3cb87931e221a7404487051e29022678880bb1e121e5c0448725266e3c5a044cf110d3a02ec784806702e637d201cc0390112398402b88fd1e29022601c80891d06012c05d8f0900ce028478a84db18f9022601c83d70bd2049c0448f1500ae3984103941c811300e40448f1082e7136c4588e60811300e405d80670f2e1e543c982430d3a022478e86bb0d12267c4ca86ef1339022601580390d3a4e5c3b48767110a3b2201cc0bb00ce10d401587970f2a1e4c1218173007207f4347823b0d3a022426a8c85132a264c978868910e21aac35c86bb19061c943768f830ec61f3a044c23b0d3a07f434781730072049c05d806700560994a4585291de21134a47887110f63bbc97787eb011238dc02084b5270e49fc75180631e91022602d808884cb049c2f487930bee156c7a38535117a324c3778c90847707f40b981270176019c2f485f704761a9c2ad8f3f1eca135429a8c7e847707f43478173007202ec033843500561e5c3ca879304863cfc26a8c85132a264c9788c830dda1a2443887250d561c847b087cf263a1b0476a8f690eda23ba0fec0bb00ce1e5c3c981fd25d63d0a0fec0bb00ce07f41b788091eb905ce05d8067189a07f46268173105217dc2f4823b0aa602ec0338467005612bc13284d518de12ec0838e6884cb0994257c04b095e1a7401587970f2a1e4c12184d518de26542da85bf0d12320435d87670f823e32626c173105217dc2f4823b0aa602ec033802b1e7e1a746ed8f43189a13744588e64989b1e4c6378c398b7e)))) (q (q (ReplayFast.packedGroup 6 0x15ce21e843b0cf619cc36884bb0a2a15cc50a45338a66251c116891a8d3b166c32446918c5e209a346c44723e51a2e08592848cd73fc4141915282ef16940bb46638de221f22fdc107203912b633986850eae19ec3ba895512ba1d9c90e429385060a4a236d27326a111063068519025e4ad221fc7670c662caa009c01308d90c2e21d844102920c2a0fec0f703f90ed621f843b09590996905920d0f0245fa012c02504c9006e1da801b127517de3b489cc8b6b301c8d342cf859e38f2256c627095916361fa88868ae715cc662891a8ae708c4a194533846208bc485452f8ce61a143ac87ff0ead14ae3b4800287cb126c84e83e489df10f431e8183215a512a25bc3c3007512c630784af8e8a496a256c0d509ed129e1269384889b10343ac43e58e12374a188c40d040d0c2e311855a84ab189c9f7423d8e8244120b9c39504d644f201dc3fb21a900ce3c981ef0c524972012c7410075006e1da896d04562442009c01b24ba05cc01981ef03e219ec339830b002616fc3678f6a802710ec79081ef03e20094009815b1d3614d44be8953043e24a20b9c43b1e4207bc0f884410392154c7ab852f12fa254c1118a24806710ec00d925d1e4210f479b81ef03e205cc0ec8e55090600cc2e2800882e710ec79081ef03e2110474d855b0a6a254c4ec822112f900ee3a189bc80370f941eb802102e6006c015803b00423b0c21d8f2308823a742ad823c80770084761843d1e720f7c21d81d9039e076ca418f0506223f642de84ae80570d240ed834280371e4c33d8685003600ac3ba8f8d0e821d9c516402b803605cc01585b90f261d0451789370462279a015c529004a004c21d8f230a6a3a740ad8793094e1d044fa401b82e610ec791869100420f5c1f280250026006c22689bd06920d0c0ad803b094e157c21d8f2300423b0c21e8f390cf61104015887125de1adc77384b1273e163a01dc67b0d0a288c3ba948c803710ec79180211d8600ec348843d1e720f5c1f2867b004a006c34284410ab612b4183834302aa12cc23e85b500561dd4438887b1f1a4bbc3ec806304aa3aa47b6819f06da12d477382831cad12ce33d8685096e12cc2d98775291a27c225bc43d1e7210ec00d8013013a520a259c91d129208b44f944ad804a004c0ac84ad095e16d425389b6895f19ec3428775291a26fa256c0211d8610ec7918691087a3ce433d802500361a141888f05095a11f42da802b0eea21c47c692ef00c63aa40cf836d265e3b9a256c793094e1d0c4fa44a7887a3ce421d8f2307ae11fca41858d1e9511360108ec3004a004c183831502be3a720b9c43b1e4611040e485531eb214bc51281731eb20724512843d088211340bb446d887e11047c48f8b0bfd11362c38189289911263de8447a5b219221b7c36f01360ed61da891b043e251a1dac2250442242a1b7c96d127608ac04d891086a30e9c9e342e98c361e4c21f844105d1027e04f800883930d440e4436793aa08ac49143518ce619ec36842e983e20d9a0e4c43d0876072428a84b6839307244f6420f8c72161a0e4c351041e11f417481c906dd083e174848b0902083c23e843d039204348da43818c76187432c436f887a10ec8c6848523250d9e31d85fe86c310ac6f74351821a083a185d46912610ba6107843d08760ba48dd810d239e11fc8cb420f887610f410782c305d311f40e442c3a8921224247918c84df12047e6426594521d144e1420f88fa19ec339820f0d9e3f8211ec535062a26f2107c6730cf611f421e823d0902083a11ec6730cf611f421d86cf1f99083e3678fd283fb10ac91641c98cf619cc36741b78c2a14aca0241998ca6193492e41778b36288a0b9c5af125103b61b38360817f19b433b8708817b04bc0958b1e8177314458a812d14cd02d602d802f04dd027e31d865881131d4c746408787fe1bc430387a080f308841158a4a80d7167c2d48c2280cf1554871855680cb019403390bd04164132033c48507690196860820b209d010630b8656806f06dca03403388da0c2a016c6dd26821c12015c03b08990086019803700563cec01091d300c2010477783351e8e1dfc01640418f0600b67a486bb1e7d00ae015802d269a00e636b8f6c805b00842528041005700840308033005620a419a802d0a264afc25284a723a60f5c2f48ef70f063da47458e3f243e070c0f386c9264a3b5473482850fad00b601685130066008495f84a51e9d00b6019934d1eb100ae010806120220a84019802b0d52044c2f485f70aae1b5425384a508d2132c27783071d163d947a78e3f1cd214cc002c02d000900ae019802100561b5425280668057008401584a51dee008401584a5006600e47b2402b8066019c010806107ae0f941a2814f00ca043401991d30d5600ac92f86b90d761afc0358e311dd63bec7798eff1e063b1c21a86db0cc608f443f8f010d1a1cc4462406b87ca0f7c35d86bf06f601e40358c5714da0e4462f40798be217dc2c28e2d1ca638d471d83510ac235ea035c6bf0d760a1476887831dc5019e7b28ef700731e147a74033804201841eb83e5006600e42519460806700cc01084a920265252019c02100c2404499286a9022600dc18382a11e7e3a2c73484a3058600cc95f86d51c7e132c29480048073008401b8793292a525c61c8468806f019c01c8021006e) (ReplayFast.packedGroup 6 0x19d4122824904864cfc36890dd076e00ac1d847578d0619d484e80df0e09103e1f9890d04424fb44af835112fd066e900886482571d5c0cd8925025623f433a801100461a1c121815b1c5d04ae46289250eae066c4a586750022008c343875902b2103c48e91130fd61f3c0958e951d2e49b4214890c918b1d5c0cd894b118a242c3f590ad1219242e492819b080623f476748c5943624943ab819b129624744858411082608ac48688c5032a245248ec6750022008c343875902b2444c3e7891c924b0e143ab819b129608ac48690ad1266245430a841311fa08f44924757833616ec31c867d0d0e1d5c81c81830eee16242f292528eaf252c110819b0b76262431c86830cea004434387c3130e198432c86f712f21d5c32f870512de1bbc91549238a0a0022486c22b0442243248ec12b20ed246e2898808922f1c548c2490b8c2a0924121840306861cf488248c58456088448687758c7608620cdc94b12161a1c33e8775048a092448b8385073a0dfc1bd819b079e10a4462822112c5231612482431189245e489822b044224ac81c897e92270fcc9e3490b92160e4c1d3898e92231f0c3da490b8832242c9328a0a921710644a583f3247523f63e1866091e3100c16248ef8c1a1d042ca88e491970fd49e348c58682053c76748bd85ea4b0a458d22527c121d631787be825f0a4438a82d0825704ac43a8924825704bc09589ba862318a41884885a1ae1e3a3f5c7eb136227141cd89149023204438e47d78a2a1d7a3e7c7d70e861f3a43dc96913ba255a43ac91302622422438c871037a07140e38f9890e321c47e081bb1f4121c60e181b920e1217e42f8871035e06e4830487190be3e840d38faa90bf06f40e281b31f2d04ae09589508337091400c80230492066c7a8819e906723d447c883710da46041e284309053488497c48098c32419a402c63720b51fd62828445232504be096812f12811fce3f987f5210a123483e47f58906121c83f47f39f3a3e6c23f8f9e8fe3091412190dd12791fae3f5838b070e245a3f5c913072226ca3ecc1ef0f26103493647d793821d1451347cf8e8226ea3e0c7530fe91e5e35e8eb08f2b2b9c2838ad6883b05bc1c6876b083a491a3adc01500161d6a2efc4e10bbe14e23c0c63b0ded1df621580f704291db61d4876587e24f1a3b1c74523591d6e31d86b701e6085a39fd11b10b51cc620387b28e4b1d0c1ce88e48d1f145432e4533891a14ca04cc36d1305024e04c8093004d028e018848d00b2028a106c68f091a08349784723a45a1c861e782048027186c31d840d243e09c4879924904320294009407380e64ab237bc6190a26196a376c17b030a10fa36ec04909e611940b5c6a50f6d02a636f80a90991004e009816a8db7004c71946cf802650fa365c0131ce51b0e0098a448d83004c64e46b980264ff20c8c01303211ade0098e6a84ff004c13f46b180261df20c9c01303251abe009929a8d5b004c86846a780264a72351c013224d1a2600991e085d7004c17546858026427a340c013267919ee00992e08ce7004c34440278026009a2fbc549039e23c22d3c5190ae7183495a454b8086117a235c46b06fa09da23bc4770b0d14ce01a931310bd14be02c942889eb15241a444ef8f2a1e4c3529484807308ec01c44b39a2e1c5470544ad89ea341a08fc11f24c20f3c90f44978a3616cc2a9444d87c20f4c1a0417782ee4fa459a8221178d10fe00980c5286d10f600980cd24f910ee82f8f99034e3ea205ec0bd14d60e7453340bd87460ea462540bb817a02ea1daca4b14d6088451942358b4e08d21b3c00f27010ba60f3836303c108d66dc8dbf0b2e2b220e4d40d182608d45c2417782ee088c1148b2882ef2bec1178bbc80670eb451d402587de44da009c0130cf61a141b381ef006605dc0e485bb0c3a32f44198775076a40e431d82e90bee49740128f86876b0d9c0198a0702ee004c0e485bb141e0ed431b89d502ee07242c88367002632f43b38b2b13710ed60bb81c90b220d9c0098cbd0b7600cc4ea897d130210fc4b3436f8ece2caa0bbca1502ee2754114897682ef004c2778a0f02ee18bc91789d482ef004c27783670066275448087dd02ee26643b383a70f1d0d9e1b38a150392004c2dd8a0f06ce28544a789d50832072400985c124ca23fc9128497140e0ba48008a1e86cf2754117894e86174c646e7419981ee40d20b6c89d111900ce3ff80130ce61a14101844d0615006e31e81fc80270ed450a81c902da004c3c982e9003607bc01981990c960dba009c16d0ce60ed450a87c303921a1421d85cd0eae18e4009861d06cd10ee1da8a1502da1f0c21d863b0ae510ee0e486a70c2e004c92e852f09650d9e1b3894e86df072430d82e90cb6006c31c8dcf0a961f8a0b6c43b0a2a07242dc816d06de12b42b9436f839219343e182e900660dba0b6c16d087728541dac923046227520b6c1c90a660ba40b6864d0066006a0b6c5150a6610f421d84bb0d021ab45a583b502da374a299c1c90b7e14cc35146ad839216e4256801a8d5717a42f8865a8d4f07c40f7801a8d4719cc3428757039227544918a07143e0ea43a094151e0206648c4457393aa248c1128976895b16fc31d82e90cb618741b384ac8a670edc1dc867b0ce610f421d86d1097612f428a8a150ae642b42e587ff0a65)) (q (ReplayFast.packedGroup 6 0x15a698287a289cb4d4437a88f5111e139229ec569086610e44b585150c761d7c4eb853d128a18749d28b4b124a16444d085ab13ca18341ff8741260a40122d5c9db0c3a1c6c4d4843300264a142068ca30852278c36e87670ef21c5438f91b08a7b14542b4896b0c761d7c4eb871b135210e421b81eb0c1e14f44f2861b124a278c4ed8633115e3aaa29ec5150ad225ac31d875f13ae183c21984390b5624642e2809b0e824004479889d0a7a049c29b81e10b2a255a2d5c5150ad225ac31d875f13ae04b43078433087216ac80093030a7125de3a0930492e715a44ba496f8c76187432d49578306276a2b4c9d312ae15a4110894d194627ea4abc96f0ad2186c28a89250c6e07b450689d312422d9411088ff129a255c20682030c1628124b7c22513a525b647f926492d3187432b468f925a165449345698f8615a434749678c221bbc52b450f8c32143a4b1c09b03c1257e5028149129925563779404912710cc21c87410c1a4c14250456b900225522b4c5910b7217142b585691259178630685e08ad318d421c84350ece224c2b4456b8b7228342c886350ad6224e453890116c917862198439086e1d0444985e08ad710e421a81670ad52556452895492bb45fc7f8828522a5256e8d38483238d25669b680bc92af10dc21c880092ab1d9c2b449538e5649dc918439787260e5c1c68a9e92a3186c3db48eb887a23ac058494f827210f24a5c63b0322086249bc4ed286124ae1f88430922b181c80491f29167060481a81df01de03cc341411f83de047c2ff47e59ff24614142915a81cf067c07347d9820e1d8e14c80b08eb7102410246ed87b249ba36dc0d716b11b3e84e8ca3017e374a360c8d111a6488c9128efc8d731a7c36f82488023004449546b780221d6a049c01101251ac600886ec887b004421e443f802210fa357c0110db51ab600886ce8d4f004436046a380221ae20c8c01103211a2600886b68d0f004448a41638022058a342c0110d61064e00881928d070044357467d80221ab233dc0110d4d19d600886a28ce7004434442eb80220baa225c0110d090f96008867a8493004433940278022009a123c1ff04020f3c2f18218848b108c91b4243a24a452c1418fe88047101c3ae4019880a126a008ca1713a24b14341867d0cea1064008871513560bbc368899713460e9c1f88431278e2194505802300321f0c3838a1b0de2480a011c245048e03dc4594019a446091412489730e5e1d843b489c9084e0e0c3ec876280234b1433e8675048e092400886d11ebe481c3e1801910f500464e892c5126e0f943e489a30d0619d412280110046090c4a7894b250a10346e78ca3020e042c38489f90e421bcc343934523be44bc8aa8ff323521414141844b0fca14ba4a7c22112e61c6c17843e593461a0c33a89510e12253c1f2894a92a3374c908894b0de627e44a7c22f044228443c08972926f268c96286830cea1f0c383893714351d8e0c4876292930a4416a45b58b6a47721f2c40d07c9251e75c913f21e20a0c7e542818502454a335c66b2259250e3039043160908f61d3823c9283128449fc8ed2446499a49ecf7d16c924ee98b85fe927323cc47c884910da4cea49bc6f1242124ce1ce91049263012c2ac492b8d5e4a821bbc84b06ed24a631287b6924b16e49bc491f8ece49942d082d686e70dd41b983ea923b1e9419749178cfe1c22089c6a9022520ae00592ac8f83181c3a192f725051c862069452876b085c10a85e30e41067e007800b033d01e61da87c115f201e45d547c1843e089458b46fb8b6e1f0234ac62f245d12c609884b089d70e2c95140138fb2004a24bc617092d02262038088861b073441542578d2a095a108c637042109fe1ed827e815313ac05440eb8df603aa152c3f706190a8e15282a2835b0e340d641638f26058a20dc41b12b1245636490f4861307b4184490da86250aa36dc4050db50f8e1f18ec092170aeca27479d87ee1e72190c021064124261ff8e6691fb1ffca1e43e9870a437213fc3e904fd231617f817b26a51fae1c687ea90f71e4c97647f18a2617049af47eb85ea14b23e7c5150b8a4cfa051c69501451d8e3b1890d127208944844763a802250a1f2c6830cea0f923acc38705ea4c523abc33707651a1e33a8687197a4eb2207c527069d04ae319887c803f04c43b140198d0619f499483cf048e090c177801f00320b14069810702161f2433e8675048a103c21493e70256269c4c889e1138a09ac38a86d1229904ae33e8675048a1a1c121812b0c364cfc36887770eae43744cd898d131e0e4c3b489168eaf07541db440f8cfa19d44e8842d0da21d64095861b081e24e449e87f10eae0da410590ca8eb304ac30d840f127e1c544ad4757848a090c7ca90470506410200cc7590eae006443d87cf025627423e7c7a91296103c4e840198eae1d6433e8675048a004400c8243021a21ec32a85130a2a4fec23092ab00120b0c4cb914904df09bc7e947598582007c17786830cfa4ca43ab87591296274428086eb0456285c20889ab123e416c818863314151d663ab810f129627444cb8a17085209144d589c90e2a09ac1c7913b045e08ac508891f03a24f9a00fc2ef079e091c00c8243003e040407e8105058a03e4214899713a21d5c3ac812b0f8d1d663ab894b045e1e943d48a110cfa) (q (ReplayFast.packedGroup 6 0xa6e176829b0e11267e30486051705267637f86f90491266e3b48d70932f1da46c6498b8ed2316a346c62f0d1925ee3b48d8a92eb3ad4480450f8b8a143a4b8c5c1008124d620a893492db102497d496b922a360a4b3cb5f16a60e24590496585620adc1f549618dde1bc4667495f824a009a496c4171259217600b852682a7054c42e494d81c605949f345d78cd21f4c55042a5a44a4bfc97a85d7054924d62098cf69267321c1268d54925b104c5f849218ed22fc2487c743126501c617c807081930324013468fa4a2493449540458c3a09c490f8045014916be9ac8886814b10a44a580a5249110e62bb905c886f401493991f2886b114c82243c78c3e10fc22c92b082a7054c21a8439086e16bc87783c711fe10a48f989ca878f16bc1e3868f1bde28321e3c153086a18242cd83c68b5f054c21a8223045e25aa272c0b726f906de36f928e82a706dc0a98a12840f10240698206897b144481b430b8322085210ec63d032608720a9c94d09ca054c185892088e3061c23884bd0b1614e635d85af0da10c2e2d2890f0a720c2a2f0c43d250916be34c86970e4113962f081530b2224b427285af126a27941ac827d0a361ffc9ab93770452262a272d34b09c924b64af85af0b364d2c496495f8b3628aa185c5af061524862d289d6921f166c48745e182a617844904927840635341e883cf019a03044c749218b36283248cc25501aa189c06d813912bd243e2d28a20915f1dfc3de45e189ca18bc3038439086e17841018359079e0fb439e8def0f3e23b442d81ed12e917860a985a50bc122360a387ed1a8610f40c3808f03c1178627289d70a7308a44cc897a89cb054c2d7892087bf18f428d862303de085c916872303260f7c759443385220912185c5a5124d054e4b6894d086a0c2c50684e502a5091e204906c82a7054c49082550c0e18bc21c8437048e10cc0f6822910b623b429c83ed08121e844d086f5139d14e612384330c0e10dc21c862f03da216c476825503fe080c06989670bc22802219c2550c0e10cc0ff80b301a62582219c255080a22344b288af12f5091e0c18def2062091c1ec83cf1335054e317812702a601342198997115e14e40f68921028e04e44b889648867188c0a08149121d054e0938433132e188c13e814102a6243e48c8229121e265631e8985042e265439144338f3206dc21985390f8a3c7a4cbc9d7124e08a40a2813912f625c64c2903089cb089c5068971115e08c44b589b50c7a10140c6849b139e139410281ff0bce05444cb44e58c0e02cc06984e5134125c64b8823113ad25c61138a0d04621ffc4b589b5215a24544e3430b86161a3e21a89d304622482185c435129a25b4506830b12e20524093862f03da1a3c50249719b9e2872185c62f086626644c58dcf2696328c093897b126e25c43478f0b0616140c2de80089333060c6f7903107b20f3c4cc82471337487c06685e5024a26124ccc145027226124cbc985076a48b40c983db016114e621c84370c1a3abc21984390c1a14e24cac0c103252236311860727ba0804059896089c34d649a8418d8a46063409f902e86171814219843706164cac270430b886610e4446889d0615264e0bd81850879263e72f89850d1208521dac98507691396219843709c92586219843712c213944b8495f840a0f3c4c282150e4605fc4af8688930b03cc4c2498da06a0abc4c2c0ef004d22be30688ae8d1f10cc21c84370c061a3a4bcc2af0852188c10a922d031617bc21e88eb12e50abe07982ae92db25b44e949738cf64ee24afc5ef11d52516079898e926f103431486dd0622013422184650d421c8221ac1b714250d76135835c878f10d41e389449127167c004456b8a264cfa21ac439086a10dc319856a82db13840b685388a7b24dc07287ae836f274c29e895f1126186c0db894d045624844c293ec912714f44b98893143925ce3e1853d12be1984502495f883225cc50641b7836e27ec29e895f1126328c50e495f92f2281429e934b0b821f0c330895f131925e64908a0512f228344c2937a912716a444949918a264dea4c7c0ef0cf609524c6c433086a47bc8df93cf23392626341802708b215524c3ce5d11fd26160db851313f5260623992ad0cda002c23049738b3e25124b3d3511349257e2cf8a0c8697161c363834a836f06dc50c48af886610e45828747260914f629e89ea91131d0c1ce861122091a3e7578538836f06dc0f68637115e287444486130c160894347895f1b9d22260db81ed0c6e22bc50e8433087210dc42d888912ce138405992850d1d259e0db82090a7a248a457c439086e259a0dbc1b7129a22bc94280b312ea004c2158429169626b44e589a505221c5437983f126fa0b4441848af943a14f421984370dde18441fa888711ea223c4b984de836f25d4115861303d606dc30d863b124249044e588af141a40c408293ec915f10e421b88ae836f14f44f581b7143922be31988af0e2d25ce28289ea836f1bbc0db468f844225320dbc433086e14140db453d8a2a25fc50685150a7a1a3c3e1865d0b2225b2347c51512e618ec3af853d12fe186c3e7868f12d925fe2dc892512fb4d5432e49798b4225b24afc95f124125b620c8945887210d44a249578ece3dec93249458ece49943198f7a8d1f1684347480187264be22d5c80112d9) (ReplayFast.packedGroup 6 0x16aa5c2c2cb10c92d7e1fc93489677165477c4b2b85f20d2258cc72709b61caa58ac51512fd2bee23482c48d33102c37f86990f6d2be68c991cf091e3f6a508c6ff12a125e626488cc92e70e9c53846bd89821af425c480f956a0e4c561419191862ad20aac5e10e4618bc4078191046208b46d28d6b16ce1674275880b1b9e34d428c81551b4506462f0880f0c5e1c8c118822d044e36946d48b6717f2167494290f30852427433d80c1141e32bc71c81910c9208543be88b501c633ec41e8948901f18bc2f08723046208b41138da528162fe45b38dab101e35ac38b84eb02d21dbc4808d35114e1ffc7538da2901f16746d4862f0cf6368c50784410c9234d445a86af24461a4467d480b8e2e05a450846859202229c753467b855e25e4077868512e619ec1e880cd087a064486d45d59016203c2ea885a959303f49424ab18806236a421d11b10851136158844c8eb70a6451d46af81ee07f4157877d0bc617bc0c588eb0d5d17a606984091da61d6c0ff82af0bd204fc34088da8bc308c42f04aaf87de093491a83c9062d2a7674487208bab22742ea4a27a69e4a640af4a118ede483a4e6ca271175178650886050e4618bc2f089cd0a0e36bc2ce8649116a488c38b8d6c939b361c6e087170ede13ac0b489011a7e229c3ff8ea71b7517863178a110c0a1c8c4e682af141e36cc6d7859d0c9222d445b9223244a1a4467e877d05de062c2f08a9c953f1c5c75f8b3a94db43cc5364a9d9b6a4d446584a6da69e373a533c413082e2faa21bc3ff086d295e3798dc88e4728b431e81fd0e4528b652b8a2d14b5295e1148a0293af275c6714a4597921bd461a4a3b884e4c8a517c3f1177528b611889cc945703c407a8026945302f41cf9366944f1f7c3964a258a0e330a41cc3fd016e1bcc41c4a23a792002241cc50710c620e49be48638c0a227c43193a68f73168c4a144478c5e111c3dc4a218de63fd250fc5071721287621193b08eab30d49a88bc88dcf1b9c264425d8eaa055c12e4a1b95124d4457b4a198dde1bcc54549f78dde1bcc5e546e78dce0faa4e3c04d13ed031e34080c69357107c4d540e783a2039a051c28301450ce619c89c6929710a44a544418b2e1102419c3f1106502ee0d280ba942f038c1224a13882a105c5e749bd882a105c5eb472394261c8c118822914b51c8e50989bd0e4608bc11890ad147a2acc08f8aa3122a2b7a391c9bd142608bc1188723147926f65098a17045e08c454989bd147d285e509822f04621c8c51f4a159b42140c6ca4a139406284c8568ac3045a36d46b68b69122a047c69b4a1394062b0c3918a11845a2da2507cdb30a0e3682506c6ef25fd0a5e14a82970991282e6bb9351195124c695f8930940f18143018ad890230a4440849bd8c0a26f2321c6f30c8528161c991f3244221da4dec63d15d226f40c680f301de1a144b983cf019a064c10c49bd823e42b44de8ab5070e2a924dec29d156a2a945708a810e8e0bd420480d3273242a243bc3f125f103fe31e851b031a21dc07980ff12e51c8e31f89bd0151138611883df845e28fa14ec3f509c10636311863d07be0334391411f8c7a063408f80cd018226140c98216823f18f40c6811f076a064c4c2829c90230ff40f582f51021280e56189cd844e2fea4cac4e317f9047e202815103fd02a631e87931ba618a494290f30152047c4ca49bd8c7a07bc3e2934d0c5210349428dcf21e6265409f9343023e14ec470c0a913990c4638a8db2853b48b41ed89bd0e45099e263829c808f099c0258047062108769e9821c8b17010c232421d91c23b9410e41a9835242da290c5210b1528060e881cd00a203623d4c5f907d50d3e3d486f9069d27fe25f84b90d364bf236cc6710db108764708ea50439148629087768e9f1d3c2aa49fd8d8e04524fdc5550aae1d3e3a7846093f30a5405849f7a5be13fc3db46e98c4226743db86e907c927d60219462850345fc140912c93e719b4558482383e6208a4f8c6070c0a2b7a063c027018e02c24f6c423179927ae2d28dba8df7188437d49e79ade35ac2228d6881bb100c06e46bb8d8e1aec25f490d88ba1a9448649e58dd21ab24f1c603171506de2d28b8a82c706dc0b149e19716168c5bb49dd8c0e18245b949db8c12180c5b549d98b1216140c3931a8697060c31e834b26ed275e0f98f7493ab010c02681e093a701340b049bf937e032c01349d18daa443c16249cf8d3611924e6c8bf0e4102b605684c8872f273c1cb89cc939f0e5c4e7418f832e063c01349cf87520e7454e49cd955e0e8c69449cba6c235043a08d3886b30d6413e48598bca21621acd0e306b1272617c8382937f26fc013470586a61c124e3c0211d75271620c842328d5270e08982c49383018458c855292b7256c7f849bf8d024f124dec5e7016126ee14b82c48a770074291834e8067062401940d9830e14ea063c0c701b126e62d28dac936f0f6c76b8680936b180c3028c0e88371da420d44e38b4a138a4d9c50325b514ee0be802689c7141c30287410dde4bcc47988f511ee2274447889f0c92176c2ec84e3276e14ea4d8c5d90ae522f63488ae687170e2c45e49ad8d22141c22349ab8ed24d1c8f949178ce2245a4d4c0170016057a0d4c1a920f5269e89c8e08934b16a43a28790934709d493849a18856004a06cc0d9004d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40d407190ad107a10bc42086e1104e347a420c903120e2104436892b129233ba370c39d0dc120f69488865107a4f1c4a48d1e8c5318a460e49098962442453b48358b3e1e3a3abd03515c91b867558cee8c5302a45454133873a2aa2054c40d093637cc2658025015204561158b8e81531f24265802502662a246e987e3017e04543f181a5157630740548dcf25a61d5c8c591750b4225ea099ca89099600943e48629026630c4151869f84562e82314c7c91512132c0128bc7054608ac59a42a38c5219ec1578bcf121104ce37987c91512132c01283a904562e3c3c981ef081a374c3f18dcf250a1cf434f812701661c2415188350cfe1b840998bd514762f8a099c4290cf604ca151c3f105452a2626582250049011e20686292712011a40acef5102a4f2a4c3c09b1cb50d2e1a59030883721144b942d38ece3de475f42a9908e219c43b40259be636c416987c70322106c54480251c4230c4308836103320bbc70e8d911636261c38b402585de10643858b1b1c220fd43088a0d11ea23e441b886d21ee00940cc8dca804b0e145e38bb71b3e00945f18a19161e02dc81482a9020e51e2544ce0f0836106416981911c220fd430886ef141a43dc47692231c5620046e540c781a626141da817f018d106e169819108360bbc58d8221171e106470883f50c2243dc1c293731432372a461c1450401106e16981911c1e18dc17888c30442106a461c63708320c3c369860111860fd437793bf21ee2a8c67748c38832349464c8d6524664884012441b97462d1c1fa93be86af030c33a80d9011e0792169cdb10322383c54482ef08350b46427883d24461c54413826b05a218ac16983c901c60d5c0b282169003490431588271a31106e544909d08360e141ce8e7d1b9608841d38bb71556314a20dca89213a106455e8ad71002106c1f9843110ca488c6c288c31a31106e5a38b610e2a106c46148019646312462e83f3118648844004ad795ae30748568b8f1c122b761f9835095af2edc59190ad07e64f1c64a4abda13a2a2a55cc41926e92aae214807095130bc45558a890f762ae46e581991c552ae620c843110ca488c60e836103324adc556cee1242d2aae5448a8a95470e646244a8b84422e3a544d34b1b9a21563e4890886bb1dac1ca816f1dea21541ae4a7787f24a22537c399007528ce1fa8a278c2243da511c10b00fd286e047802694330be48814a178ed63bd42ca88a3242525ce098897292570e744954a098276052c01349738e8a1d624a6c62924964d2c484cdd3207a1f8a47dc5b726fd09061a387a5110508fe11f8241011917761c685dc908711148d7483fa2be3f3414390f8902712c4409871c90674374538446d88da49923eac3a708610ef63b48ab886b7282490b42d5882a243a0c8c1911585065e1c988c3120e21b448188411202214c3b492f9077e0ef416a894d06b50646573819715ca0a7438d883315262d2c51f83f30322241c43687d525f120ce8568ae3169628fc1f98973278d203e93288fb16751c9e5b287670b3e1b063c38900861307b431a85950a32210a14ecb4b040b504c51f419795ca065c407820515961c6c54c8add0f32286c20a8add15121bd430888f5106e37541849474840b2b0c57281970e36203c1fa820514fe2a4437884150e2a1b04393420595ca065c40787990e162a0438d883307ea221c47a88370dde1c6c30e871f1526105414e87151ede0812419ca9307ea221c47a88370dde24246ea480f95ce1c6c4078ac114fe2a441f8841505221c544198ab305a221941c9892a90671c6c54890ad08522b6c9248633142d203e561880f0de62a02407cae90e362a041f88a93082a1c54419883f26ba038c92484291212203a41fc291107e4a1c1558909816e28fa419ca93082a004c94284290166203e1f88a9326fa4a1c433880f12550a8e603937c832f065c57282a315ba2b0453f8a590de2088420b8a3d0fd22a8c20287ff04e22b6405984a110660e9c53742a3832e0a8c5448a6315960fd420b9351144623e2151cac3032e184450682a311f221b452d8221082e28d449584e5874e28ca151c19715ca0a8c52d8a810c22283447692230e5e1d8420c861d11f221b44958385152613943eacab5071e29c2272c4e5154a009453844e5884e2f3c13a92cc85470b1c30882a315962a245318bf1137a1bd4184c90f25fe2aac47a8405106e37fc13842a395861e6450c8611082a0fd450688f511f220dc43692f906121e6450c861d0546296a184c309044228fa184ca4d09ca28c2151c1ed150208169be890901660a8c10284051549065e56b8ae915ca0c243ea8a9914c62fc49428a8902162b2c1f88419032e241c511c86d08620e9c53b41979596106430d92650e5e2bc43b0876926f62af42138a27179e0be413a819707051f565728ac314b62a041108a3f250a186c08589730de60fc420c93c708622b8c511886a86132b5c61c8af7159a2a2c5328a1904420fc431b830914921f545be8aac9873296c61c8a810de62b9a61cca8115ce48cc47f92871586504c6ea932b147d303e919882987de0e744144c07a7fe21da5f8cacb0442291a511c7df124a288a513cdcf21e6109c1dc8a268837240c420890110a6106a5f5cab50ede2b8a51bca370ede290a5ebc76714852f3e2028881027e10f410245ab8a32) (ReplayFast.packedGroup 6 0x1e2e0aa801916d11ca63488b908e270a8c116c22d1585111e8568dae85470a8c67582a30f1608bc46e87131a9e1ca43028b55088e2d4a46ec22f0f160a8c46e44478b361d9c22346278726189a46ec919169d1e2e151823115491ca620a80c7194a13c46ac471393322d3a063c247061e25b409c85e7018d13c631787150de61ca2151c2a3045e13c434f8b4089e313c40aa8a9289e300641178b4089cf16dc347435b943e2dfa151c22f0c7e1f2415180710d3e0d6c236c7790e3e11b4272c71f0ef25104259921a88db1d9c90d871517210d6e0f88ae70c7a37bc347809502960f641e783db0b6e16f4178825906920374067890d285d037612c809501a2189406e942f0e0213c42738f7080e310a403842a38c7e0d6c3e488ad08da1c8c0aa913905464274a21822f17ae291c51e84478e2a141c22342a38c7e0d6c3e488ad08da1c8c2e5913902aa08bc3c582a325ce1de48fc91fd0e2a1d9c4cb446d86b6328c270435b88da0d6c11781550e4618fc3e2862f15d20fd438985e90ffe1de489c85cb17d647f2236c35b01be08bc1188a49148e0fd43178827120e21b427292f886b711b40aa835a88db0064270435b882a1c8c117846d0ffe1c8c45e8ae906b623fc91293e288db28f45248a3508da290a45ec62d15c5228e5c68593171520062c8868e8f1718bc51e8a35148e141c3214713948e4efc51e46a7852a4f1234fd24b1a86033406086a68d1f2b9c0a58ae7030602540f04667a44622f2313c76b11dd18963128703107915b61f88b2e8a9b18244f1446b8f9222b2217c76f0e2e153433343c98e2e2c9a1cfd04314190e6e38993c2862f1d0c3c588dd11be228c912856c85a3187c4c442c987ee4e8c15342a58d622aa421f4133812a075c4af4115a6d61d5a012cdb11aae301c012813301be4dcc09982a5004a106470783ef007604542188867244a02a43e38b8f248a501439e86eb15ca0bbc2188865244634641648c8f05a220046c442c981ae0bbc38f92a5230e40ac0fc909b027a07340a681db130a3c4c10a83cf07b6270a099c2a5004a0bc4164839b026634ba164c01b07de0c5c66a86f105922e3c12a81272522219c9438847155e322218bc3ef1c3a106455c803b1b2238640cc867b0d3e2bd2164c4190d1d0a961f7802508320a9417782c925222194911839f01be30741109233168d0a969b183170832009401d82a4862f009420c839f006e05dc1cc868f171d0b26012839901be00da152c2a5178e336c11282c8854b009431383ef0862219c423928700760e7c378831707920a921cfcc9714de0e7a18bc3ef01aa08040938317155e323c35a842f14e90e7e6188e19134e088457a86b5174106364a2818c854f402c15342c98d6a2a1a016caf72251009664480a9004a0e7c0168d651aa634f41fa86111306442a016c025073e0b24054802d05de2c6c6728cd1196e0fec5f1402d85e22fc4012839f01521f1c235918308d600941cf80a90f8e00b4952918697e300941cf80a91b4e0fbc9488867244a301c5828bf11bf24f7408a4c07815238425f8c6ef160a386411593dd17410b2605482a116361c2c01287c7073e0b24899824d1aca354c69e8ca717c7184488542c98592480a5dbca8b1fc11ff61e887fc970b003c00581a295ef453c1418fec95af45dc8a582851fd12af68929177050e3fa2545caf9091612447e64a8980de4b2414f49a79b8a089461849839aca1bbc6b1439f873e269c634442f951210bc112906f196d10be2178bc68c53003400583128b1f0034a08446b88d60092048c0970122009a235c1a507710e7e1cf83a51a7909e608d931e825b4f4c4c1810e815302a41778bb70f9222b457b81a51c5202a456b909d025a0edc5458b8508d644fc31e929304f209dc4c180750b1e002c7e59455035104b65db87c9115a02a456b909d15ee2fc4856873d034a38a45f185cb0c522af48ba812d066e424a55ecabd1b712fc656b87c901522edc205879311b60ad43d8446b834a1de43b485cb0c5245ca1bcc46b06f12e165c28a8b04d6392c1158c68970b2e146814a8b951635ca56bcaf7034a2b5c4744629834a18a25f1cba1168e4cc45cd4bb781520bbc5db4afba8622bea5eac2970bfd2ede57b81a5252a1f245ea8dc5176e340a5eac7c915ee069494a8ad70d3e2e145dbc7150e3e0ee48c34b8584562d1a5bec1e5066e07825b0c18502f619d259dd1c5234a476c23f8008966b01d40f24af7815251bc0124a7794ee269696389a495cf40c43f689848d4f1a242f285e30432085c1ec80f3130a1a9c0924ad7a13a02a255ec22b08322e6c3b385a124ca0ea47bc4aada006077a555c4071cf104d6a3280e10d0604d2554c2ff027a436a551c3f7170a21da545c22b16c12a2669e822517c5269e1cd8c5292f71dcc1c149178136170c0f34777922e1dda4a4c949038606c47d749499f8a06bc85a492b8756247a185c429061521062d082d28f771c5468c40a9815236c2314c5a1134d04be1c78ab88153383c66a812f01520452217c24d176d04be05487bb025e18a400d81fd0c5610bc20c8aad120e21b46e58430907b101c74f47578f9a4ea427e46e181361444087442f81ee1d5a099c0f7206a04ca097c0a9085e1eec6e5929110ca34640978d84885f02a43dd8ae50c5210a42178071875a01c2217d2410c56)) (q (ReplayFast.packedGroup 6 0x2cc41488ebf13361d9c4808715114e2dd412241b78c7e08a40db4157826a055c300924b0c061824303863f036e08a44ed832988d627720dbcb1308d62c2a0abc0c50c02492c31f87d903fa1df40bf8179087e15342358156828f21b42684135826a10bc3918155028e06dc5268a6314be1c1c52c862d139906de09a842f060e04a40db86af04bb05541ef8ac2836f18fc3e481350e4605543bc81b70ffe0ca41de825c836f18fc3e481350e4610ac45684e1134e166c0db40d181a2144404b810e885f04d400c84e1067510ae3bc825d130608bc1188a36867708b45b443319b86021c6e0427f8e2e2d6a0dbc62f141e192429588ef085e370a09ac437060e03743be817902fe07f42f1819901ee1f6434f842b1bde18fc09a80c5087e1a2450486e1021e1f2413f8157036e1a3411788a2836f18fc2e39021212607e40db415782fe282434481790bde178c2f682d108b207542ad84fd285e0cec0ab427f8f92101c235883d0f66171c27681e7066a50ba09ac307086e03740fe85f10bc617b407b877d0fb21a7c2158def03e218fc13f85910d1a08bc451814f248615542ab832506620fac14c8689026a115c28b810e8d1b164418380dd03fa17c42f185ed0fb210ac6f781f1284616b40a792430aaa155c192845706620fac14c898e8a5722d4911852b045e0f261e48b328a5723bc65a427f860e10dc06e8199085637bc3bc877d02fe07f42f1862f01ee1a7c31f827f0e162584346852b13c608bc5bf468d8d1a08bc4ba8b2c8d1b1a3465449618e161de44b08a19045e2e7c3b3800314422e2250cc68d1aed278e6b5868d941e1a32295c6f5144a14ac6c34975845e0a8c59b4961967208bc65d427f8f92101c41e87b3017e4a9c3a5875104fe153c176488d986a2584379810b23c510de4468a190ffe37340a38c21028e10da4b0cc350a0e305a49ec14f122d22360a3880f94862fea3eac41909a11e2e5c29465255203822d5cc05045e2c4a268c3f10fa913364ba8716885f37045128da4844f2514004414794ea1ffc00c84cd0452089c0a38a7b15822b34562872307fe2a1c3a0893c828f133453a8a190c7e1f143ff8209003208a4385814713061de421780031b7632cc3788dbc828f051c44685bd03ba1b5c00488fd13c510be38584250c62260c3bc87bd000623fc912878b085e370c4b08dc0885f05bc21744cd8452089c31881ed14ea00646e78dcd0ffe4a140938ac10e462b149f580b3150e10942d58b65101e241426684d110c527363798507139a192252ec41317e91d563aa8c1494330eb450c4a53868600843f14a0b8e822daa502c84b0a9e1afc25f49f18b4a2eca4a3cff122fe0a1c89647e385f23bb4504875b83ea1d6a3ecc77d03fa17bc07b80950fb21a2229ac5351b591c8619e93388e1316946d147078e46166c50544c594ba164c52f4275884e09d44e440c5853203c426280c501610b0e28892e281930b8413a80c884df516c161826e8bc34a9c17645cb88d251120d5c487237506a60d481aa8a4300fc97243298abe1de43b3825d8c7e172c89c91fc80bb257402e894682af178c2f6842b03e2055c12e855b00a21c1c1948ffc87831c247f385fe873f14842c3439585324f12094c6b30c4a037409442a38a0e0e7a094c5e10c7e04a415187ff0e4227c4593822915822b145668b650e820f0447f839512091c860948dcf024e42742af87ff227218fc151862d0e4207b421082291c722b045628b65101e16ac48284cd207d1c8652a89b514ba29342119265235a0a441f88a0511fe1cf49e38a53250e1f8c390838505f22aaa593ca5514ba250453245e18462089c31f82a30bc22fe2524c6070c12292246ecc27010e2f0a21cc8dd158106de0db8438828f1fb40a38d430182033421e80d9011e077a21bcbc117da10dc60c47db8fb6021a57bc09514352b2e2d28c26955f1c5460f4a878bc22b1a53ac22304522da2521c22f161128d630486031615282e0aa8a5e9387141c60649898c0e180c6144851a5b60022359c0dd138608c4114822f131230b452f8b0d0d6621442028dcd184630442718c2e9313270c4c48229045e18fc3e58a0b161126264e18989141b08bc1148b08938718fc4e18c031b82089c1118acb16e237343e58a0a9387270c5ff822704462b1c5b686b310a210146e68db71b4a138c6e149c39386283250fcbfb04462da2506cbfb044618fc3e58b69141718fc20287ff09361c8c3f68d43111a033421e85bd08be023c00486d713c7145c2da49c397f6088c4c48b68934f0554563499b8c12180c5cb49899b9a0064391496d8b46251630380870a12410a312c0dd19fa08a45e8439591360c2216bc63f0c490a8e00c88e881bb0a8c06e8cfc837f33d462391f3072a0b5a0dac679249d050633d89450282085475b810e81bb03741518d36835306a40df81b520c506ae7d88fcb03563e9a21ccb9117162cbc5c98b5b163a1d0421c808690af215c3c74713872a1e3a06ec2a301ba1c4a2d6c59b0b59037631f87c900e21c7c06e877909cf260c188921a81bb01c434f81f10c7e18f43478ae71bde139c2c8814b07b20f3c1ed89db12da283c178825901ba0d224c1c767133525b63468d6c92bf228c32444498ece1122477c8b5116e488c91287170f17282c6b5471385461c4c3c58ac291bb29ec21184f11595) (ReplayFast.packedGroup 6 0x10dc2c885c3044d10de37891f50216191c8f14087810e1d52215c88d182d0fb6114802f019210dc4da842b11ee227c1f6442b936a0fc42158c20886f032427681a087db307c60c862f138619242c98c1a85130e8463540c987da032465841818e8e2c14981853e81930bc41f6802f034218bc24d83d3079e095409c80db1946035435a8a2b0dc210dc0048501030203243dc87db1b7503262808a2b1b9236f4636846b049a22ec41787df0e561c3c1768269019251ec14443ed845200bc5e081a1005e1ad465182291312126c1f68255024e04d422c842b18322f7c3a3839d127111ae280851110a111661148c20886f4f1450d810e885704d4043879f11ba1d1c5f243c9823605821dec1e503be170c0b042a7a3aa464c26e901c854b05ec5544245805e0912148d2651b5d091609a8bde83d7170c25e41bf805e2f020d0c02f141a287a0c0c1351a72350469f896d194105e60bc8bdb04462d220bcc229045e2bfa0abc4570ab2130c028411585ea0e1c29640858b322512017c085005e058c08a815702f206042238d81195a33dc21184f11b1906060cc8d7082f300bc493816302ae08bc5c64157822a0214017862d02ae05e430481a1037e40d4157818101de2aa43418027012a22cc0f083850b22170c50a864911721f743b3878e837f35fc2cd8cf5195620e46c341a1833235b20bcc157005e249c5b44157822a08bc0178927077a06645ad4115810a00bc0b18927026a0454317817903d608bc0ab80dd16be334c1488d1682af1df40b281571a7505e620f813502f22ccc5c18b4509e22e720b1d03101e603bc341816282f3006c3be8b5302ca055a0b1c1830b6e258c1534115822a058c0f5817901ba157c1a6824519f905e608a81350efa05943f58d3682c704540178927026a058c017892701ba0d3421541638efa05945a48157871a0bd44d54115805e249c09a87171202214c0df822f0ede1df40b2886f169d0216017813502ae037408a8163034225ac0178135022a058c0ab80dd02f2021475f4179922a33d208ac61f248240d415781810bde03bc1528aa9022a009c341809525d1058e09a802f02ae037448c81631a3605e40d0862f07922e7a0d0c63d030616dc28d858726ee0a9c4fe8fbe82f300bc48c813502ae03740b18d1b0abe18fc0d0871f05a1058e0b18178877b51cc06e41bf842a03720b1c135005e055c31f871f037e1f240b182d18ef21f2427341bf826a00bc0ab89190c7e1f240df8163045e13920b1c7930c3e07c40b141bf8c7e1f242af822f08d905e609a802f02ae18fc0bc81bf0f26187c0f88d010f92058a0dfc02f026a055c67a8135005e055c3b7859b037d05e63c980dd0c3e07c431f87c928e6345c0b1c63d1bde060c2db851b0b0e4ddc7bf83cf0d8e058a0abc61f03fa1df43ec80c502ae17bc0bf81790d12073c21f84590eae01420d0c135034218bc1de890710da4be41c3822f16c50a9e28d834a842b0fbc0cd415783fa1df406285ed02fe05e41684085916223fa029c42319f900be2358dad02ae10dc06e8999123204d40178053010a37c43a28cd31c1a0fdc14886f512660a9a042c157005e014c21b80dd0b261d1475f82d311fe0e849128b051919014e21b89991a2e10dc06e85931a361d9c62383a10f8100be301846b02ae10dc06e89990c5e24640fb8209034a04d46e790f3250a24dc02381390182253c4c689850d12014c0478779042a1044a118cfd1ada32c44c187bd046623fc482881b143a227c3f38e4f1d7a3c6c324848d005e0212235c157086e03744cc891908d6345429593f7082a51cc4878e1688d7138420a860302ae10dc06e89990c5e14ac235890f1c1914ae0ab891909db04d431f885489c3055c21b80dd133218bc68b846b8b260dba154c29107de0e1c15488770eb2219c39e9287153910de0fe877d01ee178c2f7817f02f210f447588c3004d10be1178dac82af10bc11781571b5910be0ab8b8a83370e1c55c415782ae510c0cd822f085e11ac09a8437088e368465889c51ada204467e446b86c236ba21bc0dd06c234ea217c1351a6e04c428c85930c5a07ac2178da11962175438e442f8c9222dc6d08cb1101a1c721efc8b504ff488c0db419b833642b45c68135169e51cc5b4419b84fe04d45a78b5b165e066c1ef442b953e241c4368b2f07bf0fdc5b48b4116b60e1c97c427f82ae0d840cc8b8d0b2618bca21835b0c9222d4911827e82af15340ab43c983d6363c670829116bd0ef64138e128713164c2d34245848a32c2194c5931285055e0ab82f0848b35b46d78a1d1d8906de3948b4082af04d41b087d90efa03dc0cc80c502ca05fc0bc8689087e0344087850102ae08bc0db8d3918ca36dc6b782f5071214b20dbc62f036e22d432492db28b906de9118d6d0e2e36ba0abc62f026a257c5b488b51182488c43683c907e21064218827f12cd04d609a86090c0618140ab81b702aa28f43ff8ad8836f06dc3ff8157026a18243038245149208c45b94245836e18fc23541b782ae04d400c86030c12290411889da82af04d4300924b0c0a0c1c0ab81b701ba50320dbc601249650d4a2186fb133e1914302860916ce50343be81650a61055e183815701ba04d4300924b0c06182430381b7048a18fc1944245860e1acc06e8625026a180492586450c0618242e985d1146a))) (q (q (ReplayFast.packedGroup 6 0x164c1f7819b156d08ce0aa84391519088e000825c822b2a1453d811514f1060609480dd14a1014e8f2864723f1000600082ef00a505b61888cfc80a7014c111816c80a7014c000823302da07dc407405383021064029418183020b44317816d1b6a49a4476922319fa0c443df42d1845e05b20c0c0010c7e1f241af816d045e0b4420889ed1bde06042118d008303166c316855f0c12283c32488b524460602168c0010c7e1f241af82d502da08bc000863f0f920d7c507862f0e3e07dc3048cfd062221d4482889f271619241ad82d727e2111c168435b885e05b216bc16d03ee058c40742d582da08bc2cd862d0c12283c224427f8d120a7a13ec3190f6d07fe3b3898a836f18842ab89c70aa5060667e8ebf1b5d05e658e8351171905b6000863f04fe06dc84e80d30da610240ff929f024e05b469b81790c6206046dd8dc91b522c143a3838911ee370444f89b31b3a16f43e5870d13d647ea0c0c6310002427406986d3253e0c3c300840903fe34dc09381810a0e36d495988f7113e26e432441818c6218fc6d58da30e8e0e242358da51b2616f43e5870d0e1247ea0bcc27f02f200040db909d253e10240b68c0517f22654601416d836e0004069840903fe049c94f86d3213a05e413f863f045209f416a8c35184e30543a38acb0f961c340c0816d09ae40b216ac001213a1b4c177929f081209f4114830f0c020b5c1ad82d518410d6e5e984e317b10b5e60b8a13121d09f61148bde836f2da4506817982f200040638b6882f300040638b9100020bbc063827f02f206dc13e858c836f000406382ef04660b5c0db417980020bbc063827f06b605e423883df0946058c5c644a38002031c31786050c9208cc18388a313c242b40c183b1130d11c6302862f0d3a000406382ef07bd11ae28487b884ff000406f8b690002037c50684cb0002037c13f41818c1a060222cc76f09990dbe2ca836e887b0eb43f142a38c220a8a21bc66915f510ae1ce8aa2882718cc40543ed8c1a4402106c00b041900c626a80308797164454543c7804225921acc79503210d3e503819080e306640384129860e04a2065c0cb0d4d05560d2815486331e4c1a7430988161ba2164c1f30a750ab6251853c841b003c1e340318062083213fc179000208cc17783fb0c0e1d0c3cf827d84fe23b20bcc179045e368411782ad1b6905e6000827d02f20b245b38b8705de2cfc34882d780020bbc4148b3e85932e4c156d471000105e6119817884fb00041838233281a0b5c5b982290b5508ce17780dc840712e43cb84c0810b18b404241bf8d7a1b4426041a1955e2f420b6c9b11285033616e900703cd03265c281de81730ffc9a890051aa1021e1d082d2805f4f440f2811b034500060438cb1010e03240d0802f026a18fc0b6879904061bd400080b9037e1c344e583188173002405c80cd27f102e69a888f5111e23dc44f86f508d6140c66188630c6202cc6a68bfc8003080c0b68087034200bc09a82c90172508c00040b981360fb2000c135005e0684043816d0f32181c101935111da23cc44e827d0592330c04d847d11ea20dc0fb81a50e1a272c0008dad26a223cc44e88f7061236ba000c27d0dea0ffc3038bdb04662ffc5fe80b91036146426b87e70e7e0f2c72482ad049a0002164c27d001216b4a0d42038192021c6d0416d810e05b46da40cd82924ee4066835882db0b24101808701920684017934b1b9e4a1421b8127016600240b68dac8593080c04380c9034200bc09a8d351b564d2c6e784371b46049c0048c610e8a0e844d2831e84070b2410143ed82924ee42e1891703c2264c1d842c9826a06840648087059218fc1f68dc30e161f2c122859b23ea170c38689cb24290fb606481a1026a18fc9a58854840704d401781a10192021c164860504fa00242d685030c9222d49118203180a2d946e1420384fa18142d685030c9222d4911934b1b9e4a1409380b302da080c5b28db6859334d46d58da52696373c71c8da3024e1d1425788a10fc20c7c630427d8c5a18c45ff40b997b62ffc3a385930171091637a8a5684072ff40b68bf6810f08a404341bf829209f410193b908ae030406c4087837e08a40434227872634c2043c135005e068404383ed08b20914164822686331c2c6e842c9a6a223cc42486f50632080c2098bb3073a1d0c12682c888274d44479884908562ec218cd35111f221b40be8189030e2ea41d8843d1a9a1c3418c8bb317de104c2684319a6a223dc44f88f5111e23cc42486f50e8210ac23589f1001216f48b84227848a11640d08087005e11c41018c29005e04d45dc82270631080e0a485b70a36080c9dc81e303c20f44060808f02650c661ce85a50e8a1e441ce83f111be239c423886d06320f0c2684471805e116412281a1010e04d40be8189030e2fd421e841305ea35346148745073a0fc45dc822724721342236c86d0fa911ae2818605088a26cc2ed84de88b308a40d080c9010e00bc1f6934b250a373c21b80b3024e00240b68c18886f373c942894f011e4d2c49b85bd08e105b63028503088a168c21b88b70c92176c2ec816c886f222c44d85de88571d1c1f8824d073212dc18c43ed845203240178c0c844f2f9c1268bb8810f08a40d0802f0c5e032431f83ed02924d2c9dc87c70e1610ac04388ed2446089c34a8c2c844f) (ReplayFast.packedGroup 6 0x46f644a380023522238cd4d02920a942e080c113262bdc0f0446b8db249fa224c14f088f1d4c2ab444187720a0403c443996e210be1128b10883f36d4112822b162510762e2935e88371dac2ca930f11521c4a1fdc61d1101066600080251b7e00040cc8d73015234f45b7841f07f5066600080a91a7a2dbc0cc8d0308460fee00092591b8d0f7e688871b18190e6613692ad27ae4f440f0436f9d561c5c67a435f8442307a19dc6190ad50096000833b004a0d7c0548d5f1736387c1ce926911da23e4427886d044221dc6158d1f03321df46c580dd26210d7e012836f20721c6c1cc839d0e3e0d7a1ccc93508390dbe1ef80258002009405cd4730171089e28a85c512fa1f3a05cc36f20720cec1cc80b90c36089a05cc0b90f861e021ccc36f2072185c113c7cf07f502e620c83f1044e495405c436fa8e62d3c1108bde86770cec1b7841b00021064a39842f1c3e33841cc90390e36363c0cb8d22873330bc6078398885f51cc20c8b8d0c2a243a20dc001004a0cec1b78419085e2d4c1108be120721c6c20d442f8f8610bc6ad841924ca23fc912894112aa501411086eb08721e043da8d5088732f745dd85130db61bda217c41924ca23fc9128b5707ea25044438b510fe22d321b7c36f075f0004012436f86760dbc3e18d6716aa35844a08d5d0f6a10e21b7c33b06de10646738cdf24b22cda1ccc2ef1a450dbe3e183991c160e743e184190ece18cc932836f079624042e086170fba4d7c28a8835013d0e6681c82ef0f6a1de41d7870d0ece18cc90e836f0e86386a19dc33b073210ba20dc41b1a5910be00080a90c3610bc2208be104422d4a220c0010152186c2178b4f07e60d441108ba6887308845f2442f883240e417787cf07f610766968d610837065c67643fb88321d9c93289010fba0fea204c001015249ac416873d0b220b4a1fdcd451a560f961c9883487330e64a3983df983608845c643cb984e08845cb43af87de36345ce8d211c2a04a420d439980020bbc054871f20720e74a39835f89660d7c1c6c4191b06065c68b435f8ef2265c1d8918486770cec652435b889e24bc3d28552867751cc6694331866247ac8bd878324110cc699091ed0f0a45f218dc6f317f10b2e5db83cb15f212348cb423580023222119c0011bb108c61188c930e863142118c7410e8a3152117d0cb04164152116c6390b76494a114c0011839089e11393c68447163491393c8833709bc86e8c5e831b0bd41c6831b083906062ca879082bf22fc38c415587ea2ae209acdfb0de21bbc6664129871a0b2a08cc0011b0904560008e1081bf18cc1b740dd80023b82068c6f10dde32ba042c5190b2a15ca029c11928bd011e6d8800180a608bc1188001147e0214023800100a608c4114801901a206041cc8a5081a302140008053046208a41ad804701ba0344042800100a608c45498ae3031a42b4570935b156903760008a2c81a3088c000805304622ba2042c0470002014c11882290c7e08d453188e90032088c06f841914a2066c986811480a7014c000822c80a72da402983df003636bc119815501be04d469b833b0466055406f80d507be014c0fe85ef04aa1df408d80f7088213ac042867b05860d7a042c13500020cec6dd8cb302be02140688d9680a708cc1ef800102520cec67e80470e3e18fc3cc87c709360f3c12a80d501ba0fec3038423062221d447f92250f421bac198850100a651f45ac85f704310cc606e8423008e0c4443a88ff244a2c14482889f0e3e18fc3cc87c70c5e037c30391e50c920ebc07f859d06610f7e0008a02875f32cc6dd866319fd0cee1d7800106750ebe1118db48733006c553430187ca0c021c4c79313ad0d7e6b48d75010a32a2198c33119690d6e52d801b15c505060c6814086b3105c52e434f8ece5102194d36b05ba0802185cca3213a253216bc49b11d10b56344821685a32ca45a4824d162d0aa65c289d4854705ec3fc425d8e06207211ac001046a037455282ef026908d6a39823380022b0a0a0c49b079e095406a81408447328c023421599462ba20cdcacd0452299208aca4d045229ea023c047045200040aa8ac2808f066c17781350446000439181550c7e011c0fe877d022a18ac5368aa502aa0d64391823302aa0d643918ae115c6164c12e404783360bbc09a822302aa000452c8a5514c629345258a510c0a1bcc1f784190a0e0e6412690f714ca4a140238a22822b0bbc33d877d075e067c1ac816504be2a9408a821526d20934878807f02164a143e3421594e629ac10a8a6884670b5456d419b800205540c082230e460d7c1a7819b14b21314527862f05ad066e000872302aa0aa40cd823315b62b6456f862d0b260d644a14233800208cc1f7872302aa08d415186470c822bbc914832915e10a8e00081550e4622f41ac825d85a22ba211aca95152e2a6454d85930c5a0a8a0cdc001055208cc0aa834f0e464a146e790f3159202cc0608127061608d445e835915260d6c324819b04ba2bc21adc66711690aa6000872302aa091c84e812705520d6a1afc22327ba0bc21adcac715e62bac20c8a6f14e50ca63918aef07f6055416a859315da4efc54a42d7935a298a16ac15515b20ca456f42d19286330c54142a995d20e24570425d8c862a1211aca9115822acc1548a7e83371c8c0aa863f046a)) (q (ReplayFast.packedGroup 6 0x4d43f440859ab21d0c289849b0d6a09549af83d1079e1c3409381d90b8a076c0e78085031a3f1c6f0916b1b0e121c1be87ef22c905a60aa8d590322144c12a935f024e0214576854928fa1bac3f44155997a00640c8401380260554112855a82ab004c2178b4b075208943b28bc880270b8c0aa81690852004c5c8416985c60f946c38b9102d20e445a585a1069633741f88ab886971dac3ff8d5910ae41aa0aac2e30e360f940aa8e1b1a4e2e949ee867b0ffe339c1a58d8682ab1f0c1d482e3034a0e2c0aa8d868717157c5c8838112de19ec1c542e387ca06942af84c5098602a433387cb0ffe19ec2fb8d591b0e0ecc3a182e287cb165c4a087670d0a0f940b28d8708521dd41c3c0a90bed0d2e2158d5885c71dac8c58735231101a630d8730807b0ebc05480c7032e00f431782ef0f8e0b8c287403d8152031c0cb87c7007a1c7c03482e38032080602384b702ff08ac27140698a2e11ac8f2403d807a02a43e3819703fa1df400d85e304da47340348ffb020e1574100844a80d3122424391f9240e404c8f2403d85de1df40fe85ef0bc649ec05487c7018e065c940817f00d249d404e8043007a13f428b846b23b905fe3be81fd0b0202a43e380c7032e49d44ad901102fe3ee4280851700320b8c335850909da2354295417f8036173a063c3870152031c1a5807108661c7c3ec877d02fe07543e392750d8a257411a443386961a7c1c380a90f8e10cc07980ef01ee03f4504862f0897426c81581f909c510ce1c380a90f8e0d2c038903108650d86047809503a60764083810108950d2e1c383ae83333fac8e184832341031e0cb83870152031c1b0818320620d2c3e3862f0e3e03cc077852323f22bdc0138ffb13aa123c8d940c7832e0e1c05487c7095a066406389190a1f18b4385851708d6478a256c38701521f1c038843288d714142ed44338ef2037436b920c871b400c0f34387886616ec81c841506de1de438d871f0e2a0e1c1c64433832e0dbc38a871b0e3e10cc36b91e888671adc1df92ad0c76104c38d871f0dae470c08684891fd510561df903906de1c6c188871f0dae1de44c19204877f16ec1c442af8a0a36820cbcd95055e08cc1b78415032d0abe1198d9508d61c6c0c584ad046610a492480e3055e42b481c836f1bae18cc7558f2d0866241c1df8cbf10da4be433a90e488d708cc1b7863b043210442148d95032f065c6bc44138cba4d5432b4389a0620d2c2f28105267d0e1e36b876724090dbe1b7838707121c6c54984190752247c68b43df8c761f5a1c5c5150b990e261b7838907be42b438d838b19fe185c9bd85b30a2a33e42d8846a87170dbc1c4838b07bf1c6c0c8899115290e2e38d838b0456345438d80ff16810e2e9bd8d1487130dbc38d8a9307120e1c38d850e87130f7c20990ad0a520dbc38d811f059233d468d838b19d50b2608f861d0c761e4c6518ce307124a1447082c888271c6c68b43df870e25041c3841306de1c6c549871b04120f7c68d8ca30a1f08ac5a04413870e0dbc26581910b2e146438d84130e4633d4214822b0a1d1c8e38d8d1a8e3b186c2e6933e8a1f004c5a0446b8e3633c43b4863b0cae1c7c0b6851523ee11ac8f443e58a32104a1c3c71b19f90dbe38d90390c760dbc30c85130a1e4fb467a8d071a2e1c5c3b789010fba20d41c98cfc86df0dbc10483de86df40e438d8cf50e361c7467e836f1a2e16ec4cc868f168233ac1c382f521fe346c30d87cf14ee341a1b7c71b19fa40e43b7836f11fe240491287dd0b1a346c30d87cf07ca341a38ec71b0e3a1c8c68a90390e3617040b1877919ea345c3b4859f0dae47b2391c71d0e36341a38ec71b0c7614543af8d148e2733e43138cf28e1f16ec34747098e82183447246858c661a1490b470785f2294c89143bd9d5a2cd42a74093804e024c0c283bc8a7314e44d1450d887a1432374c0b720451b6e92b94048d674e5445546af965a1bc45c446a793ee2efc3788c168d3b291460a4695966e28845c342cfa7e60774167469194762e1436143cd879a1e6a346cfdd035e430a299c2830a65199e1d480468b33088425945038a0640cc2cc45538966154c11085de8cc7033ca3346498ab61314110853e8a9b12bc2d2854d0bb2189c2e94647a3ba480c81284db039118fe36b863e8267074409945258a4a5082322c0010c870fd487b464181521f1c31fc66b006d18f63c99457221a2332000c0011c4d18c600092a48c5f00043dd40a9800202a20c8c001032118b60008b1a8c4b000455d4609800238a2303c00113d118160008c9e8c07000469245f7800238822efc0011745176e0008df28bb300046be45d5800235ca2e9c0011bbd171e0008c248b5b00046dc45ab800234722d3c0011c1116960008de48b470004615459d800236fa2cdc0011c3908de00082368b330004604459380022c3a2c3c001182515ce0008bf28ad70004600455b800230c22a9c0011b8d15360008d9a8a7f00046e2453d80022bd229dc00115a114c60008bc68a5b000466a452b800230fa284c0011931141e0008b6e8a0700045bc44f180022e52276c001164513ae0008c9689cf000463b44e58002383a271c001171d13860008e0489bf000468944dd80022d1a266c0011a0513160008ba08987000470c44bd8002364225bc00115c912ce0008c32895f) (q (ReplayFast.packedGroup 6 0x3a419282c5085a07a209ac6b90161032e103800521d615542f685f5000a1f5c05485590e7a07ac0288065010e140408289f905aa139408a81c9157e428a043c203021d014603282ef001a002c06784570cc60ebc30b85150419001603282ef0196021c00580cf000a079c0f081b7026a1e4c20586d70e3e0a24028845b0516092413b83b10df61de488692ad05fa1b344ce424986da06241b892ad0d9a0922145c40b0df226ea124c30104910a26a0c806105620ec42aa836306d21ea2106d33f062506de289820c826b01940f380cb010e06dca0c8134836f032c043800b000a01940f381e112221b5c00480cf040e06dc9568b85075a0db41b8802505120a2c7e98f8f1f463fbc2b081f916d90a2e24491452036441c84381f905062c5a144d01f22924e7484741e9857e1c120dbc6390a3606241d880390806048c16286eb05161fda09ac0611262155439b92b882470f9c5ea40058196081c05480048197188430b86230009021e1038087019600161d783070a52019417781e703c20eb436b87cb275e3fc484b80050a2e50641be866b018e13aa002c2a10996035c00290248197032c2f685570aaa1a94230851301ae20240ba865c8197455c033806512e21b5c082810b22ae07842fa85f90a3627e413686890246100c065412380ca07840918971021604142fa89f9004e06141d881e6819700e40f39419026a0b14a138543019504d696f80cb84de0022043c06505de02a436b81e703c220b438f89fb0bda17d4091851d0a3625c4136810b020a27e4013818500ea1de41d886cd133a4432032c08f012a026c08681070202032c1c8861b081601942e08971089620b42f689f9036e1a0c3a74065819604341c8861b27da19cc043802500c9021e06583910c3607a4181810d27da026c3398095010e0a240ec81d302690a2604380cb0722186c0f4840b021a0404083809b012a023c1778413089617b42f989f915ee1b2c351942102f60d0421683c6810f032c0808107021a07741c5844b13f1019606583910c3607a404d86d7021a04040838673011e019404383b103ba104c22585ed13f22bdc17f813280cb026c9f68009012a058408d81d9073201945fd41e9821a0d8499f4087812a026c1c8840b0256032c36b810d0c364fb40808107010e074c217826d08961edc4fc909915ee4ed40bd81e393062cea043c09501360e44205812b0196043430d93ed0606078c2c880868257443c22f923d1251021e004840b021a040408382ef04ba021c39e89510dd607a4088812b1b461d1469a412b8dae04ac212828918d63114282880485130a2418a83a120e50a266ac8d3b19d2141431a887c810f1b5c1f287a5010e0a24261408799f2317c6cc80871a650a268bd91d90a0a0a246ac412b98062ffc5fb8bcd0a0a04aa09ac6d708160404083810d089a09044e881e91216515c39e83e5001213541ce82a70a0a0f2c09a8c2c89ab13541108727170513565d78b0715ba30421f2c6d700120f94261cbf90e4e36921c8c0cb0202041c086809b0ce61b5c3e1865d0b7607740ec81d30b8212b44fc84bd08060e4225ec70d0936482a256c5e70b91126e01289ca88d7186437b8b590bde4442225c5e7261510ce42c93ec885f0afc15a809b00720404083809505de10cc2f385eb13f22bdc344842e88670afc15a809b0072032c0808107021a0bbc99f86570bde17cc4fc8af7085f05ec090945e86e70dcc9d743e5854e0e742828c02873b414c15384db09aa40621c8c095011e2bdc365852480d72ea4035916c8607032c086865d0b82074c0ec8101020e186c205865b251e1ecc2f685ef0dfe0ad40588af7024a5084181875c81970ebc04d809507221b5c065439180e2031c57384bd070e14fc275859b07ea04ba065c0a9021a026c33980cb06fb1f2c8ee864908d60022065c3af080602a40808107021a026c3398095011e26fc065813b05f61fb41c5834506824f5c28181e9121613e42a386d70f960df21c5caf70fda025404786cb021a026c1d681d10266077436b81430bca17b432b80a90f9615349eb837da3ba47bc24291c6862f16ec00942098282064418b8cbd04121454004839106fa0e2c0098cbd0a2a37d42dd8661121a2e5c22285a923390e4665e861b20d2004c1c5c2211b65004e5b8801317390df60a08191062e32f41be8df507162884110824487171c2c0a08191062e32f41be838b062e14540a08191197a08246fa810d07224f540048df50796511c421439182164f6c5b8438b8e1632f41be85151bea0e1436b810b07161ba45b8438b882e0884a168a2717490df665c834b84422cba18bc14103220824324810b1a850b8e3758950828308946d940b981023fc201dc0851859004e0428013017214f417181910a26328c0a0803b14c502e605c80851722249c60f40b9802602142af82090076139430d934b0b8202e4044814f089244343a985ed0ab225c40b4915725ba4b7c5c281e085c7004c52341698a2a17142094085810a05a45c841f78c6606362ca851912ad05a61f98351191504d620c9265120216543b3878681bf328c3e140859c0e021405489410bed02160fb801302aa037c6ac403b9c262e442728635082e08240aa8d59073a05a401d84710b82361c9af816f0ed61454449831680772d2c1fa8d59073a021420b803b082e) (ReplayFast.packedGroup 6 0xb040db412b831a007c02882ef019617140f480c7085a04f43c986d700ca04ac38186f9056a0aec04587ad0e420c9485590dc8257063400f813d0816032c30d85c5000a4a3c32a820303061b5409584ff019e0902101c73d031a007c09e840b0196186c2e286d7000a01941778335064a080c1f3832d058a403c06b86dd059d080e065813d0c36102c9478655031a07a400f805105de1714063842d0f2616ec5a5800500ca4e8408781eb04ba07de2c7812a83d71b5c48681eb09aa130a0f5c505054d063606585c502e607a2028c0cb0b8a07a40638009000a032c2e2813d0816007c1d682f904061b5c03282ef031a060c32a8050831b032c2e281e9018e04f420581eb0832007c1d682f9040e1d2c00282030dae16ec5a58065041203a40c68467176a07dc5d942098816186c1778655251e26744ad86c7201e11d41bf418d81d208842338b1f164218dc0c6420788163ba44a841eb827a102c06585c503d2031c2dd82ef03d631146338207175507ae00280cb0b8a04f4205801f075a0be410181e9018e186c3c986d700ca0bbc0c18513020a195438f928f0f661be415d808b0f5a43741ba900f03d606840cc41eb82da08ba0c1c0cb0b8a1b5c2dd806505de03a480790dd0572060a00fc0cb0b8a07a406385bb16960014012801f18ca319c5d582091895007e0658b4b0b7600942e281e9018e04f400282ef003e36dc67f8bfd1a721c541d0840912a614146d1401f81962d2c2dd80250b8a07a406382ef03d62f345818bff17b6183c211801e83d7032c5a585bb004a07a409e840b05de07ac1d08d3b19d2081e38a872727861cf417141eb81962d2c2dd802503d204f42c88b4b05de081c0f58b4904131d1439342079a76340431b88270e8a23220f5c2ef21c233a438a89530812141469a41e9819616ec5a58591000a0c5c0f58dbb18d637043b381e91ab21d141d084b111221e320f4c2ef00ca001406585c50dae04f40f481eb1b3a36ec63585bb1b823414601835d1aea102c1d682f903ea080c12e80e91bea403c2228fcd22be0a148a042038daa448409541f58a26195410441eb8b7607aa0f4c0cb0b8a16ec00282ef20721adc13b81e903d7021470541e98ef21b5c6358d051aea260c1359150827b1f0c09e41b781d2060e039810e827b032c2e285bb000a0194177814d027a060c6da8d9d19f236646c986ef0e2a1aca0c1c13d000a032c2e285bb01ba05ce0638008827b0bbc03280050196171409e814d8a26035c3c0810f0b1e11aa09ec0cb0b8a0014032813d0dae16ec5a5890d097904f62e280390dae16ec2da895b0a2619443259417255a19e433b8015002e13242938f6b0bfd03a66f580e9091a11fc7e940e99f9a121c8c640dd810a379a065c2ef0152032c2de87cb0dae18c49c140cb875e02a403282ef0f96032c11a40d9a8060992065c6310e3e3fec06583ad05f2461c142920704b64572065c779019501c605487cb00e21de4318871f0197037490d4051928e257436a900f12b5001600285b70b820ebc369804700a20e1c275859b07ea0d42028c5c3018e1704114822109c50016002814f075e0144029c82d27e901460028149029e014c012814d027a0ebc02881cd00be049c1778cfd004a36cc1888da11a6e2da45fd83f90c2648c447f8903101a1f7c58c81fa80bf26149f34053800a01440e6814f075e185c177937b0cc218e428d90a10b12145436383b100721dc41b2836b02461c7c3e183090bfa21ea028c005029e0ebc30b8149027a053403282ef03ca0144012937b0a360d5c0c180d9030e06242898515052a09dc36b89c121ba017c63884430dae053c13792ab00a606d202fc305058a102c004805f01d2032c64640e9a81e2eba065c6ef0445017e6fa8d59193626f4444405180ca00140a783af03ca0bbc028903907be0e2420a93af13061de46358d0502e635d2028c005029e0ebc177814900ca07940288db5105a102c30b80531b2a14544bf805f0d324e5c36886bb0d7a15444a886eb18c61c7c0658dc10ece05b43f240cb9b5e05b4359405fa8a2130423d85510661014e20587930c2e04f40a6814f08fa1b5c4e3826f04da01dc06c8189092e1a040fa874900a501461d7879926be144c6d9879926be14046d086ef0db62da2002c06503ce01940f080cb0c2e18841d787cb075a03a430f86230bce178c002806505de4ebc02889f901de041402f813508aa06dc32382bb0c8106de9dd93cf11f504d62ac86bd259e1302028c0cb0c2e0e1430f8623000a0144177820281d3032c30b861f0c461884300800500a2019417780c303ce0784344838509ca154c09a81c881970014028806505de081c06580d7057a030c15981e703c21a241c28b6101d202a40f440e98fae17b42f885f30aae10b41f583250761032e002805100ca0bbc06583df0a2a1f5c0f381e126f6043c2f9827f00be0a54174836910f64d7a065c0cb000a07ac103805100ca0bbc1d7893d03c20e141d681b701d251642ab851f040600544fc80ef0345080e054868903d313942a981c9157e04d63778645008d03a605483af0f960bbc49e83ad275e100c032874d01d204d413f8689021e00dc252866a826b005400e829503460b144c289f3026906de1d78005127a0eb403281e1080602a4065845503d60144177868f0a3603642ab81f5052a))))) (q (q (q (ReplayFast.packedGroup 6 0x18688b8412809f152413c401f81ae18ec19d878127b200840768b4b0002088c3e1840b24d61c0c162854707c209e4027871d043a06541db801f017a02ec839404f9696008431d87810446000419d87c324d6151c13c80d70e06102c16283e1041a043c07793d901da0bbc2dc8453129604b41db801f040e00bc01540218c7607c4177802105720aec15882b70d52013c030865f045e236c99f865b025a08349ec810f01de03cc4c286c304261c7c0a1846308d2124c07587c30ef21b3435640ed8002064406b86190a2603b401082bb05620adc88e891b103a13ec5ac804f00c217d42fe84ad047a083408780f3130a1b2c3618213024a0cfc0f4423d80020a72117d37b124a118a113c7c3095903b600081910a2603b430c80d709ee12b412e87c281db00040c8851301ae0bbc076863b06764f64106810f01de03cc1138453129609dc1db8832844f00040c880ed14e2087628980d70c760cec106810f0f02088c10993d900020bbc3e1926b0a8e17340ca821d040d088e06b82190f861c0c09b420d8202445c10b4209832e2b4a0f5d107050e3f4a076c001032203b49ec805281db00045388001032203b40f582078002014c1db828121ba1f0c9c7926a83d703b400081910a26186406b8b4b05de081c8ab86f70b221f0c0f58a71081649ac88e8137058a1cf42a3938f07c2014408783e90b720a7c57183830ec2083452a8a8d08420822106c419122628c4104c6352779081e00081910a26035c5ac81eb8002064438182bf01da07ac02987c314e20a0433583b926024e3c17c84f481db00040c885130c32035c177812d040e197435584ad0dee13ec2f982b5057e03b45388947008612ac471420785de00040c880d70a26186402987c324d61c0c9c7911d2812043a101c5610ac643320fbcf8f03f23e8a0f5c0010322144c30c80d70e02207427d86a5095a07a693587c2826f0f3c09b41b78cda01842a4843b1c82437403c418d877206440c68a290b7e16e40ae846506ce10ea0c6c3b9032215fc22e8461145210ec2d98366818f19ac03c403b8076031c10f8425167a2d9c48f871516da254c2dc8922818f2fe45e68423018e4dec2dc8bfd0dae002448687f483070644002841f0076060c5b58b671416182c37783cc8307087c20090df17f905ce20c808682d304f410f8bff05a62f3209ecb6d10822cf2063c91f17fd021e112822b123e2c32038c40301ca4c242bf92bf135d00ee01d8b7080cb10e401dc22b043e300a017c77907520edc972801f017641e4115834e80571de44c183971f9206e483c401f876e0d02002c19100f2107c1158225074a0fd45838afd0b5e2c42000c071005e100c01d8001003e00ac28a844b000a0194177861b105a4fb438f80870dba0acc16086bd13c9021e4168515021e021c2c7846528c62842038c01f000200ac28a935e805f00ec0008b4b0056007c0028065162a01c41d8802f03cd01c61778065000a007c015800116962c5428a807126be102c41680c703c24f4482286dd009a436410640c7905a102c28a818516c20834822800d052a11a423286ff058901c601580010bc605a201dc001044e00aa000c3af003e0bbc000868f00e10006054800505de08d401d84cd0c0600042d5403b85de08d40548005007615ac2e384b300030004018403b846a02a40028421008e045427080318c1a08f2015c01f000a0194177803109ca00ac6fa803b1b3a36ec63584450dae16a48cb86d508be1f4c22e9149001627540f3866d25a900ee00280c705de019400f803109ca00ac486813d00761adc95686d704de037201dc173000a00c409e8221007505ce09e803109ca2d2c009402b867600aa09ec0c7006213945a5801f000a0bbc347863922ae37d448683cb027a2dec22286d70b52465a09ec68f0c72455c6fa83cb0442302c222871f034204ae36b91a0818f007c01884e5169600941c4835f172100c600f800500ca0bbc063803101520ebc36987cb0dae47bc7f88009091e12248d391c70daa403c31f403185de031c018812b0dae1c7c0d087c3240d04ae01882ef00ca001400f80c7005605cc205871f03421b5c8f480ad23421174a1880cb8d4a2542018c03102e6032c282895280631c5401882ef169608845a040cb85de0194002801f018e00ac06587151a21032e1778065003e05cc38f86d71fd647a42488952815b123c7f5403185de33f4188817305de0194002801f018e00ac15789528057144c06b880927be043c2c7910e803f032c2e281e9018e04f4205861b0dae16ec5a5800500ca0bbc0c6801f00564a3ca2b86550e7a0144486866301d207ac06182b900620c9419586cb00ee077a028c40b01ae09740fb810e8063032c09e861b081600ac94786550256063400f805105de17140f480c7085a1e4c36b800500ca069448680ad2742020c7878f3d006238f2056c18d003e019400280cb0b8a04f430d802b28ae1d2c205928f0c9a19540f480c70f2616ec17782c5021e0a54091885d01f100ae0c6801f00a20bbc06585c503d2031c21685bb0ef204f43c986d7000a019438186f905820aec01587a50cfa1c7c0568f6b0f5902b6192832b03be42aca4086cc8057102c30d85bb0f6600ac32a864d07c602b4087412b831a007c09e840b0196186c2e286d70b760014032812b24d61ecc4a8890d0caa) (ReplayFast.packedGroup 6 0x44ec08d815b02ba033c12c901721da135c051402f92920a847de8fc503763e9408d815b02ba033c12c8f911f6e135c0e0402b85de1c7c00280ed169600ac01780530a2a01c2029c94908fa014a015c2ef169603b4002871f00560a840488fdd0d1a451c0dc81c5211a474402c847d090652048db405980b201c42df830d052601fa048c2ef0e3e00140768b4b0002041428a803500a601c6004819716f608ac6ce40538dae02b40cc847523d100d610b8079001202047d781b31fca404c7f5402ba01e00ac23e86d7033100ae01594250d1a041428a8fde805725249d78375005600be7ee81c322d100ae082851509a500864108034803f127c9eb4005804200bc2098005009a0084017801f01da2d2c00082ef0be217cc31c871f005601c40898323013e01e40298090813f00040ce82eb06d21fea048c0911f5e06cc7f24091835e071485382832162431434d939680e300ac177871f0c7200140178021003e03b45a58071009a00040ce827905d64d942a8810f08060be415c834280e3013c029c1a1044a05b2027c071009d00ae0178053005501c60e381b1218d013e8b781b3216900ae002844308de041c010802f089604044fc8639003e08e4177871f0bc603b45a5800126be102c4a889c70d4202442c58143077228a40b9816d22f10016010802f00be007c0768b4b00020bbc0278107008600ac02983b9145211bc00285e30c724d7c20580710e7a05cc80a813c80e3155c44b8950800b195c30d800480bf17942854051a21e246a002d413000a2da2015c02b0806013c0838021005e112c08089f900a6017c1a38345257e0bec048402b809e0084017800100a60edc028802b00bf27d43a9935e80a3017c234404f803e008401780ed10e20bbc000804f00be014c1db846900a200ac087858f28c5017e30b80410bda111c9af404f877221c2017c0ed16960004027802f0b7e12ac038815d0772017a038c02f095616fc010801f16960004177809f00e24c7c8988443003a035c189407180e200bc255804f01da10ec1d583a918c5027e038802f095616fc0278021003e03b45a58001013e10ec1d58078813f100c00082ef263e44c400e811d01f20d0c15c810e80e3100c01784ab0b7e1644010801f16960004177838500e24c7c19b9131003a03e408780d7058225440c14071805e0bbc00f80710e7a0e142dc859101da2d2c0b9816880e300bc2df8001076e0144201802100560aec2348b5912a201863e186f680a3035c06782b928c600aa017c04f0042007c0768b4b000200bc083938f00a2185c2a48061076e0ee401582bb257e13eca2b822680c31b5c2a48079075642cc0d3907280a300bc021938f020e008422f926b0f8611aa017c021003e0bbc0178061029a01443e1402f809e03b400086170a92151c2a0802f257e01c41db802b077101c6a1c805f945210ea017c5470a92008430b804f003e03b45a5800124d61f0c32d802f076e06a2027c021003e03b45a5800105de445c027807100be1b5c32980a526f606741b3809f0a8e4afc230802b077228a40db40a580c2035c087858f053e443c88e407180022d2c02791170042007c17785bf0b7212a40ce836700e2027e06b8a89021d01c6234946308ca00ac33680790772390486e405fa22e008400f8b4b00020bbc02f814d00c3117c334862880bf013c88b861726f6151c32d819d005f017c15d802e80bf00bc15c8b59257d00be36b802b0772251c03c402b88062caa010c01f16960004177810b0a26145495f80210caa00ac01785b30dae0d9c03884610cda3904220402f8056008428986550a2a4afc086801f16960004177845d25ae19b472080c68057008432585150a2603943288655257e042c086801f01da2d2c00082ef0056117422f92d70cda002c13d80c6805715fc95f854100560afc350818d068e0d2417c83b6805700e40d4812311e20ee2010c5130a2a4afc085810d003e03b45a580010042217c02687d305e6151423086170cde1a6c015864f0072048c16283d5080617fc0ac801d099100ae30b80790172027a010c5130a2a4afc085810d003e03b45a5800105de0084230866d0d36390406384610d4a117c30b92df257e193c01c802b10e2185c1dc94570f8500ae2a29365024623c2010c04d06ce21c4010890d07710086889866107721f0c0ba910c803f00040f8863b003e042c08285130a2a492410b821b257e0f6c09b8429086e4b7c30b800d033e16cc28d866106321fda00fc01f00be07c4000802b076e10a41dc840305f20d4c264863b043240ec010894b009a0d2402190ad01da2d2c177871f082602f427784e9119a12a4329866b005e05b4903402f84562c72015c01f004218ec0768b4b00020bbc02f8061057a041c06780fd017602949248217017a4ebc1ec804f032619a4a318343095200ac86e802e80c3017c00f80210c7603b45a5800100c2040405d80bd0186194c30d80ef026e0864027888301d503be19792c10b960134075ca2920f606e47e540c3817a18ec0f8865b0f861e4c14584c90bfe030c15a86a12862247423285b90b96003c026852714521ce421d821310f5030e20587930c7607c409b8951043215bc46640bd8c7607c430b85470a82196c3e1840b04f902ee31d841280c318ec0878061042d017e31d800d003a030c077805f021e)) (q (ReplayFast.packedGroup 6 0x3802022c639250a042c4b4403b8c7216ec209400984660024022803b16ee0fcc0cb83bf1bce0d4463c404580762ddc1158209001100ee04f8009046600ec20680451af2065c05d87ff01b9027e0048233133202d4164803b801200ec6bc867b001200ec6bc90ad013e40e42e687c30701027e25785a51282174a01dc393069a002420c803b0e3602b404f80bd01862ddc5a580af0856177453e860d12223302057c71b151e24444cc80ae81870bd430a925921fe17746848a8f02c6342a05ec3ef0e362b546878911085604a46f18cc9108a2d2c4b98b76813f00ec05680090e3608ac5bb8b4b013e343c2158cc8816b03fc9bd409f87de1da41c984190e8606b440185d10e4a06f4873403b8ed20e4c1a680090f8a12bc1fa809f0a7608ac7288b770ba61ffc1d9803b1c05027e2578393069a02d425180bd0ba615341f68999013d02f60b18927004902d63b48393069a02f40b180b509cd02f625785d30a9a200438440ad8012065c05e8d5900122b3c488870f016a02b205ec009032e08ac5bb80bd0ffe047c06e40bd832e356205dc19701522d2c4d08d4b198e10ac68640b98d161f0a05acdd7074e02d446584ae816b002405a819701722d2c9318350816b244405a40b996ee08ac56940b5a07235e420c838f016a37a455c800124c502d61fa8031025e3772057cd0f1a121c4c68540ad98f631cc4a08c74814b3e8c840848d2115028e9568015002e103a04fc4a30ba604c45bb40998bde1962043c0870cca20941b680751f66281400282330c72017c1bb4097803623a2043d0a5104a025c25f808706da09a40b283850132027c2d24099810e209404b84bf0132002204fc4590bb1026638d9424812f0db40e88099033a024638d801b09c9021e412836d08fa039c002407f8c2a137430686110b561ad426f407182c20782036caf70a4600aa031c0af07d500be1d683ae8057023c0994005800a00ac017405b8ce251fa02cc5910799014e30d80a8809f013c0298c431909014e37886ef1875013e6fa8c410dea326a020c45d286205aa01ec76916b900ee2518743095d006e00082f100360004296401b808e01040fe85ef007a006c01d86f107fe138c2d3893f0b1a1e842ed860d01aa0b0c2704041803603dc01d822b24a223b491184b70b4e40d438b8118807702a408a40358da21af436b402f9fc2001401584851fa500ae24881aa800b3f6c8e784892369000600283af0806000401582d70322011c112822880570014054800105de18c438f87c7005e18248c383b7215a12dc015817f099a4cc42ce402f800a02a417786310e3e1f1c7c281f1075e100c00082a100323b4c18780d3048e04fc08f85e9076a178c17589b70c4a0dcc75b8f4d230e45740878ffb239a0cdc1998517243244d423e8693050602d2015c53f04561312002c2ef00022d2c0768005005608ac0b6402b80422e4438a836e800b001431d80ed16960004010402996fe087c1158bf88043504c584822516d10016177871f000a03b45a58001004200ac8b08029232a043408285151fa201c401a81c52336404c23a8198805706ec0d881c3210642ec0208fd080530084177871f000a03b45a58001054200ac7e881b9035e071484190bb2336509408d9143005e01c43eb830d02ba056c87e830700520a0c128852e805f11f42439481232100ae280802105de1c7c002803b02550086177871f01da2d2c0008021021a00bc029802b00e211fc027917910f2458a027c1bb0362013c2ae909510f24222027d0cb10f242fa015c001169603b4177871f004200bc08087d7012e016c02c92e5042e01e41d5802101da00bc177871f0002025c5a587d7020e0404086805300b60164972804f0b72085c0ae9049202e42d401584d704161bdc606405b837a06ec8b784b522f1016683a81c7212212d484a4053a2d206ec0d8908d2186010608d803f0aba1f5c0ad402f80420434177871f01da2d2c0008053008247440178058808316440de81b30082423429090c280b31b5c8eb405380420bbc38f80ed1696014c038848b08fe016443c93d700da47a42b88575212a069c86540598dae470a029c021021a00ee209802f812e1f5c1c28101020e04345a5800105de16442dc83b7005e12b432d86f713f2186c4a58182805f00041dc8403076e0e14080810d047600ac9f3818b136e236a015c0050f8609740768b4b05de05cc01d402185de1c7c00280ed169600040158501005e014c03884130b7200841dc83b7035e016425d92070ca61f0c11d825d21960be42018369103e0fac15a82970c79016600082ef0e3e00ac0178b4b01da014c038850108260edc1dc82f9004206bc0dc85b90fae0e1424e80630d56196c37b85eb2136434c8e68059201a509402d93a1226a4574299902a80c700041db83b905f20e14177871f000a03b45a586530f8608ec12e869927764e5c368867900b2272498b812310f62ac40f98e9106ce056a02cc4110852021c01d402185420ee41db830705f200841b4836b1f5e3fe40d38fa51fd612747eb806310fe403495d82571f6d00861838e471c8a0a8419093a11f6e3e44010825680a711f424686d71fd500be0768949005e11f4245848d08fe3f94a408fd6805f03b44a48501000a2d2c00082ef00e21f5c017900f00ea4b4425d402f929200bc0dc81c320ea) (q (ReplayFast.packedGroup 6 0x3682048c09101fd04b634a8b2f0de61aba095c0011b6a034465c86f1048a37d208bc3f30ad904561dc86d71f8502de2e1815681530eb417c8aad079e0de2046c133238102265b580bb16cd021632a8ff080f347b409991a480af032c1534055a8ca043a023d01102e2015c426403787561d9c49585a1078a1e3c155883b11cd00ce20387930c32144c17c83ad025610f40968f63202213dc27c87a50959004e17c84270122006c00084cb006e004c6da8c030f26101c0a08191075a10f40968aad20060e3480881890b8a07d443980d680270004048803700aa004c61a82211749004e20c84cb0122000403c8b2500262c44268886524461cbc3b08033008d01e6203879309960be4048822b0442064404483ad087a021455681891859015665c834b179100de00080371b6a32c4203879301220154469928716d24f04a09824b0259015600d8b6918c602dc1fe86f3025e1454048805514760a3c155883112fe488c6d78b6517f500de01b8793080e02a420c80010036045437983f1060e0d3409881ed0c6e01e409e8b1d00aa13441cd872d1476219443393c3051e488c11f92870e2248d404691810e5e093c39984d9099e054c42d811705ed04f620c88d111b2488c436926709a22c8203cc0010036045409884190de6024409a812f11a22364911886d0e5e13443b0803300f104d658a801a8263024458441158de6132c17c822b03220eb421e812d071a092c2e293c101964a1c93c40a9812200045978221178100de0488001006e0d2c5e54037899600dc0c8822b1725025e280872c806f1bcc26580010e16006c01b8515021a00e436b80970caa480a04bc3ad01ca10f419e91ff22ee1e148f34037883a1b5c06591d4803702a408a8001003602a431680970e1600da023c225032100de29487cb0e82485487d9202803702a408a84e50262006c00080470ad614c42c9925111f211b401b4047808e105c00081310036025c30681770de2190c1d3803680b3077c0f0838500b104c600c83ae825f032c396409789c20ebc3ff8001012e08041d6814f005602a4272801b006e1f2c2a981770de204c42e1812f03c21c2c0e48ff726a223d43ef92030e5a20942809159026a0a0c80891328263139437886d702621b6c396850711b2181c0a341319fe2056409e91a7238e4044425866a825f170c22785110269025e27283af0ffe025c1d787ff127a02a4272801b006e1f2c36b917f074e011a08cc40107fe2cba081cb6b01762dcc505860d0b22146429b8899113a488c479926507761e7a07dc9770941019e385870d009e08c48f84043a10207e480c402f8086117c30b8066805707740e8802b01f6026c04a802f023201f601280010dae401c9eb807d01e6016c23081031962318c089c24d1a6d040e88f9107026643e203ec6d716da36946e08cb5019602dc08685fa805f043404d811903ba00bc9eb8103075a025407d807d0056075c02f81130a961b5c3bc812504420d3c59d41258ef2078a08cc1dd03a2026c08c802e8207026c01781d103ba040c08cc10d0c72017c23b81308207026c9eb83ad0ef201f401781d103ba040c02f831d01e6306a081c3ad012a026c07d807d005e07440ee81d7020502662f380988207044c08193d70ef21b5c079892123d9044e30b943a821328ac3b14103829a056c61140fb805e07740478095013607440eb80fa80a3014409740fba2ae17b4289935f018210fca1087f907610306289865d22ae17b430c812f12361e942ab910e80ff056c5b5402b805e075c30e921f07a22a840ee81090182017c015407d805e07440ee81d70c7608641ec93e7012a040c4c2805f024901b61c293c6805f00bc000807d012202a411a81d1070a0ec4089841900da14c425983f1006210c42e388670286489457b9351018a161a036c09b046a01f41d8811300da02a40e8807e80db074420c80910152023c04a80fb01e228ac6a186cb00da050c0ae81190ae6168c31385c682bb16642ef4119806208842784113876201f4048808f012a026c0e885d50ad6044c07180f114561b2c03681430b3a20542d64113812215ac054807f8dae1f2c82c820b219d01f60238235076202a41c2807d083201fc0838d43285a0464135843110d620bc146407f8152181430183f100fe044c2724009891e00220adc5a9001105662468008829b167c004413f8912002209ec487001104de24180088267120400440f988fe0022079c0f901e504c62dd8432825f144c9ef412d875a1432029c053168503de25480f682570eb438341298c421122091c0530d5901a603480a8823f014ca2b411d801610d201fc61d154200fc46341138de243da07fc00105e1008e94780230f5d03e610190c50ace47b207bc1910b824b5a079d0bd237615948e240ef8dce17fa076c6a70d3903ae33f86df127503a66328b170262312a073d0c52376414444a91ec81cb079c438819081bb00242c2927f04dd02762fc85f50af215ec1c1406b81361b5c004808f00be04cc110806a801f003c00b809c806b00d406940d78dae030a069c2cb09820022067c0090dae0b2a065c5050011029600480a511ae1fca063d2df01961182040c0810011001625f80050011030e25d80e9001102f613780088177111400440b58b6200260048d94815f1e743a18860815b0eac86f409f8eb6) (ReplayFast.packedGroup 6 0x2ffc5818be9023218543b587410f1a15dc3d1400d8006003400d40098036000c004800d82aa0ec2004c00d026a002201ec7411b450026006801b032201ac30d906927da042c08686390006000407f83b10dae1fb437d8407008200f4004811f0ea20cdc19a80dd03c250bc50085f50211002605f891d073e058c03c800900ae468c3bf919680af04cc09b8fe0807b01ac0c8800d0036000c1d886fb0c36101c020863901fe4fb4082810b021a0e140488001109600f40f090e9066e047c37580bf0eee1b5c086809104e6452402b808d1f5a3fbc7e68fbb06aa279a02bc0910002045c20c843110d61f7c04b815b079500f6425819107621bec20380410dae1e4c1c28187039a15ec98d92ab0dda02fc08f873d066a50bc50088cf00ae1044139914900fe045c21888690fba02840ad803d0f110286110815b183101fe36b808d03ee01fa035c01b001a18e4209801b00021c2c086800d03221b5c050806300d6404412187c30105028605085e50459028631c884b06ee083a006c0030322024400080a1001a0434051870b0192260407686d700a90326000800d0e16043404886d701da01aa051c1910006028400d800d021a0e1404880010146033406481170dae1de403c834f04424f1c49040cd8762101c15480c6819300040c880030142003408680a3019100268c691bb00123f4a064c6d70ef2260c03cc0792389028e136847303c202fc09e83b0811b00248a090f90506318a02acfe923ce04fc8e0402ba55a01cc02a400d812200ac006808d08be033a050c0030036064400085150136028433680a300f612e2051c0a10cda006c28a809b00021a6c03d80048143024400d8515013600340df8465011b006c02f83b102524d7a006c00d00162e140f08a090761022e336807ba52e3ac402a4077804611ca03ac0010e160244076806f9fee472c09b91ae80d73fa48cf800923cd012e3e9804a80d31bc43778cca80cf2ef418d8c0280c7024400080ec80af018c2ff404b80963f547f181331f9d012e0259199027e463a025c009026e46f2017c139154100461e9927b05d9000e0c880110006026c08681070202006c017804b03a607642e0854b00362a84000870b0dae02440338317025a015c8298b0680cf00043858091202a2ea482982210255012e086935f003500be04d86d701fe023c04a810d020e040400d80910c364a143bc804b00be112c3b192ad15ee00bc0928025167604eca1d86cb00d60d3a017c54b0d0600ba025c01b013617042a581d9021a1de4083928501361b5c0478091255a049459d834f04422ea480a40038022006c0c880910002019c2e285c100de1b5c03b80c30caa1944001800b170a077c0a2814b0096009400b80230a9e437402ecb1718ce31846328c371026312a00bc02500021c2c24d870d025647fa001c067003606442e286d7012200442e0806f00ee030c3288655002e01a4001854f0d920362001c0010322004400d80670b8a170403b86d7012201bc06186550ca2005c034870b0ef2017400140698dae024403780c3020a03fc00080230a9e01a405090dd0ef207fc8e291a5026e3fba034d28f0f5e0f3c1e9840702be0bb2011c6790cda02fc01140178036171436b80910b8201bc06186510caa00e407f801705be01d416c81df0ef201ec18593d1080e01a49478721011607fc7b3407b8ef21b5c000870b00f6251c001c04f03fe000a03dc0ff05b20b7c36b800128da3dac19c40178036171436b80910b8201bc06186510caa192c082803901fe000403d801712ba020a00bc015011a02fc00b83dd07ce178200bc0eb002e005426483c0811b4a3c3d783d5080e22fc4bc40838e16013c90140778036064403385c50dae00e42e0801100021f4403b864b0caa19449568473001619e43368677017e098c01180a321ba013c04140778036064403385c5002220ac0c8801b0022019c2e285c100ee1f4436b801b00024ab40398473002a043c33680e104c6055436790dd036a08c4905407783220044033801b0b8a00e42e080010c9a194c956807308e6005408786790cee03840f780a280df117c3e980c880cf06440f280110122039408d81a300ea01dc033877900dd019e00d819101ca000430e81550652052406686d70bae001486e810b250a1c2c386804f0462019c04691aa819b006c28a84b9013324dc9af406f8036079404880e50236068c03a807700de2e14000878b021e145436b809921ba03349e6833f064e014c56b80ed8256055c07640998dae039400081530132033419f833082a7054c07240998dae02440b440118036064404880010c7216ec07f8099019a00ec28a810d0216041436b81e5030e05f4008800d053204242fa84c706ee057486e82ed079e09c4139401182fa061c2dd80e50dae18e400880270fa6058c0b592ab21320cc20b5c5bb01ca05143e986d7019a0cc484c83bd21ba05a6129819a82c71b642be858301b902660c880ff003616ec0aa87ed01320404083810d15ee112c3b140998fda03fc00d85bb0c72024400081e501ca061c0a58a09145600ec28a810b0dae1d8c2fa8099098e0ddc0ae86ed0f86014c19f90dd04e5057617389d90d0e1c6201dc03b0035055e110812c82a7110c198414f83ca0394069811b13a5051e13680c2828713441d38884827b0cdc08f41318196)))) (q (q (ReplayFast.packedGroup 6 0x49c200ac18903c20b742138027017a4e4c00a816127a20bfc4bd92aa802b02f49c9818903ca00e431c86170cc2146c24b93910ee60d943e192ab0f4e0054077832d04e5009e0c4842708c21f4c337866128ee4c9c9c987c305da0f4c063401d803e005c00d8001004e041c069804901c20074016818926f601c2016c027002e000400f810701a6012407080a7000a519407e80ff084e201c85282ec804f03fc00d844b002e009c08787630136025457b803b02f601f2013c01f002e006c00080e3020203c417080f501a600140138385005e00b40f089d50fa611944bf808a805b000400f80d30f9a001400d8017012205940c4802500f6017484c80bf2292090c016812b00ce186c32b862b0062084440b8905115d00be07a80f10202006c000937b054a1a0c4c080b71455009e0a7868301c9007e00b801f004e0004a32810701fa006c07f84270dae00bc4bf9044805f1b5c24a869b009227fc9cb89ef01c1009e00d801f01fe1b5c04d810f01e203d44bf9045005e1a6c01382a508c900be0178385003e03fc00b86d70136043c07a80e301220094822845713aa05940188bfb0422205c482829080630f0c2128c1917fe2c0c4848bda805f007c07f80170dae026c08780f501e2445401d80e5118a024c0269044803f0b3400d4017803e005c942801b059a4d7a00bc0170036042c07e899303c2253c3bd80ff0a724d7a00fc017003611c400f85150132034a00fc01b0c3a07bc2eb80d3017a042c082939304e203fc1e883cf07a60f5c176931b2766005431c809d0dc5005e00d8101020e043404a808f04e200bc225802707a602c2003c0230006006c0c880010b8a16ec00f810d0216195432880ff0dae005c0038329250a09c4550870b07a2076c02b806f128e013a003c1910046007c00b801b01fe0b1c2e286d70ca21954082810b021a16ec2e08003069a00040128043275601dc02e8053000e012c0e781d5006240f441f8089202a07ac09b8fed0a6a3e8a029c0532095001e1058007103208da029cf93026e4132025d0b9217a04dc7d640318dae075455e8cb1094e00ae6ac86f31a69005e00d85c50dae194432a85c10bae0ab400b401f803606442e085c50046000c01580310096007c07b845d28621a945d68016803f0644011802b003616ec00f85c5028e006c2e286d68097006c2dd8031004a07540e78185003e17042e280010dae012c06180a50fa211e4074866d04c24372025c01f003617042e2845d0cd250c4352810f0086006c32985bb0f6e016c1e883cf01fe0b841bd40438036171436b8016805706440018023003e006c2e085c50056010c32986d70186175c22e866928621a94087804b002f006c2e085bb002d012e00d85bb0f6e016c07f82e10ff9010e0c88003004600ac00f801b0b8a035c00d85bb0b821714048845f0bae11743349431004a1a94087858f05c2016c3fe87b1093604ac90a402b803600ac30e85c50b761f4402181db243e409c3fe4043803617142dd87d1204e0dfa015c01b0b8a16ec015801f8036041c0ec8aa10b76040400090070222009416885c10b8a152c36b801f0e76010c07c901b03f2421a011c00300360644000815505f20eb4011810d0136023c02585c10b76074c0ec854b155a02a420380570e161b5c03191d5233e03e48e0404b811e043408381010036000402f844b00962bdc50482a280970eb417c80b10ec60f6c1e9900303963b72011c19100060eb400d8155004607940729243031206140298059214a2984504814b0002001424c86bf04ce048c031804b139e411202cc01b0a2a511c13686d70179014e1d681e5030a0394504814b02f6062407f842714560a64966911905d9008e0c88003075a006c0aa85c50b8216eca2382f900361b5c07f803900ae030c32a8651004601d420392af1e5238f409b8f0e804703fc21382f900024b34011870b0106018c56b402380a6008c9da4057884e1f44439935280570004015404183f608843078c188063073c4c98aa0801b1d9c36092648013032c8bf865522cd000e0c880030012003401880570036186c0ee85bb0b8207542e2809107621b5c20387790082260c02c91a5219a3fbc105815920ae04148ed405998322fe405d91a480af006c2dd85910122000420c805700b22ed45e28921028501661108b2f16420d3c0a140578002045c0364031801a06440018009003616ec2e085c50b220e14048800100ae04ac02c806b0dea2cbc018809100f2088460c40798c2202ec28c80fa806324b461e803119b101ae095809100d62e7c1108c2e80d7000408b93c680b306440048003001a015c095809100b22e241108c1680b300040c8801b00121704001800d00ae04ac6658091022e0e145338059183200c45d740598862219c9128f4104422e0202bc1db03ba006c2dd85c103aa17142c8805700d601645b6810316cd0166000806b1b6a04646da861500b201e46b58da31dea1d0451c88a480f336d430a800100f235bc0b7870b0dae432203cc51901761d042b440598c2a01646db406b870a08840358b9f1732285c5b1406b882e01ac5198b8080d7105c306864280af076c0ee801b0b7617040ea8591070a024460c805700d62c345898627160101ae048800100d60d646178bb917962fd43b5814280d7183c02cc74100b1015e04880011b6a) (ReplayFast.packedGroup 5 0x144c9f680010029002e00d8005000e17042e280030c32144c9f680010016004400ac117044205e2008c51301b60354235400b8036000c30c8513000e00142e293ed00161c7c0b68daf0ece481c90d805b24fd002e002801b000e171436b80030c32144c2e093ed0b2200046d78dad084a1d9c006920d0e821d143bc8db5006634da003cac30016001c10a80028017002c20b800300360fd40088221147e055412a8959024e10c4433884714e22a943a1831e80230004540400580360014001851319464d7a005c09114b50016002800781220812002c01b0006001c0aa80ff0036144c8ab800b0cba017c0088015000a18ac30c93ed012200049af8033023e2df40b2801704422d6c1298b8b08362e3200bc1650c56318c6b68daf083636b2005c00b0036144c32e805f0022005427980d30d2e00d2005c01b0a26197402f80110016005600d851308961864083809b012a13dc8878808802304a43e14005800a002e07f801b0a26202408780ab22ae17cc2f8861927da024406280f505ca28240f08691080e4d7a002c0910036306400280b30016000408b86190a264fb45d88c1b002a049c0088091101a219c00b81e50d621064218838f17d9005e1c29290802b03fc4ef80fd0036144c0f081e7070a021c20c843126be1dec3768869080e1f741a4873d030100460208b08801702445fd40058122006c28980011832112c30c93ed1762001485280472292165460d40078036000c30c851327da001c04d811d01fe002c12a80d5027228ac370400b81fe001c00d851308964d7c005801108a21bf40b8400b8136006c30c851327da04748ab85f30be2197437088090f56002a008c01b0c32144c32e800700be112c9af835b01fe026c9f6811d01fa00440f281e107624f4400a8005214a201c94b86bb24e100569dd939725fa49c2008c6b107620f240f3400b85b60b9451583eb104604840f040078dae006c289865d000e04040838095011e03fc02883950d0603043e140078036186428993ed000a4e4c136807303ca03fc01583b080070244000801b0322000c0118007002e007c00e8515021a041407f8015004a002c0088027272600aa013c0bd25be0152008c00104be03fc048801b025600443e880bd08c21a9402d833104e60db407380f3004e44a465a824d1a750046213802b017a118400880c68057409c9d9826d24e1002e213800b255a02f43e689d5009a03941b6802f00aa00ac016402f8d424dc414d402d996a30dc0a69148805700ac0169149049a441c09f8fb4805b31ac3798c60804f05343bf8cb5022644aa00ac18903c20054005804d017a4e4c955931b0ee6)) (q (ReplayFast.packedGroup 4 0xc00b8081003a0e942d981a501220894115800d077204548b38107001e032c01f8b06801b000c1158225003616e436b8017074a020400e81a5012200341db91671f86032c0839065160d003600d85b30122000c1128c190b721b5c00b8081003a00e40d2801f07f605442029065001a23f404f818f020e030c3f78274803f000c0488001022e00a40568012803b006c0868084802f318c0018091044a2ec200ac11901a20054308861516cd00563d09227016a04bc01e83cc8023001c6d7400d8c3a2f3a005c003000b0244002400780060244002800d0006002c11280071a6d0036001800b0746109448f400b800e000c048800100160ea4a398a2f278d002e0488767000e2f6c0008bbd1806000c2d0800b015e019c6518db4801702440008bbd07ee000c2d08767015e36d494280b3006e2eaa003c091000e2fec048800700022f043b68002800f000c11287ff084a1d9c00181670c6a24ac5b28901114e4c3c6324005834a0082001c0050016006c00380030c32144c9f6809100022fec60d8117278e0e9c5d840058036001400385c50b82000c65187c30021002e001800b01be0054001801b000e0014005864d00c2170430c851327da164400080ff1b5e36b42129265001a24043a288a71a6e3bd40198d6c802b000c00d80070c32) (q (ReplayFast.packedGroup 3 0x82000c00b0012001400d86390002455c00680691bee1bcc66b400d803618e400286570a2a000400591570e160034001400b80160014022801a801b02d436b91e68013000c0488065000a006c31c861d12d202e432c4005800a000c04880090282300a004c0910006089460f400581fe005c00183ab003616e436b8003002e020400e80050b660034004800f02623f6a007c003034a006c083800f007d002636b8003034a0244000801b0052002400a83b700260ee2006c01b0b72005c00180810b6600640054005803616e42d98003002e02041d2800d000a006600181a50032095408a89a90dc9003600d85b90dae) (ReplayFast.packedGroup 0 0x140008007000602441128c1a800b0044000c003034a024400d80010c3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33271 : (runProg 6 (evenMask 217) (s33271,get4 s33271 0) p33271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h52 h60 h63 h64 h72 h80 h84 h88 h96 h103 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3405,Z6946,(R u1 Z3 1)⟩,⟨(R Z719 u80 80),Z4595,(R Z7835 u52 52),(R Z719 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5263 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,(R Z5807 u120 120),Z2329,Z2329⟩⟩,⟨⟨Z161,Z3645,(R Z7251 u52 52),Z161⟩,⟨Z991,(R (R Z4958 u39 39) u103 103),Z991,Z991⟩,⟨Z1820,(R Z5384 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2516 113),Z6156,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3883,Z7529,(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1293 93),Z5061,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R Z5536 u96 96),Z2030,Z2030⟩,⟨Z2779,Z6524,Z2779,Z2779⟩⟩,⟨⟨Z544,Z4232,Z7725,Z544⟩,⟨Z1411,Z5158,Z1411,Z1411⟩,⟨Z2233,Z5674,Z2233,Z2233⟩,⟨(R u60 Z3056 60),Z6692,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7021 u64 64),(R u65 Z30 65)⟩,⟨(R u16 Z780 16),Z4651,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1567 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),(R Z5864 u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3715,Z7310,(R u1 Z206 1)⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨Z1854,(R Z5432 u96 96),Z1854,Z1854⟩,⟨(R u113 Z2554 113),Z6256,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4091 u39 39) u103 103),Z7548,(R u65 Z446 65)⟩,⟨Z1335,(R Z5082 u84 84),Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R Z5573 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6566 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z563,(R Z4327 u96 96),(R Z7755 u52 52),Z563⟩,⟨(R u60 Z1428 60),(R Z5183 u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2252 60),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6757,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,Z7091,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4914,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5323 u84 84) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u16 Z2442 16),Z6010,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u72 Z275 72),Z3764,(R Z7371 u52 52),(R u72 Z275 72)⟩,⟨(R u88 Z1137 88),(R Z5003 u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1870,Z5466,Z1870,Z1870⟩,⟨(R u113 Z2612 113),(R Z6398 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z492,Z4138,(R Z7591 u52 52),Z492⟩,⟨Z1354,(R (R Z5107 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2164,(R Z5606 u96 96),Z2164,Z2164⟩,⟨(R u60 Z2958 60),Z6610,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z580,Z4462,(R Z7782 u52 52),Z580⟩,⟨(R u29 Z1471 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2281,(R (R Z5739 u96 96) u120 120),Z2281,Z2281⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6832,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,Z7181,(R u1 Z101 1)⟩,⟨(R Z931 u84 84),Z4932,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1761,(R (R Z5364 u84 84) u96 96),Z1761,Z1761⟩,⟨(R u49 Z2490 49),Z6064,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z298,Z3860,Z7512,Z298⟩,⟨(R u88 Z1180 88),(R (R Z5029 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1946,Z5497,Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z6442,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z510,Z4195,Z7693,Z510⟩,⟨Z1388,Z5133,Z1388,Z1388⟩,⟨Z2197,(R Z5639 u120 120),Z2197,Z2197⟩,⟨Z2999,(R Z6660 u52 52),Z2999,Z2999⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4538 u96 96) u120 120),Z7810,(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),Z5241,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5770 u120 120),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3339,(R Z6863 u52 52),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,Z6951,(R u1 Z18 1)⟩,⟨Z724,(R (R Z4625 u39 39) u103 103),(R Z7840 u52 52),Z724⟩,⟨(R u93 Z1534 93),Z5272,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2333 45),(R (R Z5823 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z165,Z3671,Z7261,Z165⟩,⟨(R (R Z1011 u24 24) u52 52),(R Z4962 u120 120),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1827,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2521 113),(R Z6210 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4050,Z7534,(R u72 Z392 72)⟩,⟨Z1309,(R (R Z5065 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2047,Z5544,Z2047,Z2047⟩,⟨(R Z2783 u120 120),Z6540,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z548,Z4246,(R Z7731 u64 64),Z548⟩,⟨Z1415,Z5163,Z1415,Z1415⟩,⟨Z2238,Z5688,Z2238,Z2238⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z6706 u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R Z7030 u64 64),Z35⟩,⟨(R u16 Z787 16),Z4668,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1591 93),Z5296,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2365 109),Z5974,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R Z7314 u52 52),(R u65 Z227 65)⟩,⟨(R Z1118 u24 24),Z4986,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1858,(R Z5443 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z6292 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z469,Z4096,(R Z7554 u52 52),Z469⟩,⟨Z1342,(R Z5091 u96 96),Z1342,Z1342⟩,⟨Z2136,(R Z5587 u96 96),Z2136,Z2136⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6578 u52 52),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z567,(R Z4379 u96 96),Z7759,Z567⟩,⟨(R u60 Z1432 60),(R Z5196 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2256 60),(R (R Z5721 u96 96) u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3198,Z6768,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z7124,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4919,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,(R Z5335 u84 84),Z1734,Z1734⟩,⟨(R Z2456 u64 64),Z6017,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z282,Z3773,(R Z7383 u52 52),Z282⟩,⟨Z1160,(R Z5007 u96 96),Z1160,Z1160⟩,⟨(R Z1920 u103 103),Z5471,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),Z6412,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z498,Z4152,(R Z7612 u52 52),Z498⟩,⟨Z1358,(R Z5116 u96 96),Z1358,Z1358⟩,⟨Z2177,Z5612,Z2177,Z2177⟩,⟨Z2978,Z6624,Z2978,Z2978⟩⟩,⟨⟨Z585,(R (R Z4482 u39 39) u103 103),Z7789,Z585⟩,⟨(R u29 Z1477 29),(R Z5218 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2290,(R (R Z5748 u96 96) u120 120),Z2290,Z2290⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z6837,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7206,(R u65 Z116 65)⟩,⟨Z936,(R Z4940 u84 84),Z936,Z936⟩,⟨(R Z1787 u39 39),(R (R Z5368 u84 84) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2498 49),(R Z6080 u52 52),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3866,(R Z7516 u52 52),(R (R Z322 u8 8) u39 39)⟩,⟨(R u88 Z1184 88),(R (R Z5034 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1957,(R Z5510 u96 96),Z1957,Z1957⟩,⟨Z2731,Z6498,Z2731,Z2731⟩⟩,⟨⟨Z522,(R Z4210 u96 96),Z7708,Z522⟩,⟨Z1392,(R (R (R Z5140 u39 39) u96 96) u103 103),Z1392,Z1392⟩,⟨Z2210,(R Z5653 u96 96),Z2210,Z2210⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6668 u52 52),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z618,(R (R Z4558 u39 39) u103 103),(R Z7819 u52 52),Z618⟩,⟨(R u93 Z1497 93),(R Z5247 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z5777,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R Z6869 u52 52),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z6955,(R u65 Z22 65)⟩,⟨Z750,(R (R Z4630 u39 39) u103 103),(R Z7845 u64 64),Z750⟩,⟨Z1553,Z5279,Z1553,Z1553⟩,⟨(R u45 Z2337 45),(R (R Z5830 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u72 Z174 72),Z3677,Z7274,(R u72 Z174 72)⟩,⟨(R u29 Z1044 29),Z4970,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,(R (R Z5399 u84 84) u120 120),Z1836,Z1836⟩,⟨(R u49 Z2530 49),Z6218,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z4056,Z7539,Z406⟩,⟨Z1322,(R Z5069 u120 120),Z1322,Z1322⟩,⟨(R u72 Z2069 72),(R (R Z5551 u39 39) u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u63 Z2789 63),(R Z6548 u52 52),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z555,(R (R Z4270 u84 84) u96 96),Z7737,Z555⟩,⟨Z1419,(R (R (R Z5168 u39 39) u103 103) u120 120),Z1419,Z1419⟩,⟨Z2242,(R Z5698 u120 120),Z2242,Z2242⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z6727,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,Z7054,(R u1 Z39 1)⟩,⟨(R u16 Z796 16),Z4904,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5303 u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2386 45),Z5988,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z244,Z3739,Z7325,Z244⟩,⟨(R u88 Z1122 88),Z4992,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1862,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6370,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z478,Z4104,Z7559,Z478⟩,⟨Z1346,Z5095,Z1346,Z1346⟩,⟨Z2151,Z5596,Z2151,Z2151⟩,⟨(R u49 Z2895 49),Z6588,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z571 16),Z4422,Z7764,(R u16 Z571 16)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z5200 u39 39) u84 84) u103 103),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2262 60),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3206,(R Z6778 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z87,Z3574,(R Z7152 u52 52),Z87⟩,⟨Z904,Z4924,Z904,Z904⟩,⟨Z1750,(R Z5345 u84 84),Z1750,Z1750⟩,⟨Z2472,Z6022,Z2472,Z2472⟩⟩,⟨⟨(R u72 Z286 72),Z3826,Z7390,(R u72 Z286 72)⟩,⟨(R Z1170 u24 24),Z5016,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1930,Z5476,Z1930,Z1930⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6424,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z502,Z4162,(R Z7621 u52 52),Z502⟩,⟨Z1369,Z5120,Z1369,Z1369⟩,⟨Z2182,Z5618,Z2182,Z2182⟩,⟨Z2990,Z6634,Z2990,Z2990⟩⟩,⟨⟨Z599,(R (R (R Z4522 u39 39) u96 96) u103 103),Z7799,Z599⟩,⟨(R u93 Z1485 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),(R Z5757 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,Z6844,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7241,(R u65 Z126 65)⟩,⟨Z960,(R (R (R Z4944 u39 39) u84 84) u103 103),Z960,Z960⟩,⟨Z1800,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2508 113),(R Z6100 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3875,(R Z7521 u64 64),(R u72 Z329 72)⟩,⟨(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R Z5043 u120 120),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120)⟩,⟨Z1967,(R Z5521 u96 96),Z1967,Z1967⟩,⟨Z2749,Z6506,Z2749,Z2749⟩⟩,⟨⟨Z533,Z4219,Z7715,Z533⟩,⟨Z1396,(R (R Z5144 u96 96) u120 120),Z1396,Z1396⟩,⟨Z2222,(R Z5657 u96 96),Z2222,Z2222⟩,⟨Z3041,Z6674,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4568,Z7824,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z5252,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),(R (R Z5790 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,(R (R Z6873 u52 52) u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,(R Z6995 u52 52),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),(R (R (R Z4635 u39 39) u103 103) u120 120),(R Z7850 u64 64),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5285 u39 39) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2357 109),(R Z5843 u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z182,Z3707,Z7285,Z182⟩,⟨(R u93 Z1082 93),(R Z4975 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,(R Z5410 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z6228,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z429,(R Z4079 u96 96),Z7543,Z429⟩,⟨Z1329,(R Z5078 u84 84),Z1329,Z1329⟩,⟨(R u45 Z2084 45),(R (R Z5561 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6560,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z559,(R (R (R Z4284 u39 39) u84 84) u103 103),Z7749,Z559⟩,⟨Z1424,Z5176,Z1424,Z1424⟩,⟨Z2247,(R Z5711 u96 96),Z2247,Z2247⟩,⟨Z3158,Z6753,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,Z7086,(R u1 Z44 1)⟩,⟨(R u16 (R Z803 u8 8) 16),(R Z4910 u96 96),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5317 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),Z6002,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3760,(R Z7356 u52 52),(R Z268 u8 8)⟩,⟨(R u88 Z1133 88),Z4996,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1866,(R (R Z5460 u96 96) u120 120),Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z6382,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z486,Z4122,(R Z7582 u52 52),Z486⟩,⟨Z1350,Z5100,Z1350,Z1350⟩,⟨Z2158,(R Z5601 u96 96),Z2158,Z2158⟩,⟨(R u113 Z2939 113),(R Z6600 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4440 u39 39) u103 103),(R Z7775 u64 64),(R u16 Z576 16)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5206 u84 84),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2273,(R Z5733 u96 96),Z2273,Z2273⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6805 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R (R Z7162 u52 52) u64 64),(R u1 Z91 1)⟩,⟨Z926,Z4928,Z926,Z926⟩,⟨Z1756,(R Z5354 u84 84),Z1756,Z1756⟩,⟨(R Z2484 u80 80),Z6036,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z290,Z3832,Z7493,Z290⟩,⟨(R u88 Z1175 88),Z5022,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1939,Z5488,Z1939,Z1939⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6432,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z506,Z4172,(R Z7626 u64 64),Z506⟩,⟨Z1382,Z5128,Z1382,Z1382⟩,⟨Z2186,(R (R (R Z5628 u39 39) u103 103) u120 120),Z2186,Z2186⟩,⟨(R Z2994 u124 124),(R Z6652 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z606,(R Z4528 u96 96),(R Z7805 u52 52),Z606⟩,⟨(R u93 Z1489 93),Z5233,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,(R Z6855 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7246,(R u65 Z130 65)⟩,⟨(R Z984 u84 84),Z4954,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1815,(R (R Z5378 u84 84) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2512 113),(R Z6146 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3879,(R Z7525 u52 52),(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),(R Z5057 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,(R Z5532 u96 96),Z1973,Z1973⟩,⟨Z2769,Z6514,Z2769,Z2769⟩⟩,⟨⟨Z539,Z4226,(R Z7719 u52 52),Z539⟩,⟨Z1407,Z5152,Z1407,Z1407⟩,⟨Z2229,(R (R Z5664 u39 39) u103 103),Z2229,Z2229⟩,⟨(R (R Z3048 u124 124) u127 127),Z6681,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4590 u39 39) u103 103),(R Z7829 u64 64),(R u16 Z682 16)⟩,⟨(R u29 Z1506 29),(R Z5259 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z5797,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3384,Z6879,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,Z6948,(R u1 Z4 1)⟩,⟨(R Z720 u80 80),(R Z4608 u120 120),(R (R Z7836 u52 52) u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5264 u96 96) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),Z5809,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3647,Z7253,(R Z162 u8 8)⟩,⟨Z992,Z4959,Z992,Z992⟩,⟨Z1822,(R (R Z5386 u84 84) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2517 113),Z6196,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3884,Z7531,(R u72 Z386 72)⟩,⟨(R u93 Z1299 93),(R Z5062 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,(R Z5537 u96 96),Z2041,Z2041⟩,⟨Z2780,Z6528,Z2780,Z2780⟩⟩,⟨⟨Z545,Z4234,(R Z7726 u64 64),Z545⟩,⟨Z1412,Z5159,Z1412,Z1412⟩,⟨Z2235,(R (R Z5681 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u60 Z3062 60),Z6696,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R Z7022 u52 52),(R u65 Z31 65)⟩,⟨(R u16 Z781 16),Z4652,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5292,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2362 109),Z5956,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3716,Z7311,(R u1 Z207 1)⟩,⟨Z1101,Z4982,Z1101,Z1101⟩,⟨Z1855,Z5433,Z1855,Z1855⟩,⟨(R u113 Z2555 113),Z6264,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4092 u39 39) u103 103),Z7550,(R u65 Z447 65)⟩,⟨Z1336,(R Z5083 u84 84),Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z5575,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6568 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z564,(R (R Z4338 u39 39) u103 103),(R Z7756 u52 52),Z564⟩,⟨(R u60 Z1429 60),Z5185,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2253,(R Z5718 u96 96),Z2253,Z2253⟩,⟨(R Z3183 u61 61),(R Z6758 u52 52),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,Z7092,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4915,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R Z5325 u84 84),Z1712,Z1712⟩,⟨(R u16 Z2444 16),Z6012,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u72 Z276 72),Z3765,Z7373,(R u72 Z276 72)⟩,⟨Z1140,(R (R (R Z5004 u39 39) u96 96) u103 103),Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z5467,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),(R Z6400 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,(R Z4146 u96 96),Z7593,Z495⟩,⟨Z1355,Z5108,Z1355,Z1355⟩,⟨Z2170,Z5608,Z2170,Z2170⟩,⟨(R u60 Z2959 60),Z6612,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4464,(R Z7783 u52 52),(R u16 Z582 16)⟩,⟨(R u29 Z1473 29),Z5215,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2283,(R Z5741 u96 96),Z2283,Z2283⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R Z6833 u52 52),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R Z7187 u64 64),(R u1 Z103 1)⟩,⟨(R Z932 u84 84),(R Z4933 u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1762,(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2493 49),Z6068,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z300,Z3861,Z7513,Z300⟩,⟨(R u88 Z1181 88),(R (R Z5030 u39 39) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1948,(R Z5499 u120 120),Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z6444,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z511,Z4202,Z7701,Z511⟩,⟨Z1389,Z5136,Z1389,Z1389⟩,⟨Z2198,(R Z5643 u120 120),Z2198,Z2198⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6662 u52 52),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4539 u96 96) u120 120),(R Z7811 u64 64),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),Z5242,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z5772,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,Z6864,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z6952,(R u65 Z19 65)⟩,⟨(R u16 Z729 16),(R (R Z4626 u39 39) u103 103),(R (R Z7841 u52 52) u64 64),(R u16 Z729 16)⟩,⟨(R u93 Z1535 93),(R Z5273 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2334 45),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3672,(R Z7266 u52 52),(R Z166 u8 8)⟩,⟨(R Z1013 u52 52),Z4964,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1829,(R (R (R (R Z5393 u39 39) u84 84) u103 103) u120 120),Z1829,Z1829⟩,⟨Z2522,(R Z6212 u52 52),Z2522,Z2522⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4052,Z7535,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1315,Z5066,Z1315,Z1315⟩,⟨(R (R Z2052 u8 8) u39 39),Z5545,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2784 u120 120),Z6541,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z550,Z4247,(R Z7732 u64 64),Z550⟩,⟨Z1416,(R (R Z5165 u39 39) u103 103),Z1416,Z1416⟩,⟨Z2239,Z5693,Z2239,Z2239⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6708 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R Z7033 u64 64),(R u1 Z36 1)⟩,⟨(R u16 Z789 16),Z4687,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1593 93),Z5298,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2382,Z5978,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z7315,(R u65 Z232 65)⟩,⟨(R Z1119 u24 24),(R Z4987 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1859,(R (R Z5446 u39 39) u103 103),Z1859,Z1859⟩,⟨Z2575,Z6350,Z2575,Z2575⟩⟩,⟨⟨Z471,Z4098,(R Z7555 u52 52),Z471⟩,⟨Z1343,Z5092,Z1343,Z1343⟩,⟨Z2138,(R (R Z5590 u39 39) u103 103),Z2138,Z2138⟩,⟨(R (R (R Z2865 u24 24) u52 52) u64 64),(R Z6580 u52 52),(R (R (R Z2865 u24 24) u52 52) u64 64),(R (R (R Z2865 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z568,(R (R Z4390 u39 39) u103 103),Z7760,Z568⟩,⟨(R u60 Z1433 60),(R (R Z5197 u84 84) u96 96),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2258 60),(R Z5723 u96 96),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3199,Z6772,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3568,(R Z7131 u52 52),(R u65 Z69 65)⟩,⟨Z883,(R Z4921 u84 84),Z883,Z883⟩,⟨Z1735,(R (R Z5341 u84 84) u96 96),Z1735,Z1735⟩,⟨Z2466,Z6018,Z2466,Z2466⟩⟩,⟨⟨Z283,Z3813,(R Z7384 u52 52),Z283⟩,⟨Z1161,(R (R Z5008 u96 96) u120 120),Z1161,Z1161⟩,⟨Z1924,(R (R Z5473 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z6416,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z499,(R (R Z4158 u39 39) u103 103),(R Z7618 u52 52),Z499⟩,⟨Z1359,Z5117,Z1359,Z1359⟩,⟨Z2178,(R Z5613 u120 120),Z2178,Z2178⟩,⟨Z2979,(R Z6628 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z593,(R (R Z4483 u39 39) u103 103),(R Z7790 u64 64),Z593⟩,⟨(R u29 Z1480 29),Z5220,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R Z2291 u124 124),(R (R Z5753 u39 39) u103 103),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z6838 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z7207,(R u65 Z117 65)⟩,⟨Z941,(R (R Z4941 u84 84) u96 96),Z941,Z941⟩,⟨(R Z1788 u39 39),(R (R (R Z5369 u84 84) u96 96) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2505 49),Z6082,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3868,Z7517,(R (R Z323 u8 8) u39 39)⟩,⟨Z1193,Z5036,Z1193,Z1193⟩,⟨Z1960,(R (R Z5513 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2734,Z6500,Z2734,Z2734⟩⟩,⟨⟨Z525,(R Z4211 u96 96),Z7709,Z525⟩,⟨Z1393,(R Z5141 u96 96),Z1393,Z1393⟩,⟨Z2211,(R Z5654 u96 96),Z2211,Z2211⟩,⟨(R u60 Z3009 60),(R (R Z6670 u52 52) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4559 u39 39) u103 103),(R Z7820 u52 52),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),Z5249,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),(R Z5779 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z6870 u52 52),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,Z6957,(R u65 Z23 65)⟩,⟨Z767,(R (R Z4631 u39 39) u103 103),Z7846,Z767⟩,⟨(R u29 Z1554 29),Z5280,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z176,Z3689,(R Z7277 u64 64),Z176⟩,⟨(R u93 Z1070 93),(R (R Z4971 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,(R Z5401 u84 84),Z1846,Z1846⟩,⟨(R u49 Z2531 49),Z6220,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4070,(R Z7540 u52 52),(R u1 Z408 1)⟩,⟨Z1323,Z5071,Z1323,Z1323⟩,⟨(R u72 Z2071 72),Z5554,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u63 Z2792 63),Z6550,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z556,(R Z4277 u84 84),(R Z7742 u52 52),Z556⟩,⟨(R u60 Z1420 60),(R (R Z5170 u39 39) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2243,(R Z5708 u96 96),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6742 u52 52),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,Z7082,(R u1 Z40 1)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z4905 u84 84),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5305,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5994,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z247,Z3756,(R Z7347 u52 52),Z247⟩,⟨(R u88 Z1124 88),Z4993,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1863,(R Z5457 u96 96),Z1863,Z1863⟩,⟨(R u49 Z2589 49),Z6372,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z481,Z4114,(R Z7560 u64 64),Z481⟩,⟨Z1347,Z5096,Z1347,Z1347⟩,⟨Z2152,(R Z5598 u96 96),Z2152,Z2152⟩,⟨(R u49 Z2908 49),Z6592,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4426 u96 96),(R Z7765 u64 64),(R u16 Z572 16)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5201 u84 84),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2269,(R (R (R (R Z5728 u39 39) u96 96) u103 103) u120 120),Z2269,Z2269⟩,⟨Z3207,Z6798,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z7158 u52 52),Z88⟩,⟨Z906,Z4925,Z906,Z906⟩,⟨Z1751,(R Z5347 u84 84),Z1751,Z1751⟩,⟨Z2473,Z6024,Z2473,Z2473⟩⟩,⟨⟨(R u72 Z287 72),Z3827,(R Z7394 u64 64),(R u72 Z287 72)⟩,⟨(R Z1171 u24 24),(R Z5017 u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1935,(R (R Z5482 u39 39) u103 103),Z1935,Z1935⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6426 u52 52),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z503,Z4164,(R (R Z7622 u52 52) u64 64),Z503⟩,⟨Z1375,Z5121,Z1375,Z1375⟩,⟨Z2183,Z5620,Z2183,Z2183⟩,⟨Z2991,Z6636,Z2991,Z2991⟩⟩,⟨⟨Z600,(R (R (R Z4523 u39 39) u96 96) u103 103),(R Z7802 u64 64),Z600⟩,⟨(R u93 Z1486 93),Z5228,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z5759,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3320,(R Z6850 u52 52),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7242 u52 52),(R u65 Z127 65)⟩,⟨Z962,(R Z4946 u84 84),Z962,Z962⟩,⟨(R Z1812 u103 103),(R Z5375 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2509 113),Z6126,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3876,Z7522,(R u72 Z331 72)⟩,⟨Z1254,Z5045,Z1254,Z1254⟩,⟨Z1969,Z5522,Z1969,Z1969⟩,⟨Z2750,Z6508,Z2750,Z2750⟩⟩,⟨⟨Z534,(R (R Z4222 u39 39) u103 103),Z7716,Z534⟩,⟨Z1400,(R Z5146 u96 96),Z1400,Z1400⟩,⟨Z2223,(R Z5658 u96 96),Z2223,Z2223⟩,⟨Z3045,Z6676,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4572,Z7825,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z5253,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),(R (R Z5791 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3376,Z6874,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3471,(R Z7003 u52 52),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R (R Z4642 u39 39) u103 103),(R Z7851 u64 64),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),(R Z5848 u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3708,(R Z7289 u64 64),(R u72 Z185 72)⟩,⟨(R u93 Z1083 93),Z4977,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,(R (R Z5413 u84 84) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z6230 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4080 u96 96),Z7544,(R u65 Z434 65)⟩,⟨Z1330,(R Z5079 u84 84),Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R (R Z5564 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6561,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z560,(R (R Z4298 u84 84) u120 120),Z7750,Z560⟩,⟨Z1425,Z5178,Z1425,Z1425⟩,⟨(R u60 Z2248 60),(R Z5712 u96 96),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6754,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3534,Z7087,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4911,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5318 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2412 109),Z6004,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3761,Z7358,(R Z269 u8 8)⟩,⟨(R u88 Z1134 88),Z4997,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1867,(R Z5462 u96 96),Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z6390,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z488,Z4124,Z7584,Z488⟩,⟨Z1351,Z5103,Z1351,Z1351⟩,⟨Z2159,(R Z5602 u96 96),Z2159,Z2159⟩,⟨Z2942,Z6604,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z577 16),Z4442,(R Z7776 u52 52),(R u16 Z577 16)⟩,⟨(R u29 Z1468 29),Z5209,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2275,(R (R Z5734 u96 96) u120 120),Z2275,Z2275⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6812 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z7165,(R u1 Z92 1)⟩,⟨Z927,(R (R Z4929 u39 39) u103 103),Z927,Z927⟩,⟨Z1758,(R Z5357 u84 84),Z1758,Z1758⟩,⟨(R Z2485 u80 80),Z6046,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z291,Z3854,Z7494,Z291⟩,⟨(R u88 Z1177 88),Z5023,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,Z5489,Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6436,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z507,(R Z4174 u120 120),Z7628,Z507⟩,⟨Z1383,(R (R Z5130 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2187,(R (R Z5630 u39 39) u103 103),Z2187,Z2187⟩,⟨(R Z2995 u124 124),(R Z6654 u52 52),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z607,(R Z4531 u96 96),(R Z7806 u52 52),Z607⟩,⟨(R u93 Z1490 93),(R Z5236 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3331,(R Z6857 u52 52),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R Z7247 u64 64),Z139⟩,⟨(R Z985 u84 84),(R Z4955 u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1817 u103 103),(R Z5380 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2513 113),(R Z6148 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3880,Z7526,(R u72 Z380 72)⟩,⟨(R u93 Z1286 93),Z5058,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R Z5533 u96 96),Z1974,Z1974⟩,⟨Z2770,Z6516,Z2770,Z2770⟩⟩,⟨⟨Z541,Z4227,(R Z7720 u52 52),Z541⟩,⟨Z1408,(R Z5153 u120 120),Z1408,Z1408⟩,⟨Z2230,Z5666,Z2230,Z2230⟩,⟨(R Z3049 u124 124),Z6682,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z696,(R (R Z4591 u39 39) u103 103),(R Z7831 u64 64),Z696⟩,⟨(R u29 Z1507 29),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),(R Z5798 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,(R Z6880 u64 64),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z6949,(R u1 Z5 1)⟩,⟨(R Z721 u80 80),(R (R Z4623 u39 39) u103 103),(R Z7838 u52 52),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5266 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2331 45),(R (R Z5818 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3649,Z7257,(R Z163 u8 8)⟩,⟨Z997,Z4960,Z997,Z997⟩,⟨Z1823,(R Z5388 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2518 113),Z6200,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3885,Z7532,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1304,Z5063,Z1304,Z1304⟩,⟨Z2042,(R (R Z5538 u96 96) u120 120),Z2042,Z2042⟩,⟨(R Z2781 u120 120),(R Z6532 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z546,Z4236,Z7728,Z546⟩,⟨Z1413,Z5160,Z1413,Z1413⟩,⟨Z2236,(R (R Z5682 u39 39) u103 103),Z2236,Z2236⟩,⟨(R u60 Z3068 60),(R Z6700 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R (R Z7026 u52 52) u64 64),(R u65 Z32 65)⟩,⟨(R u16 Z783 16),Z4656,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5293,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2363 109),Z5964,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,Z7312,(R u65 Z221 65)⟩,⟨Z1114,(R (R Z4983 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1856,(R (R Z5435 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z6270 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z4094,(R Z7552 u52 52),Z455⟩,⟨Z1337,(R (R Z5084 u84 84) u120 120),Z1337,Z1337⟩,⟨(R u109 Z2128 109),Z5579,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,Z6572,Z2843,Z2843⟩⟩,⟨⟨Z565,(R (R Z4339 u39 39) u103 103),(R Z7757 u52 52),Z565⟩,⟨Z1430,(R Z5188 u120 120),Z1430,Z1430⟩,⟨(R u60 Z2254 60),(R Z5719 u96 96),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3195,Z6760,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,Z7093,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4916,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R (R Z5329 u84 84) u96 96),Z1723,Z1723⟩,⟨(R u16 Z2448 16),Z6014,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨(R u72 Z277 72),Z3767,(R Z7377 u52 52),(R u72 Z277 72)⟩,⟨Z1146,(R Z5005 u96 96),Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5468,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),Z6406,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z496,(R Z4147 u96 96),(R Z7599 u52 52),Z496⟩,⟨Z1356,Z5109,Z1356,Z1356⟩,⟨Z2171,(R (R Z5609 u39 39) u103 103),Z2171,Z2171⟩,⟨(R u60 Z2962 60),Z6616,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4470 u96 96),(R Z7785 u52 52),(R u16 Z583 16)⟩,⟨(R u29 Z1474 29),Z5216,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2286,(R (R Z5743 u96 96) u120 120),Z2286,Z2286⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z6835,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7202,(R u1 Z104 1)⟩,⟨(R Z933 u84 84),Z4935,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1763,(R (R Z5366 u84 84) u96 96),Z1763,Z1763⟩,⟨(R u49 Z2494 49),Z6072,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z314,Z3863,Z7514,Z314⟩,⟨(R u88 Z1182 88),(R (R Z5031 u39 39) u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1949,Z5501,Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R Z6446 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z4203,Z7702,Z512⟩,⟨Z1390,(R Z5138 u96 96),Z1390,Z1390⟩,⟨Z2199,Z5645,Z2199,Z2199⟩,⟨(R u60 Z3002 60),(R Z6664 u52 52),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4547 u96 96),(R Z7814 u64 64),(R Z616 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5243 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z5774,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z6865,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z6953 u52 52),(R u65 Z20 65)⟩,⟨(R u16 Z732 16),(R (R Z4627 u39 39) u103 103),(R (R Z7842 u52 52) u64 64),(R u16 Z732 16)⟩,⟨(R u93 Z1536 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2335 45),(R (R Z5826 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3674,Z7268,(R Z167 u8 8)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z4968 u96 96),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1831,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1831,Z1831⟩,⟨(R u49 Z2527 49),Z6214,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4054,Z7536,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1316,Z5067,Z1316,Z1316⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5547 u120 120),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2786 u120 120),Z6544,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z551,(R Z4258 u84 84),(R Z7735 u52 52),Z551⟩,⟨(R u60 Z1417 60),(R (R Z5166 u39 39) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2240,(R Z5694 u120 120),Z2240,Z2240⟩,⟨(R u60 (R Z3076 u52 52) 60),(R Z6712 u64 64),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R Z7035 u64 64),(R u1 Z37 1)⟩,⟨(R u16 Z790 16),Z4688,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5299 u120 120),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u45 Z2383 45),Z5980,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,Z7316,(R u65 Z233 65)⟩,⟨Z1120,Z4989,Z1120,Z1120⟩,⟨Z1860,Z5448,Z1860,Z1860⟩,⟨(R u49 Z2586 49),Z6358,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z472,Z4099,(R (R Z7556 u52 52) u64 64),Z472⟩,⟨Z1344,Z5093,Z1344,Z1344⟩,⟨Z2145,Z5592,Z2145,Z2145⟩,⟨(R (R (R Z2866 u24 24) u52 52) u64 64),Z6582,(R (R (R Z2866 u24 24) u52 52) u64 64),(R (R (R Z2866 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z569,(R (R Z4391 u39 39) u103 103),Z7761,Z569⟩,⟨Z1442,(R Z5198 u84 84),Z1442,Z1442⟩,⟨(R u60 Z2259 60),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3202,(R Z6773 u52 52),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R Z7139 u52 52),(R u65 Z70 65)⟩,⟨Z894,Z4922,Z894,Z894⟩,⟨Z1736,(R Z5342 u84 84),Z1736,Z1736⟩,⟨Z2467,Z6020,Z2467,Z2467⟩⟩,⟨⟨(R u72 Z284 72),Z3823,(R Z7386 u52 52),(R u72 Z284 72)⟩,⟨Z1165,(R Z5010 u96 96),Z1165,Z1165⟩,⟨Z1925,Z5474,Z1925,Z1925⟩,⟨Z2626,Z6420,Z2626,Z2626⟩⟩,⟨⟨Z500,(R (R Z4159 u39 39) u103 103),(R Z7619 u52 52),Z500⟩,⟨Z1360,Z5118,Z1360,Z1360⟩,⟨Z2179,Z5615,Z2179,Z2179⟩,⟨Z2982,(R Z6630 u52 52),Z2982,Z2982⟩⟩,⟨⟨Z594,Z4492,(R Z7793 u64 64),Z594⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5224 u96 96),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2292 u124 124),Z5754,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3317,(R Z6842 u52 52),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7208,(R u65 Z118 65)⟩,⟨Z957,(R Z4942 u84 84),Z957,Z957⟩,⟨Z1789,(R (R Z5371 u84 84) u96 96),Z1789,Z1789⟩,⟨(R u113 Z2506 113),Z6084,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3873,Z7518,(R (R Z325 u8 8) u39 39)⟩,⟨Z1200,(R Z5038 u120 120),Z1200,Z1200⟩,⟨Z1962,Z5515,Z1962,Z1962⟩,⟨Z2736,Z6502,Z2736,Z2736⟩⟩,⟨⟨Z528,(R Z4212 u96 96),(R Z7712 u52 52),Z528⟩,⟨Z1394,(R Z5142 u96 96),Z1394,Z1394⟩,⟨Z2212,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2212,Z2212⟩,⟨(R u63 Z3012 63),(R (R Z6672 u52 52) u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4560 u39 39) u103 103),(R Z7821 u52 52),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,(R (R Z5250 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5781,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3372,(R Z6871 u52 52),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R Z6986 u52 52),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),(R (R Z4632 u39 39) u103 103),(R Z7847 u64 64),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5281 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2339 45),(R Z5839 u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u72 Z178 72),Z3691,(R Z7279 u52 52),(R u72 Z178 72)⟩,⟨(R u93 Z1076 93),Z4972,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R Z5403 u84 84),Z1847,Z1847⟩,⟨(R u49 Z2532 49),Z6222,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4074,Z7541,(R u1 Z420 1)⟩,⟨Z1327,(R Z5075 u84 84),Z1327,Z1327⟩,⟨(R u72 Z2074 72),(R (R Z5559 u39 39) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u63 Z2796 63),Z6552,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z557,(R Z4280 u84 84),Z7744,Z557⟩,⟨(R u60 Z1422 60),Z5173,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2245 60),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6744,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3530,Z7084,(R u1 Z41 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4906,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5308 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),Z5996,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z256,Z3758,Z7349,Z256⟩,⟨(R u88 Z1125 88),(R (R Z4994 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1864,(R Z5458 u96 96),Z1864,Z1864⟩,⟨(R u49 Z2590 49),Z6374,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z482,Z4115,(R Z7563 u64 64),Z482⟩,⟨Z1348,Z5097,Z1348,Z1348⟩,⟨Z2156,(R Z5599 u96 96),Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z6596,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,(R Z4427 u96 96),(R Z7770 u52 52),Z573⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5202 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2270,(R (R (R Z5730 u39 39) u96 96) u103 103),Z2270,Z2270⟩,⟨Z3208,(R Z6800 u52 52),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,(R Z7159 u52 52),(R u1 Z89 1)⟩,⟨Z907,(R Z4926 u96 96),Z907,Z907⟩,⟨Z1752,(R Z5350 u84 84),Z1752,Z1752⟩,⟨Z2478,(R Z6026 u64 64),Z2478,Z2478⟩⟩,⟨⟨(R u72 Z288 72),Z3829,Z7491,(R u72 Z288 72)⟩,⟨(R Z1172 u24 24),Z5019,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1936,(R (R Z5483 u39 39) u103 103),Z1936,Z1936⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6428 u52 52),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z504,Z4168,Z7623,Z504⟩,⟨Z1380,(R Z5123 u120 120),Z1380,Z1380⟩,⟨Z2184,(R (R Z5626 u39 39) u103 103),Z2184,Z2184⟩,⟨Z2992,Z6640,Z2992,Z2992⟩⟩,⟨⟨Z601,(R (R (R Z4524 u39 39) u96 96) u103 103),(R Z7803 u52 52),Z601⟩,⟨(R u93 Z1487 93),Z5230,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),(R (R Z5761 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3323,Z6851,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,Z7244,(R u65 Z128 65)⟩,⟨Z979,(R Z4947 u84 84),Z979,Z979⟩,⟨(R Z1813 u103 103),(R Z5376 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2510 113),Z6132,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3877,Z7523,(R u72 Z332 72)⟩,⟨(R u29 Z1255 29),(R Z5047 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R (R Z5524 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2754,(R Z6510 u52 52),Z2754,Z2754⟩⟩,⟨⟨Z536,(R (R Z4223 u39 39) u103 103),(R Z7717 u64 64),Z536⟩,⟨Z1403,Z5148,Z1403,Z1403⟩,⟨Z2224,(R (R Z5659 u96 96) u120 120),Z2224,Z2224⟩,⟨(R (R Z3046 u124 124) u127 127),Z6678,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4584,(R Z7826 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),Z5256,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z5792 u39 39) u103 103) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3380,Z6876,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3472,(R Z7010 u52 52),(R u65 Z28 65)⟩,⟨Z776,(R (R Z4643 u39 39) u103 103),(R Z7852 u64 64),Z776⟩,⟨(R u29 Z1565 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),(R Z5853 u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3710,Z7307,(R Z191 u84 84)⟩,⟨(R u93 Z1088 93),Z4979,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1852,(R (R Z5423 u39 39) u103 103),Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z6232 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4084,(R Z7545 u64 64),(R u65 Z440 65)⟩,⟨Z1331,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1331,Z1331⟩,⟨(R u109 Z2115 109),Z5567,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6564,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z561,(R (R Z4300 u84 84) u120 120),(R Z7753 u64 64),Z561⟩,⟨(R u60 Z1426 60),(R Z5179 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2249,(R (R Z5713 u96 96) u120 120),Z2249,Z2249⟩,⟨(R (R Z3180 u61 61) u64 64),Z6755,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,Z7088,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4912,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5321 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2421 109),(R Z6006 u52 52),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3762,(R Z7364 u52 52),(R Z270 u8 8)⟩,⟨(R u88 Z1135 88),(R Z4998 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1868,Z5464,Z1868,Z1868⟩,⟨(R u113 Z2604 113),Z6393,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z489,(R Z4126 u84 84),Z7586,Z489⟩,⟨Z1352,(R Z5104 u96 96),Z1352,Z1352⟩,⟨Z2161,(R Z5603 u96 96),Z2161,Z2161⟩,⟨Z2946,(R Z6606 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z578 16),Z4444,Z7777,(R u16 Z578 16)⟩,⟨(R u29 Z1469 29),(R Z5211 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2277,(R Z5736 u96 96),Z2277,Z2277⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6814,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3593,Z7174,(R u1 Z99 1)⟩,⟨Z929,Z4930,Z929,Z929⟩,⟨Z1759,(R Z5358 u84 84),Z1759,Z1759⟩,⟨(R Z2486 u80 80),Z6058,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z292,Z3858,(R Z7495 u52 52),Z292⟩,⟨(R u88 Z1178 88),(R Z5025 u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1943,(R Z5490 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6438,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z508,Z4184,(R Z7629 u64 64),Z508⟩,⟨Z1384,Z5131,Z1384,Z1384⟩,⟨Z2188,(R Z5634 u120 120),Z2188,Z2188⟩,⟨(R Z2996 u124 124),(R Z6656 u52 52),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z611,(R Z4534 u96 96),(R (R Z7807 u52 52) u64 64),Z611⟩,⟨(R u93 Z1491 93),Z5238,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2305 45),Z5768,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3333,Z6859,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7248,Z141⟩,⟨(R Z986 u84 84),Z4956,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1818,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2514 113),Z6150,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3881,Z7527,(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1287 93),Z5059,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1975,Z1975⟩,⟨Z2777,Z6518,Z2777,Z2777⟩⟩,⟨⟨Z542,Z4228,(R Z7721 u52 52),Z542⟩,⟨Z1409,Z5155,Z1409,Z1409⟩,⟨Z2231,Z5667,Z2231,Z2231⟩,⟨(R (R Z3050 u124 124) u127 127),Z6684,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z714,(R (R Z4592 u39 39) u103 103),(R Z7832 u64 64),Z714⟩,⟨(R u29 Z1508 29),(R Z5261 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z5800,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3386,Z6887,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3422,Z6950,(R u1 Z12 1)⟩,⟨Z722,(R (R Z4624 u39 39) u103 103),(R (R Z7839 u52 52) u64 64),Z722⟩,⟨(R u93 Z1533 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3651,(R Z7259 u52 52),(R Z164 u8 8)⟩,⟨Z1003,Z4961,Z1003,Z1003⟩,⟨Z1825,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2519 113),Z6204,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3886,(R Z7533 u52 52),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1307,Z5064,Z1307,Z1307⟩,⟨Z2044,(R (R Z5543 u39 39) u103 103),Z2044,Z2044⟩,⟨(R Z2782 u120 120),Z6536,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z547,(R Z4238 u120 120),(R Z7729 u64 64),Z547⟩,⟨Z1414,(R Z5161 u120 120),Z1414,Z1414⟩,⟨Z2237,(R (R (R Z5683 u39 39) u103 103) u120 120),Z2237,Z2237⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z6704,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7029,(R u65 Z34 65)⟩,⟨(R u16 Z784 16),Z4666,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1590 93),(R Z5294 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z5966,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,Z7313,(R u65 Z226 65)⟩,⟨(R Z1117 u24 24),Z4985,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1857,Z5441,Z1857,Z1857⟩,⟨(R u113 Z2557 113),Z6274,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z4095,(R Z7553 u52 52),Z459⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨Z2133,(R Z5582 u120 120),Z2133,Z2133⟩,⟨(R (R (R Z2862 u24 24) u52 52) u64 64),Z6576,(R (R (R Z2862 u24 24) u52 52) u64 64),(R (R (R Z2862 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4378 u96 96),(R (R Z7758 u52 52) u64 64),(R u16 Z566 16)⟩,⟨(R u60 Z1431 60),(R Z5195 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2255,(R Z5720 u96 96),Z2255,Z2255⟩,⟨Z3197,(R Z6763 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,Z7103,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4917 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1733,Z1733⟩,⟨(R u16 Z2453 16),Z6016,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z281,Z3771,Z7379,Z281⟩,⟨Z1148,(R Z5006 u96 96),Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R Z5469 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2615 113),Z6408,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z497,(R Z4148 u96 96),Z7608,Z497⟩,⟨Z1357,Z5110,Z1357,Z1357⟩,⟨Z2176,Z5610,Z2176,Z2176⟩,⟨Z2965,Z6620,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z584 16),(R Z4471 u96 96),(R (R Z7786 u52 52) u64 64),(R u16 Z584 16)⟩,⟨(R u29 Z1475 29),Z5217,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2289 u124 124),(R Z5745 u96 96),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u127 127),Z6836,(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7205,(R u65 Z115 65)⟩,⟨Z934,(R Z4939 u84 84),Z934,Z934⟩,⟨Z1765,(R (R Z5367 u84 84) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2497 49),(R Z6078 u52 52),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3864,Z7515,(R Z321 u8 8)⟩,⟨(R u88 Z1183 88),(R (R (R Z5032 u39 39) u103 103) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1956,(R Z5504 u120 120),Z1956,Z1956⟩,⟨(R u113 Z2726 113),(R Z6448 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z519,Z4204,(R Z7706 u52 52),Z519⟩,⟨Z1391,(R Z5139 u96 96),Z1391,Z1391⟩,⟨Z2209,(R Z5648 u120 120),Z2209,Z2209⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6666 u52 52),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4548 u96 96),(R Z7818 u52 52),(R Z617 u80 80)⟩,⟨(R u93 Z1496 93),Z5245,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R Z5775 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3353,(R Z6868 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z6954,(R u65 Z21 65)⟩,⟨Z741,(R (R Z4628 u39 39) u103 103),Z7844,Z741⟩,⟨(R Z1552 u96 96),Z5278,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2336 45),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3675,(R Z7272 u52 52),(R u72 Z172 72)⟩,⟨Z1042,Z4969,Z1042,Z1042⟩,⟨Z1833,(R Z5398 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z6216,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4055,Z7537,(R (R u72 Z401 72) u80 80)⟩,⟨Z1318,Z5068,Z1318,Z1318⟩,⟨Z2067,Z5549,Z2067,Z2067⟩,⟨Z2787,(R Z6546 u52 52),Z2787,Z2787⟩⟩,⟨⟨Z554,(R Z4266 u84 84),Z7736,Z554⟩,⟨Z1418,(R (R Z5167 u39 39) u103 103),Z1418,Z1418⟩,⟨Z2241,Z5696,Z2241,Z2241⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z6725 u52 52),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,Z7039,(R u1 Z38 1)⟩,⟨(R u16 Z793 16),Z4704,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1612 16),Z5301,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5986,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,Z7317,(R u65 Z239 65)⟩,⟨(R Z1121 u24 24),(R Z4991 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1861,(R Z5455 u96 96),Z1861,Z1861⟩,⟨(R u49 Z2587 49),Z6366,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z475,Z4102,Z7557,Z475⟩,⟨Z1345,(R (R Z5094 u39 39) u103 103),Z1345,Z1345⟩,⟨Z2150,Z5593,Z2150,Z2150⟩,⟨Z2893,Z6584,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4392 u39 39) u103 103),(R Z7762 u64 64),(R u16 Z570 16)⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z5199 u84 84),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u60 Z2261 60),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3205,Z6775,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R Z7146 u52 52),(R u65 Z71 65)⟩,⟨Z896,Z4923,Z896,Z896⟩,⟨Z1749,(R Z5343 u84 84),Z1749,Z1749⟩,⟨Z2469,Z6021,Z2469,Z2469⟩⟩,⟨⟨(R u72 Z285 72),Z3824,(R (R Z7387 u52 52) u64 64),(R u72 Z285 72)⟩,⟨Z1167,(R (R Z5013 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1928,Z5475,Z1928,Z1928⟩,⟨(R (R Z2675 u120 120) u124 124),Z6422,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z501,(R (R Z4160 u39 39) u103 103),(R Z7620 u52 52),Z501⟩,⟨Z1368,(R (R Z5119 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2180,(R (R Z5617 u39 39) u103 103),Z2180,Z2180⟩,⟨Z2989,(R Z6632 u52 52),Z2989,Z2989⟩⟩,⟨⟨Z595,(R Z4519 u96 96),(R Z7797 u52 52),Z595⟩,⟨(R u93 Z1484 93),Z5226,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u124 124),Z5756,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3318,Z6843,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R Z7209 u52 52),(R u65 Z125 65)⟩,⟨Z959,(R Z4943 u84 84),Z959,Z959⟩,⟨(R Z1791 u39 39),(R Z5373 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2507 113),Z6088,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3874,Z7520,(R u72 Z328 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5040,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1963,Z5516,Z1963,Z1963⟩,⟨Z2748,Z6504,Z2748,Z2748⟩⟩,⟨⟨Z531,Z4218,Z7714,Z531⟩,⟨Z1395,(R Z5143 u96 96),Z1395,Z1395⟩,⟨Z2219,(R Z5656 u96 96),Z2219,Z2219⟩,⟨(R u63 Z3018 63),Z6673,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4566,(R (R Z7822 u52 52) u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z5251,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R Z5784 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,(R Z6872 u52 52),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z6988,(R u65 Z25 65)⟩,⟨(R Z772 u80 80),(R (R (R Z4634 u39 39) u103 103) u120 120),(R Z7848 u64 64),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),Z5283,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z5841,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3696,(R (R Z7282 u52 52) u64 64),(R u72 Z180 72)⟩,⟨(R u93 Z1077 93),Z4973,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R (R Z5408 u84 84) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2549 113),Z6224,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4078 u96 96),Z7542,(R u1 Z426 1)⟩,⟨Z1328,(R (R Z5077 u84 84) u96 96),Z1328,Z1328⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5560 u39 39) u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2810 u39 39),Z6556,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z558,(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z7748 u52 52),Z558⟩,⟨(R u60 Z1423 60),(R Z5174 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2246,(R Z5710 u96 96),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6748,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,Z7085,(R u1 Z42 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4909,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5316 u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6000,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z267,Z3759,(R Z7352 u64 64),Z267⟩,⟨(R u88 Z1132 88),Z4995,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1865,(R Z5459 u96 96),Z1865,Z1865⟩,⟨(R u49 Z2591 49),(R Z6378 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z485,Z4116,Z7564,Z485⟩,⟨Z1349,(R Z5098 u120 120),Z1349,Z1349⟩,⟨Z2157,(R (R (R Z5600 u39 39) u96 96) u103 103),Z2157,Z2157⟩,⟨(R u113 Z2927 113),(R Z6598 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z574,Z4432,Z7772,Z574⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5203 u84 84),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2272,(R Z5732 u96 96),Z2272,Z2272⟩,⟨Z3209,Z6802,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3579,(R Z7161 u52 52),(R u1 Z90 1)⟩,⟨Z908,Z4927,Z908,Z908⟩,⟨Z1753,(R Z5353 u84 84),Z1753,Z1753⟩,⟨(R Z2483 u80 80),(R Z6028 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z289 72),Z3830,Z7492,(R u72 Z289 72)⟩,⟨(R Z1173 u24 24),(R (R Z5021 u39 39) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1937,(R (R Z5486 u39 39) u103 103),Z1937,Z1937⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6430,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z505,Z4170,Z7625,Z505⟩,⟨Z1381,Z5125,Z1381,Z1381⟩,⟨Z2185,(R (R Z5627 u39 39) u103 103),Z2185,Z2185⟩,⟨(R Z2993 u124 124),(R Z6650 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z605,(R Z4527 u96 96),(R Z7804 u52 52),Z605⟩,⟨(R u93 Z1488 93),(R Z5231 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2301 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3327,Z6852,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,Z7245,(R u65 Z129 65)⟩,⟨(R Z983 u84 84),(R (R Z4948 u84 84) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5377 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2511 113),Z6140,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3878,Z7524,(R u72 Z334 72)⟩,⟨Z1278,(R Z5052 u120 120),Z1278,Z1278⟩,⟨Z1972,Z5526,Z1972,Z1972⟩,⟨Z2757,(R Z6512 u52 52),Z2757,Z2757⟩⟩,⟨⟨Z537,(R (R Z4224 u39 39) u103 103),(R Z7718 u52 52),Z537⟩,⟨Z1406,(R (R Z5149 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2225,(R Z5661 u96 96),Z2225,Z2225⟩,⟨(R (R Z3047 u124 124) u127 127),Z6680,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z671,(R (R Z4589 u39 39) u103 103),Z7828,Z671⟩,⟨(R u29 Z1505 29),(R Z5258 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,(R Z6877 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7016 u52 52),(R u65 Z29 65)⟩,⟨(R u16 Z778 16),(R (R Z4644 u39 39) u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5288 u39 39) u103 103) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2360 109),Z5855,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3713,Z7309,(R u1 Z195 1)⟩,⟨Z1091,(R Z4980 u96 96),Z1091,Z1091⟩,⟨Z1853,Z5426,Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z6250,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4090 u39 39) u103 103),(R Z7546 u52 52),(R u65 Z441 65)⟩,⟨Z1333,(R Z5081 u84 84),Z1333,Z1333⟩,⟨(R u109 Z2116 109),Z5572,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6565 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z562,(R Z4308 u84 84),(R Z7754 u52 52),Z562⟩,⟨Z1427,Z5181,Z1427,Z1427⟩,⟨(R u60 Z2250 60),(R Z5715 u96 96),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6756,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3538,(R Z7089 u52 52),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4913 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,(R Z6008 u52 52),Z2435,Z2435⟩⟩,⟨⟨(R Z273 u8 8),Z3763,Z7366,(R Z273 u8 8)⟩,⟨(R u88 Z1136 88),(R Z5002 u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1869,(R (R Z5465 u39 39) u103 103),Z1869,Z1869⟩,⟨(R u113 Z2605 113),Z6394,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z491,Z4134,(R Z7587 u64 64),Z491⟩,⟨Z1353,Z5106,Z1353,Z1353⟩,⟨Z2162,(R (R Z5604 u96 96) u120 120),Z2162,Z2162⟩,⟨(R u60 Z2947 60),(R Z6608 u52 52),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z579,Z4448,(R Z7781 u64 64),Z579⟩,⟨(R u29 Z1470 29),Z5213,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2279,(R Z5738 u96 96),Z2279,Z2279⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6817 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,Z7177,(R u1 Z100 1)⟩,⟨(R Z930 u84 84),Z4931,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1760,(R (R Z5363 u84 84) u96 96),Z1760,Z1760⟩,⟨(R Z2487 u80 80),Z6062,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z293,Z3859,(R Z7500 u64 64),Z293⟩,⟨(R u88 Z1179 88),Z5027,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1945,(R Z5495 u120 120),Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z6440,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z509,(R Z4190 u84 84),(R Z7691 u52 52),Z509⟩,⟨Z1385,Z5132,Z1385,Z1385⟩,⟨Z2189,Z5638,Z2189,Z2189⟩,⟨(R Z2998 u124 124),(R Z6658 u52 52),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4536 u96 96),Z7808,(R Z612 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z5769,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,(R Z6862 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z155,Z3644,Z7249,Z155⟩,⟨Z988,Z4957,Z988,Z988⟩,⟨Z1819,(R Z5383 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2515 113),Z6154,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3882,Z7528,(R u72 Z383 72)⟩,⟨(R u93 Z1292 93),Z5060,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R Z5535 u96 96),Z1976,Z1976⟩,⟨Z2778,Z6520,Z2778,Z2778⟩⟩,⟨⟨Z543,Z4230,(R (R Z7722 u52 52) u64 64),Z543⟩,⟨Z1410,(R (R Z5157 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2232,(R (R Z5672 u39 39) u103 103),Z2232,Z2232⟩,⟨(R u60 Z3055 60),(R Z6686 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4593,(R Z7834 u52 52),(R Z718 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5262 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z5802,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3390,Z6918,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33271 ok33271)
