import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s30925 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 819747494782369816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559225) (lf 747682759421771784) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 135249460641806) (lf 1876069) (lf 1876069))) (node (node (lf 13745036271623) (lf 3506557) (lf 13745036271623) (lf 13745036271623)) (node (lf 130303739076749) (lf 105563585773596) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 13153894427) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 1153012774138593302) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 1144009973803499566) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 8265096200508301541416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771141) (lf 1130533262130511942) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852433461) (lf 135255768875116) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286299) (lf 10469212176) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 105565196386356) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 7231952413996934955016) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 9002983986652628320312) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 1008905279020367896) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 10403020812) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 91269397528596) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812293645844612) (lf 89620666875928) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 94568603549726) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315480589) (lf 16509747227) (lf 7315480589) (lf 7315480589)) (node (lf 131957302051044) (lf 130852890460196) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 117108525670533) (lf 12885426211) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 8264961094718503436332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 1130537662861443182) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310421719) (lf 7305739405685070168100) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302559) (lf 864783491727163408) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 109963377180726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123160135106716) (lf 9003056017858387312648) (lf 123160135106716) (lf 123160135106716)) (node (lf 3162391) (lf 1153049062452035672) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 15637749925) (lf 1144037459110920216) (lf 15637749925) (lf 15637749925)) (node (lf 15503794375) (lf 1130522263255973902) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 8560117993903508357140) (lf 16577798375) (lf 16577798375))) (node (node (lf 3020136461) (lf 10469531676) (lf 3020136461) (lf 3020136461)) (node (lf 131954281660584) (lf 116558836432926) (lf 131954281660584) (lf 131954281660584)) (node (lf 1071978770662473870) (lf 1130534359360454692) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114734831) (lf 118759604551736) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517546404981246148614) (lf 14362632278) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 8264952088618760306734) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1153002877594271752) (lf 135804116066455) (lf 135804116066455)) (node (lf 25502318652) (lf 8560181053094384680996) (lf 25502318652) (lf 25502318652))) (node (node (lf 417827) (lf 1144009971319816208) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 8855446067257749012544) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 107761535320076) (lf 17114587295) (lf 17114587295)) (lf 3178789))) (node (node (node (lf 4764852231) (lf 3342703) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 94568469331996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 738675561106538518) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960348811304) (lf 118757322850326) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 96217938911371) (lf 11275624488) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 7379508369780556333096) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 1130512370469748792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 129755660517446) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48929945346069) (lf 105557411430416) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339638497305) (lf 8265105211006091182126) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287234073) (lf 134149546344456) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358904033) (lf 8560118003799113007142) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 125906229502117) (lf 1144024264971190288) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 131955757547606) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 8781388846397831544844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 1008898681950502936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 1130511267736879112) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 7231862345302922264590) (lf 7047258149) (lf 7047258149))) (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810471) (lf 8265105201110486532124) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906121) (lf 13288824902) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 1153029266813255702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 117659019165736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1130531064315183192) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706416615636) (lf 17181818990) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1286173) (lf 783713199668314128) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 116560312827956) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 1153022668803866632) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 1153055657374416952) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378440712) (lf 963870381587218456) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1026937276696404162) (lf 1130494775330652172) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 118757188632596) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 1335320) (lf 1006739467) (lf 1006739467)) (node (lf 16174669997) (lf 8855220868584682405918) (lf 16174669997) (lf 16174669997)) (node (lf 7315431437) (lf 2097403) (lf 7315431437) (lf 7315431437)) (node (lf 131957302001836) (lf 101166210285606) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 954848892909928580) (lf 13422362659) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 109962706092076) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 76974940848136) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323383) (lf 8781478931584518651940) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960982613777399822) (lf 11274616848) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 117659958689846) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 1153055654153191432) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 1153055660595642472) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 15637881001) (lf 7084261378811794538524) (lf 15637881001) (lf 15637881001)) (node (lf 14430036103) (lf 1130493676355878932) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 8560172037099036901396) (lf 16040911047) (lf 16040911047))) (node (node (lf 85771370446980) (lf 783715955963707422) (lf 85771370446980) (lf 85771370446980)) (node (lf 12282405043) (lf 9371909846634584522782) (lf 12282405043) (lf 12282405043)) (node (lf 925793) (lf 1130504672680280102) (lf 925793) (lf 925793)) (node (lf 17114718439) (lf 134152767569976) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615985488007) (lf 15033172035) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 7896026214343152943150) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 7305586267904576503816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975227967) (lf 8560262117887677497380) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1466531) (lf 12080021520) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 139650862661696) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 129751768203276) (lf 141302345474265) (lf 141302345474265)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3211639) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059428) (lf 8855220867485170778140) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745221) (lf 1130511268676403222) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388457) (lf 135249997512726) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671480967) (lf 819749701120606252) (lf 10671480967) (lf 10671480967)) (node (lf 101716973740181) (lf 7084369471799921393704) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 1130533261190987832) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837160) (lf 17181491270) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 31337759285257) (lf 131948911722512) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719541) (lf 9371954891426951331886) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 6789140484234552836104) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304291786976) (lf 8707908129171172032550) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 8412490009117514285188) (lf 14362001424) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 139653010145376) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 9002839847275296391180) (lf 1876163) (lf 1876163)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1008900880973791256) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 1130531058946473992) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1153022669206519822) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328850567594852366) (lf 131951865233436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044953874296258696) (lf 16846225512) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584194661) (lf 1153055655092715542) (lf 7584194661) (lf 7584194661))) (node (node (lf 29138736029701) (lf 1080963973643788342) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339772698647) (lf 131952670539816) (lf 31339772698647) (lf 31339772698647)) (node (lf 8117540287063797563540) (lf 1130538760896692312) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 6789149506826970382372) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1279055281468424204) (lf 900806791724777488) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 2056381) (lf 131953475846196) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1153029265873731592) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 8707836088069808390212) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 1008911876090232856) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026937276495052932) (lf 1130533258238197772) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 134150351650836) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 756694358065217564) (lf 13624254603) (lf 13624254603)) (node (lf 12953428137) (lf 8855247890182446678046) (lf 12953428137) (lf 12953428137)) (node (lf 16040845511) (lf 1130504672546062372) (lf 16040845511) (lf 16040845511)) (node (lf 69826438324271) (lf 127554489745446) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 963886874261880899) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 8855401020266358947884) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511405016791359471638) (lf 8559919828922833928200) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144050111280365750) (lf 7969876235535350530084) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 999886538786652302) (lf 1080958476085461008) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499765) (lf 131953610063926) (lf 499765) (lf 499765)) (node (lf 1843423) (lf 6051198665889813790732) (lf 1843423) (lf 1843423)) (lf 3473693))) (node (node (node (lf 7231862348606289805445) (lf 3228009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 86871887822876) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 1130522263658627092) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 8560262109091584475156) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 954849988058832926) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 131951999451166) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1044926383417786406) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 118760409858116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 819742003734659206) (lf 17046986878) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558581) (lf 9371765740242601426990) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 91268592222216) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884494345342271550) (lf 8781695104366632828964) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88255274414894044227608610) (lf 12214255632) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309023) (lf 131954818023496) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668572) (lf 17181016076) (lf 140752589668572) (lf 140752589668572)) (lf 3260711))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 11611234445) (lf 7379508363183486566428) (lf 11611234445) (lf 11611234445)) (node (lf 5973286921) (lf 1130533258909286422) (lf 5973286921) (lf 5973286921)) (node (lf 1080992019110461608) (lf 7231862349700968775702) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9346855575561) (lf 11544059948) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447573) (lf 7822284270745919422504) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530437) (lf 1130512371275055172) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896691) (lf 134154915053656) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428896601853558792) (lf 756690501989793808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845495992488) (lf 7379517383576880857140) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311374647496) (lf 9002749773083725561864) (lf 119311374647496) (lf 119311374647496)) (node (lf 1157564758318907584) (lf 7305793459875714990136) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 30239724216359) (lf 864776894657298456) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 1130480481410842632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 91268994875406) (lf 1892547) (lf 1892547)) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 11677319192) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728707) (lf 1130538755527983112) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 6051207677487115059220) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111943) (lf 105564055535632) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226791) (lf 92369580261406) (lf 12819226791) (lf 12819226791)) (node (lf 1663115) (lf 15973179502) (lf 1663115) (lf 1663115)) (node (lf 893029) (lf 108862657576996) (lf 893029) (lf 893029))) (node (node (lf 99516339626131) (lf 1144014371850010678) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 7379508371979579588652) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834291348) (lf 1130538761970434152) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975260727) (lf 8560036937906308562980) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 990878240020267148) (lf 10603446288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056383) (lf 8265006136212335362102) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 8560262102494514708488) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408145) (lf 1153049061244076102) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 13422362648) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736542807803314182) (lf 10403037198) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 6789140490831622602772) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 900827138327379996) (lf 1155085) (lf 1155085)) (node (lf 105564794618024) (lf 7896071241543333707806) (lf 105564794618024) (lf 105564794618024)) (node (lf 122059348295822) (lf 1130522264732368932) (lf 122059348295822) (lf 122059348295822)) (node (lf 13503584176538450182190) (lf 135251071254566) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 47830836387863) (lf 14227767363) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418983) (lf 123156845821996) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 1152999579059339272) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 9002893903664964468772) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1335331) (lf 954858784151683088) (lf 1335331) (lf 1335331)) (node (lf 12953559221) (lf 9371846814931498893376) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 6051207673089068548108) (lf 17114587351) (lf 17114587351)) (lf 3408159))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 8264898035527627112476) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 1130537656821645332) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960349040712) (lf 90170020102166) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25840603750411) (lf 774711505823563816) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638464533) (lf 8264925063722461151272) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1130537658029604902) (lf 14295916691) (lf 14295916691)) (node (lf 16175194349) (lf 135253084520516) (lf 16175194349) (lf 16175194349))) (node (node (lf 963870386419851398) (lf 92361661284368) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35737953558553) (lf 9371810776238875213870) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106505241) (lf 118756383326216) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445881521099734106334) (lf 9076861023945032040484) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413531813) (lf 12885426192) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 123159530176596) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 7305649320498383061004) (lf 876645) (lf 876645)) (lf 3375405))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 11611185293) (lf 8264961085922410414108) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147973) (lf 11141341222) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992018976014504) (lf 8781388851895389683734) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1224988445433233416) (lf 1008901984982138926) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 8265042157312772997160) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 1130538759554515012) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 135255500439656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560971784) (lf 864776894657298448) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565532881064) (lf 7379562419573154644020) (lf 105565532881064) (lf 105565532881064)) (node (lf 778315) (lf 8560036922513145774088) (lf 778315) (lf 778315)) (node (lf 3219847) (lf 7969885253729721565240) (lf 3219847) (lf 3219847))) (node (node (lf 88858040197222780681601030) (lf 756691601501437976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926223028280) (lf 10402988040) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 127552879132686) (lf 1925283) (lf 1925283)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 864783491727163416) (lf 100617059377319) (lf 100617059377319)) (node (lf 141300197728441) (lf 1130494775062216712) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 17181032462) (lf 7315726437) (lf 7315726437))) (node (node (lf 13745036271621) (lf 3539325) (lf 13745036271621) (lf 13745036271621)) (node (lf 8707709974640019669132) (lf 7822320292945868685340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 13154607172) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 8560117995003019984918) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 1144009971319988270) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 116559507521576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307415701) (lf 1130534361642156102) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724904574675183108148) (lf 17181802604) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302683) (lf 1144000075715018768) (lf 1302683) (lf 1302683)) (node (lf 516139) (lf 7822320306140008218676) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 7305739390291907379208) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 1153049060304551992) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 12080021528) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 16845471756) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 101165002326036) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812293645844612) (lf 95660598911000) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8781505959233624260750) (lf 7084333437505344225310) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 892997) (lf 16510050422) (lf 892997) (lf 892997)) (node (lf 1080994218402152620) (lf 134151425392676) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117110136348821) (lf 12886237248) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 100067101294636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 1130538762373087342) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310421687) (lf 7969822192339821985828) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551816850382935736334) (lf 900812289282998288) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548349) (lf 9371846809433940754486) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1153049057083326472) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 1153055659521900632) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 16107044888) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 1130538755930636302) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 9002839851673342902292) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 13087506460) (lf 95118293049483) (lf 95118293049483)) (node (lf 131954281644200) (lf 8265105202209998159902) (lf 131954281644200) (lf 131954281644200)) (node (lf 794697) (lf 1130537657895387172) (lf 794697) (lf 794697)) (node (lf 140203907735727) (lf 127555697705016) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488019) (lf 14362001475) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 8855247898978539700270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 82472499068936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25502253116) (lf 8707755005684329529380) (lf 25502253116) (lf 25502253116))) (node (node (lf 1351843) (lf 900818886352863248) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 123158187999296) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 108861046964236) (lf 1843297) (lf 1843297)) (lf 3195173))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 7084333436405832597532) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 1130493676490096662) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960214593576) (lf 127553416003606) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10671480971) (lf 11274838056) (lf 10671480971) (lf 10671480971)) (node (lf 93089501971846011145191444) (lf 7822230227550390878248) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1130522266074546232) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 130855172161606) (lf 16175177961) (lf 16175177961))) (node (node (lf 31337759301641) (lf 109955994812432) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953443865) (lf 117659421818926) (lf 35737953443865) (lf 35737953443865)) (node (lf 12691760790363645214744) (lf 135249057988616) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358904001) (lf 1153022670817132582) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 125906229436549) (lf 1080980466318344208) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292335) (lf 9372026971011221946454) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 9002749775282748817420) (lf 1892581) (lf 1892581)) (lf 3457327)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 11274616856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 1130512367248523272) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 7305649321597894688782) (lf 7852630117) (lf 7852630117))) (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 117658213859356) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258756) (lf 16845946950) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 1153030366324899862) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 8855446054063609479208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206549) (lf 1130533263338471512) (lf 134705007206549) (lf 134705007206549)) (node (lf 134706416615604) (lf 135256305746036) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10478020865789331144716) (lf 810734797835190288) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 8855401024664405458996) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 7969876220142187741192) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 1153056756886061112) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 11342766245) (lf 1008906378532012056) (lf 11342766245) (lf 11342766245)) (node (lf 954873085387358340) (lf 882790748511567884) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 127553281785876) (lf 7449944167) (lf 7449944167))) (node (node (lf 80396297311661228071944203) (lf 548888) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12953444521) (lf 95668115193886) (lf 12953444521) (lf 12953444521)) (node (lf 16040681671) (lf 747687708499165220) (lf 16040681671) (lf 16040681671)) (node (lf 1957999) (lf 107763280150566) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519248530) (lf 13423108168) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107957911) (lf 9371846803936382615596) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 6124949611188743929864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310192311) (lf 9002839860469435924516) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 105014031999119) (lf 864785690750451728) (lf 105014031999119) (lf 105014031999119)) (node (lf 532541) (lf 8855446061760190873654) (lf 532541) (lf 532541)) (node (lf 6376054815) (lf 1153056753664835592) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 1153056760107286632) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3260771) (lf 11074183301) (lf 11074183301)) (node (lf 15637749897) (lf 7379409283991684235292) (lf 15637749897) (lf 15637749897)) (node (lf 8486466154191170060422) (lf 1130494775867523092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 8781532965983954173972) (lf 16040911015) (lf 16040911015))) (node (node (lf 94567463469188) (lf 819744752982736926) (lf 94567463469188) (lf 94567463469188)) (node (lf 12148170899) (lf 8855446048566051340318) (lf 12148170899) (lf 12148170899)) (node (lf 794641) (lf 1130511269750145062) (lf 794641) (lf 794641)) (node (lf 17114718383) (lf 135252279214136) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171532423) (lf 15033983072) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 8264961095818015064110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 9076473698983914684424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884563640382) (lf 8707836070477622345764) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1351717) (lf 1144013269854748688) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 116561655005256) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 130851279847436) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 95667980976156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166948361) (lf 1130512368188047382) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 17181098006) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745222791) (lf 954857689941966892) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025331) (lf 8264961092519480180776) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 1130534360702631992) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 127557845188696) (lf 1990771) (lf 1990771))) (node (node (lf 48929945329673) (lf 196624) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974313) (lf 131953073193006) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622493385) (lf 7969732104954111623176) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304291786944) (lf 9003056034351061729318) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 8412526037914533249156) (lf 15033171984) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 139654083887216) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 8707908114877520871436) (lf 1876131) (lf 1876131)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 11543085080) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 1130533257969762312) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 8707908115977032499214) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869319544422404) (lf 1335363) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142328850567594819598) (lf 139648446742556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044953874296242312) (lf 15838576667) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 925805) (lf 91270471270436) (lf 925805) (lf 925805))) (node (node (lf 46732801155093) (lf 12215148598) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 139649252048936) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406036) (lf 1130533264412213352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134705476960436) (lf 7231871364596804927524) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 103914386137229) (lf 954849988058529808) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564851) (lf 9372026952319524274228) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 7969885227341442498568) (lf 2056403) (lf 2056403)) (node (lf 3490059) (lf 1153049061109858372) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 12416524455) (lf 12885426200) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 1130537656284774412) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 135249863294996) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 783715955829489692) (lf 11476787339) (lf 11476787339)) (node (lf 16174653609) (lf 98966650126366) (lf 16174653609) (lf 16174653609)) (node (lf 14966907023) (lf 1130511269615927332) (lf 14966907023) (lf 14966907023)) (node (lf 13503584177088541573222) (lf 129753513033766) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 17044108140563) (lf 1080980469741125716) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802505339063) (lf 117659287601196) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215052822) (lf 8707493781512778776584) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144050111280234678) (lf 8560172045895129923620) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 999903581552459926) (lf 11543085072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 9372026953419035902006) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 7231790286609372577804) (lf 17114603743) (lf 17114603743)) (lf 3490077))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 6346436651858344083484) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 1130531059751780372) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 8707908119275567382548) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17043571204107) (lf 10940039198) (lf 17043571204107) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 139648580960286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 1130531060959739942) (lf 5839167571) (lf 5839167571)) (node (lf 7584211053) (lf 127556503011396) (lf 7584211053) (lf 7584211053))) (node (node (lf 963857191810515078) (lf 17046683715) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772813353) (lf 7896071250339426730030) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603545) (lf 101164197019656) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358953199) (lf 9003056033251550101540) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88255274378863047984037892) (lf 954868679756480528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 9372026963314640552008) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668568) (lf 6125057699778824273932) (lf 140752589668568) (lf 140752589668568)) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 15906218155) (lf 8264952078723155656732) (lf 15906218155) (lf 15906218155)) (node (lf 7047028745) (lf 1130537656955863062) (lf 7047028745) (lf 7047028745)) (node (lf 8855486620552901755048) (lf 7305649325995941199894) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1140973581) (lf 11543273516) (lf 1140973581) (lf 1140973581)) (node (lf 134702859493557) (lf 8265006128515753967656) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771155) (lf 1130522266879852612) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662547) (lf 135254426697816) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573011789929414664) (lf 774704900767711248) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532897460) (lf 8264961099116549947444) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687688) (lf 6789149491433807593480) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303352131776) (lf 7969876246530466807864) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 30239321546759) (lf 900805692213133336) (lf 30239321546759) (lf 30239321546759)) (node (lf 1441187619047702584) (lf 1130481580922486792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 101164599672846) (lf 1892515) (lf 1892515)) (lf 3178809)))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 819754091852234776) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 140754333794312) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8559964871516177481748) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261111941) (lf 1335312) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745419407) (lf 7084324430306089467934) (lf 11745419407) (lf 11745419407)) (node (lf 614469) (lf 16846274670) (lf 614469) (lf 614469)) (node (lf 892973) (lf 118758262374436) (lf 892973) (lf 892973))) (node (node (lf 117108525670547) (lf 1144014369366499382) (lf 117108525670547) (lf 117108525670547)) (node (lf 65425170161703) (lf 8264952087519248678956) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 140754334580840) (lf 1761367) (lf 1761367)) (node (lf 69826975162455) (lf 8707610890496253411364) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 990895282651873428) (lf 1144001175226662928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 105565330604086) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 8707836055084459556872) (lf 15101305045) (lf 15101305045)) (node (lf 3440913) (lf 1153055658313941062) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 14227767320) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 16845488142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 7231862348601457147924) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957921293) (lf 954852741669879836) (lf 24740957921293) (lf 24740957921293)) (node (lf 1080969475363537064) (lf 8265006123018195828766) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 130855441318030) (lf 1044925283906158628) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203907735787) (lf 17181229094) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447000599) (lf 1144030864524427348) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 9371954890327439704108) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 81372987424776) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 9076680879959936892964) (lf 2089211) (lf 2089211))) (node (node (lf 303139) (lf 1008901980485435408) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 8265096213702441074752) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 90169349013516) (lf 14967038111) (lf 14967038111)) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3244399) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 92369446043676) (lf 15772000427) (lf 15772000427)) (node (lf 4899528713) (lf 1130538756333289492) (lf 4899528713) (lf 4899528713)) (node (lf 13282160193960349040680) (lf 91269531746326) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9961376916589078724614) (lf 783718705078321192) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864357) (lf 95668786282536) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 1130538757541249062) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363561) (lf 17181474884) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026205551422750854) (lf 95660598820880) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772715033) (lf 109962840309806) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287332425) (lf 127552476479496) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099733975230) (lf 1153051257985663012) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517145063557) (lf 1144019866924613648) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 131955623329876) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 7969732107153134878732) (lf 942181) (lf 942181)) (lf 3391789))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 15906218149) (lf 100066027552796) (lf 15906218149) (lf 15906218149)) (node (lf 110514274869385) (lf 16845684774) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 9076536757075279380502) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 1080959575597277230) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 8855337967672552390696) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237829) (lf 972886377069330459) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007157) (lf 17181769832) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 900805692213133328) (lf 237595) (lf 237595)) (node (lf 516157) (lf 7822284277342989189172) (lf 516157) (lf 516157)) (node (lf 680011) (lf 8707610875103090622472) (lf 680011) (lf 680011)) (node (lf 3227907) (lf 9002902921859335503928) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120685952419553314) (lf 1008893184392282136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223011896) (lf 16845438984) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990851) (lf 129751902421006) (lf 1990851) (lf 1990851)) (lf 3391803))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (node (lf 100617059360903) (lf 900812289282998296) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559293) (lf 828747552714588168) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 6125057700878335901710) (lf 7852597349) (lf 7852597349))) (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 109961632350236) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 16845930564) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 9002839852772854530070) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 900818892459933748) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 9371900844932887904296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 1130537660177088582) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706483601589) (lf 134156391448686) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269907) (lf 756691601501437968) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 109963242962996) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 7969822176946659196936) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 9003074058645175894072) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 864791188308672536) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907571875973) (lf 738675560435449868) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 107762072190996) (lf 15369543845) (lf 15369543845))) (node (node (lf 109962438189190) (lf 98966985670680) (lf 109962438189190) (lf 109962438189190)) (node (lf 11745468585) (lf 7895990176750040891422) (lf 11745468585) (lf 11745468585)) (node (lf 565261) (lf 16846340214) (lf 565261) (lf 565261)) (node (lf 131957302050988) (lf 135250937036836) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 8265006130714777223212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003799) (lf 1130538762775740532) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805995245751) (lf 8560118002699601379364) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960965571011592206) (lf 954855485616750608) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 116560447045686) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 8781713103371979554824) (lf 8523620447) (lf 8523620447)) (node (lf 3408153) (lf 8781713156148537688168) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 17046683672) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 10403086356) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 1153022669609173012) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049477) (lf 756694358199435294) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 8855401012569777553438) (lf 1466419) (lf 1466419)) (node (lf 925769) (lf 1130538757407031332) (lf 925769) (lf 925769)) (node (lf 16175194287) (lf 129754720993336) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532435) (lf 15033172003) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 98967723868206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 6124994647185017716744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 208914994790460) (lf 8781541981979301953572) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1368227) (lf 954862082686615568) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 9371954901322555981888) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 118756651761676) (lf 193520556818520) (lf 193520556818520)) (lf 3260709))) (node (node (node (lf 4764917767) (lf 3277173) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 7895990175650529263644) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 1130494776001740822) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 129752439291926) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222795) (lf 1144006675268616232) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 8264952085320225423400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610181) (lf 1044936279022436408) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248952557) (lf 134153707094086) (lf 17248952557) (lf 17248952557))) (node (node (lf 48929945346057) (lf 116553869885456) (lf 48929945346057) (lf 48929945346057)) (node (lf 11511025036863824265240) (lf 8855446057362144362542) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509781) (lf 17180983304) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304358772929) (lf 1153030367398641702) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6641602578041397330052) (lf 14227767312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 139652339056726) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 9076536751577721241612) (lf 1925349) (lf 1925349)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 864785690750451736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 581699) (lf 1130522262853320712) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 7969732108252646506510) (lf 7315693605) (lf 7315693605))) (node (node (lf 79790579942186610048679940) (lf 3473791) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11142112669538808283150) (lf 123155772080156) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 972888033719779464) (lf 16846094424) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 893035) (lf 8707908120375079010326) (lf 893035) (lf 893035))) (node (node (lf 29139004497941) (lf 1144013269854871604) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 123156577386536) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1130534362850115672) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416484532) (lf 17181868148) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1279038238836817932) (lf 819741997224149008) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1548459) (lf 117659824472116) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 8560172030501967134728) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 1153030369411907652) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335525) (lf 12214255640) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026930679425286276) (lf 1130512367516958732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 129752305074196) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 139648916504600) (lf 9597722763) (lf 9597722763)) (node (lf 16174669993) (lf 9371729702649489375262) (lf 16174669993) (lf 16174669993)) (node (lf 13624729743) (lf 1130494776941264932) (lf 13624729743) (lf 13624729743)) (node (lf 62129856929839) (lf 108862791794726) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 954862087049461892) (lf 13422362691) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669491) (lf 8265096202707324796972) (lf 135802102669491) (lf 135802102669491)) (node (lf 103366625961301253300994070) (lf 7231754255613330292744) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805189939383) (lf 9076626836764408348708) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 122606218043535) (lf 900814488306286608) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094074925) (lf 123157516910646) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 78074720927756) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 1153056760509939822) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160329) (lf 8264852999531353325596) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 1130504671472320532) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 8560181044298291658772) (lf 16577781959) (lf 16577781959))) (node (node (lf 94568470126730) (lf 864780749256523806) (lf 94568470126730) (lf 94568470126730)) (node (lf 16308936883) (lf 123155906297886) (lf 16308936883) (lf 16308936883)) (node (lf 925713) (lf 1130512369261789222) (lf 925713) (lf 925713)) (node (lf 9372026984762366017710) (lf 17181376568) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782210711) (lf 16107462768) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 8855256906177794457646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1153003977105915912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563509310) (lf 1153040262869221412) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 29140078370853) (lf 864791188308672528) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 117661166649416) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095064) (lf 134149814779916) (lf 123709958095064) (lf 123709958095064)) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3277175) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238057828838834188) (lf 9371729701549977747484) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259970569) (lf 1130522263792844822) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 6125057705276382412822) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11745353871) (lf 963864884028997667) (lf 11745353871) (lf 11745353871)) (node (lf 99517816152213) (lf 8855256902879259574312) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544182333624451366932) (lf 1130537659237564472) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986913395) (lf 129756868477016) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846101) (lf 139646432641040) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719529) (lf 139649654702126) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627905638600) (lf 8560027915313891016712) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304291655872) (lf 1153049059096592422) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 8412526040113556504708) (lf 16107044880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 137997836312584) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 82472901722126) (lf 1925351) (lf 1925351)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 864786790262095896) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 1130534357481406472) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1153049057485979662) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605869320014209030) (lf 107212852920336) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452199) (lf 6346436652957855711262) (lf 11745452199) (lf 11745452199)) (node (lf 1663051) (lf 15838961772) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 101166076067876) (lf 7584194605) (lf 7584194605))) (node (node (lf 46732801187861) (lf 12214362166) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 7895990184446622285868) (lf 65424767508503) (lf 65424767508503)) (node (lf 9002984002601856041108) (lf 1130534363923857512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 7305658340891777351716) (lf 2023543) (lf 2023543))) (node (node (lf 121506572181645) (lf 963857187447488528) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564843) (lf 139650057355316) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 8560181037701221892104) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 8560262136579375169606) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 11342766217) (lf 954873077803057176) (lf 11342766217) (lf 11342766217)) (node (lf 12027736550504451858498) (lf 1130538755796418572) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927751) (lf 17181081620) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 810737553593761820) (lf 13624270987) (lf 13624270987)) (node (lf 16174817453) (lf 8264961087021922041886) (lf 16174817453) (lf 16174817453)) (node (lf 16040648847) (lf 891802896575283236) (lf 16040648847) (lf 16040648847)) (node (lf 110621361578709332567834670) (lf 130853024677926) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 47830433718291) (lf 14227767331) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107859607) (lf 9371909854331165917228) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 78074452492296) (lf 119311441748167) (lf 119311441748167)) (node (lf 1112522164304265398) (lf 8707745998485074772004) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459918) (lf 1144008871808172048) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499757) (lf 139650191573046) (lf 499757) (lf 499757)) (node (lf 15101321375) (lf 8559955859918876213260) (lf 15101321375) (lf 15101321375)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 7181033515) (lf 6641584557038233780252) (lf 7181033515) (lf 7181033515)) (node (lf 40136939708425) (lf 1130533258775068692) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 9003056024455457079316) (lf 1908841) (lf 1908841))) (node (node (lf 17043571204103) (lf 10603749406) (lf 17043571204103) (lf 17043571204103)) (node (lf 1482805) (lf 8264916056523206393896) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1130533259983028262) (lf 14430150867) (lf 14430150867)) (node (lf 7584211049) (lf 129755526299716) (lf 7584211049) (lf 7584211049))) (node (node (lf 963870386419851410) (lf 85763786211344) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 31339772813337) (lf 8265006131814288850990) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 107761266884616) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358953151) (lf 9076843009546522525732) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274414891845003001860) (lf 963875879145439248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 139651399532616) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652184) (lf 6789140486433576091660) (lf 140752589652184) (lf 140752589652184)) (lf 3326247))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 98966515908636) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 1130538756467507222) (lf 57730333745161) (lf 57730333745161)) (node (lf 1049465172316979368) (lf 7969732112650693017622) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140973577) (lf 1144008871808360492) (lf 1140973577) (lf 1140973577)) (node (lf 101716973625493) (lf 105564391079976) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 1130531062973005892) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 17181638744) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028832560988180) (lf 783712100156669968) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717040857256) (lf 8855256909476329340980) (lf 101717040857256) (lf 101717040857256)) (node (lf 123159866671304) (lf 7305658325498614562824) (lf 123159866671304) (lf 123159866671304)) (node (lf 3187075) (lf 8560172056890246201400) (lf 3187075) (lf 3187075))) (node (node (lf 56628540153895) (lf 1008892084880637976) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441187619047702584) (lf 1130484879457419272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 107761669537806) (lf 1990891) (lf 1990891)) (lf 3211577)))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 864790088797028376) (lf 57727112241161) (lf 57727112241161)) (node (lf 5704851525) (lf 1130484879725854732) (lf 5704851525) (lf 5704851525)) (node (lf 15906676933) (lf 1153003977911222292) (lf 15906676933) (lf 15906676933))) (node (node (lf 92368171745412) (lf 548880) (lf 92368171745412) (lf 92368171745412)) (node (lf 16040452263) (lf 7895981169550786134046) (lf 16040452263) (lf 16040452263)) (node (lf 893003) (lf 16375832692) (lf 893003) (lf 893003)) (node (lf 132507057873069) (lf 127554355527716) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283283) (lf 954868679756505152) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 98967589650476) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254355) (lf 1130534364192292972) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975031351) (lf 9002758795676143108132) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282651873420) (lf 774711497837576208) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056371) (lf 7822320307239519846454) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 1153040260990173192) (lf 15101304989) (lf 15101304989)) (node (lf 3457297) (lf 1153056757825585222) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 12416524453) (lf 14362001432) (lf 12416524453) (lf 12416524453)) (node (lf 12027736550504384708614) (lf 1130494775464869902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 8560027921910960783380) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946296333) (lf 1080971123422527516) (lf 1946296333) (lf 1946296333)) (node (lf 131953073684648) (lf 105563719991326) (lf 131953073684648) (lf 131953073684648)) (node (lf 130856783528078) (lf 1130531060825522212) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194347) (lf 107764488110136) (lf 16175194347) (lf 16175194347))) (node (node (lf 47832447049751) (lf 1080981565829988387) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 131952938975276) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 6124985639985762959368) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 1153029267752779812) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 1080959575597105168) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 116561118134336) (lf 12953559197) (lf 12953559197)) (node (lf 2089183) (lf 91268860657676) (lf 2089183) (lf 2089183)) (lf 3473695))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 6420241642551826022428) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 10403102742) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807456308923179341512744) (lf 101165136543766) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961448974183116652550) (lf 819747502097350696) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864341) (lf 6715425583125804515368) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 140754334040102) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 118760544075846) (lf 16175194345) (lf 16175194345))) (node (node (lf 13745439023113) (lf 98959536357392) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542185) (lf 9371846805035894243374) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332377) (lf 129751499767816) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099197104318) (lf 1153055656032239652) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229469349) (lf 1080973869248479248) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 139652204838996) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 8560027917512914272268) (lf 942183) (lf 942183)) (lf 3457325))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992653) (lf 7822284264148849655836) (lf 12684992653) (lf 12684992653)) (node (lf 128107668906183) (lf 12348489755) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 1153011674626949142) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 11678277678) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 109962437656616) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007239381) (lf 1130522267014070342) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852679221) (lf 130857722298476) (lf 7852679221) (lf 7852679221))) (node (node (lf 253979) (lf 954848888546885648) (lf 253979) (lf 253979)) (node (lf 499763) (lf 8265006135112823734324) (lf 499763) (lf 499763)) (node (lf 1558297153620230170) (lf 9002758780282980319240) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3293443) (lf 1153030368606601272) (lf 3293443) (lf 3293443))) (node (node (lf 88859811084653856798556166) (lf 10603446296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575609) (lf 738675560167014408) (lf 12953575609) (lf 12953575609)) (node (lf 1990819) (lf 130851414065166) (lf 1990819) (lf 1990819)) (lf 3473723))))) (node (node (node (node (node (lf 548871) (lf 3473729) (lf 548871) (lf 548871)) (node (lf 6715398561535624495238) (lf 963862685005709336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17248559289) (lf 1130504670667014152) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 6789140487533087719438) (lf 7047258181) (lf 7047258181))) (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841409253391) (lf 116558702215196) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 13288128539) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 1153022669743390742) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161207443) (lf 954862087988478004) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 8265105207707556298792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 1130538759688732742) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 135255903092846) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269899) (lf 774706000279355408) (lf 1269899) (lf 1269899)) (node (lf 11584834534455200006170) (lf 9371846808334429126708) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810587) (lf 8560117987306438590472) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 9003083065844430651448) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920724715757726105608) (lf 900819985864507416) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125908377182341) (lf 1130493675819008012) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 108861583835156) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 109962438189188) (lf 116559171977240) (lf 109962438189188) (lf 109962438189188)) (node (lf 12953444525) (lf 8264925058224903012382) (lf 12953444525) (lf 12953444525)) (node (lf 892941) (lf 2097307) (lf 892941) (lf 892941)) (node (lf 130307833233580) (lf 17181212708) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 810733704834072708) (lf 1144019866924638272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407757334) (lf 105564659515436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641372183) (lf 140754334695542) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310323415) (lf 8707691955289546227748) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960982613777399830) (lf 1008898681950502928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 8855401025763917086774) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 9003074032256896827400) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 9003074085033454960744) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 12416524425) (lf 6346391615862070296604) (lf 12416524425) (lf 12416524425)) (node (lf 15503909063) (lf 16845537300) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 7305793440084505690132) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907278172292) (lf 774708756708950046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 598033) (lf 828753601303609382) (lf 598033) (lf 598033)) (node (lf 17114718443) (lf 130854232637496) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145171) (lf 15033720928) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 7084369475098456277038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 6789077433839769534472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 9076689887159191650340) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 1080962874132037648) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 131954281152576) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490649) (lf 127552744914956) (lf 141302345490649) (lf 141302345490649)) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3342709) (lf 4765048839) (lf 4765048839)) (node (lf 11068316684945203691532) (lf 8264925057125391384604) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 4899512329) (lf 1130504671606538262) (lf 4899512329) (lf 4899512329)) (node (lf 132506789388489) (lf 134150485868566) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911367) (lf 783720904101576748) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740197) (lf 98967321215016) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 1130531062167699512) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952553) (lf 135253218738246) (lf 17248952553) (lf 17248952553))) (node (node (lf 48932092846103) (lf 117653515730960) (lf 48932092846103) (lf 48932092846103)) (node (lf 11511056563710483300376) (lf 123156980039726) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 119311441764553) (lf 6125057697579801018376) (lf 119311441764553) (lf 119311441764553)) (node (lf 141303419248833) (lf 8560262118987189125158) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8412526040113757855906) (lf 1144030862041055248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325175) (lf 131956428636256) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 1153011673955860492) (lf 1990885) (lf 1990885)) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 900814488306286616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 1044920334828765192) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 9002749776382260445198) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11142328842320922066958) (lf 9371954881531346681884) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044945627757707400) (lf 15570526312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742765) (lf 1153049058022850582) (lf 7315742765) (lf 7315742765))) (node (node (lf 46731190542357) (lf 900819991971561526) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 9371954888128416448552) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 1130537661385048152) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 17181884534) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1279055281468424212) (lf 864777994168942608) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1548443) (lf 123157382692916) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 8707745983091911983112) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 8560262135479863541828) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 954868679756480536) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 1130531059214909452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 130851816718356) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 734173611149213724) (lf 11476770955) (lf 11476770955)) (node (lf 16174817455) (lf 8264952079822667284510) (lf 16174817455) (lf 16174817455)) (node (lf 16040681615) (lf 828752501791981604) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574767) (lf 118758396592166) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519248516) (lf 13423370312) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091751) (lf 116559775957036) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 7969624018563054534664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050111280365782) (lf 7305793448880598712356) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 855771350710796430) (lf 954857684640038928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074909) (lf 9371954895824997842998) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 81373255860236) (lf 15101321431) (lf 15101321431)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 8855148809891132719132) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4899528773) (lf 1130512368053829652) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 1153030366190682132) (lf 16577781927) (lf 16577781927))) (node (node (lf 94568470126724) (lf 954852741804097566) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388627) (lf 9371954882630858309662) (lf 12282388627) (lf 12282388627)) (node (lf 7584096273) (lf 1130522264866586662) (lf 7584096273) (lf 7584096273)) (node (lf 1974385) (lf 108864805060676) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145159) (lf 16107044931) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 100067235512366) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 90169080578056) (lf 1777753) (lf 1777753)) (node (lf 1720444884026638398) (lf 8707908128071660404772) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88253503491431971867082756) (lf 1008906378532012048) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309039) (lf 123158724870216) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 135249326424076) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3309943) (lf 13355786375) (lf 13355786375)) (node (lf 11611234469) (lf 7084360458003596869660) (lf 11611234469) (lf 11611234469)) (node (lf 7047159881) (lf 1130531059885998102) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461640) (lf 6789140491931134230550) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 1080958476085649452) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447589) (lf 100066832859176) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 1130538758749208632) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986896947) (lf 130856380121176) (lf 7986896947) (lf 7986896947))) (node (node (lf 48932092846089) (lf 711654505045000208) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703145) (lf 7084369478396991160372) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866687700) (lf 8707601867903835865096) (lf 123159866687700) (lf 123159866687700)) (node (lf 1157564758318907584) (lf 1153055656166457382) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1368103) (lf 17046683664) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 138004682096667) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 90169483231246) (lf 1990887) (lf 1990887)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 1008901980485435416) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 1130537656016338952) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 82473304375316) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605869320014209028) (lf 89620801110032) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11745452175) (lf 8264898036627138740254) (lf 11745452175) (lf 11745452175)) (node (lf 1925323) (lf 16846258284) (lf 1925323) (lf 1925323)) (node (lf 7584194605) (lf 107763145932836) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840614172431630340) (lf 13087719478) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 95669054717996) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 1130537662458789992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975260759) (lf 7969741127546529169444) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 846763051944411276) (lf 1080950779503951888) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 7379562420672666271798) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1153030365385375752) (lf 1663131) (lf 1663131)) (node (lf 3375377) (lf 1153040265150922822) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 15637749927) (lf 1008916274136809496) (lf 15637749927) (lf 15637749927)) (node (lf 12027664485213765386246) (lf 140754333827084) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927719) (lf 6125057704176870785044) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 819744752848519196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817449) (lf 100066161770526) (lf 16174817449) (lf 16174817449)) (node (lf 130856783528134) (lf 1130512369127571492) (lf 130856783528134) (lf 130856783528134)) (node (lf 13503521126143666995246) (lf 134151559610406) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238650343447) (lf 14228414548) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 8855446056262632734764) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 8707502788712033533960) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050110474928310) (lf 8781532974780047196196) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8191210140077751713934) (lf 864786790262095888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499741) (lf 109964048269376) (lf 499741) (lf 499741)) (node (lf 1827031) (lf 82472767504396) (lf 1827031) (lf 1827031)) (lf 3359007))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 7822176177757792567324) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 1130534358286712852) (lf 5973286983) (lf 5973286983)) (node (lf 62129453998121) (lf 1153049057888632852) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603766799) (lf 1144003926154002462) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 7379481348182792060968) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 1130534359494672422) (lf 16309199059) (lf 16309199059)) (node (lf 7584194665) (lf 134153572876356) (lf 7584194665) (lf 7584194665))) (node (node (lf 963870385950048390) (lf 86863432056848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558569) (lf 105564793733166) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348761) (lf 108860778528776) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310388927) (lf 8781713118765142343716) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88255274414894044026257412) (lf 1008911876090232848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 117661971955796) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 7231862344203410636812) (lf 843877) (lf 843877)) (lf 3457321))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 12684992677) (lf 7379517370382741323804) (lf 12684992677) (lf 12684992677)) (node (lf 119310502125765) (lf 16845668388) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110232232) (lf 8560027923010472411158) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1140957193) (lf 864786796906020910) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025317) (lf 7822320299542938452008) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1130533261996294212) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 129757942218856) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988168) (lf 810733698323546128) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105565532897448) (lf 100067638165556) (lf 105565532897448) (lf 105565532897448)) (node (lf 778323) (lf 7969741112153366380552) (lf 778323) (lf 778323)) (node (lf 3195139) (lf 1153029269094957112) (lf 3195139) (lf 3195139))) (node (node (lf 30239724199943) (lf 10469212184) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028284) (lf 1130485978969063432) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 118756785979406) (lf 1925315) (lf 1925315)) (lf 3277113)))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 900818886352863256) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 9395462156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 90169885884436) (lf 15906676901) (lf 15906676901))) (node (node (lf 109960357789828) (lf 1597456) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452239) (lf 8264916051025648255006) (lf 16040452239) (lf 16040452239)) (node (lf 614413) (lf 16846323828) (lf 614413) (lf 614413)) (node (lf 132507057823917) (lf 129753378816036) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626117) (lf 963875879145463872) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 7084369473998944649260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 1130537662727225452) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 7231952429390097743908) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8117414155484147122316) (lf 819747494782369808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 7896107283534492270646) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 8707908112678497615880) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 8707908156658962727000) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 11342749833) (lf 15033171992) (lf 11342749833) (lf 11342749833)) (node (lf 14430052551) (lf 1130512367651176462) (lf 14430052551) (lf 14430052551)) (node (lf 16040927463) (lf 8560036929110215540756) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020038157) (lf 10940022812) (lf 3020038157) (lf 3020038157)) (node (lf 131954281660588) (lf 109961766567966) (lf 131954281660588) (lf 131954281660588)) (node (lf 130856783495310) (lf 1130533259848810532) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194343) (lf 108863999754296) (lf 16175194343) (lf 16175194343))) (node (node (lf 84022336846697872777953286) (lf 1080981565829988419) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 139649520484396) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164807) (lf 8707529810309797806088) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 7969885242734605287460) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 11677319184) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 117660629778496) (lf 12685058221) (lf 12685058221)) (node (lf 1826975) (lf 101164465455116) (lf 1826975) (lf 1826975)) (lf 3490079))) (node (node (node (lf 2617368583) (lf 3309935) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 7895981168451274506268) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 16845553686) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282128667113555558440) (lf 108861718052886) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9961448981879765196806) (lf 900812289283219496) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64325524299813) (lf 7084360464600666636328) (lf 64325524299813) (lf 64325524299813)) (node (lf 16309182611) (lf 1130511270958104632) (lf 16309182611) (lf 16309182611)) (node (lf 17248952559) (lf 127556637229126) (lf 17248952559) (lf 17248952559))) (node (node (lf 31337759301653) (lf 100059182202896) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 116559910174766) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 130851011411976) (lf 48933972287513) (lf 48933972287513)) (node (lf 9408965512754617893054) (lf 7969822193439333613606) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413499013) (lf 13422362640) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 123159664394326) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 8707601870102859120652) (lf 843843) (lf 843843)) (lf 3506477))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 8265006121918684200988) (lf 15906218125) (lf 15906218125)) (node (lf 119310502125705) (lf 16845832248) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960491) (lf 7305658333195195957270) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 11677491246) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 9371846801737359360040) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237781) (lf 1130531063107223622) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852564533) (lf 134156257230956) (lf 7852564533) (lf 7852564533))) (node (node (lf 221195) (lf 1080949679992307728) (lf 221195) (lf 221195)) (node (lf 499755) (lf 8855301945472603127860) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 1153012773199069192) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 8560262128882793775160) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120682653817520134) (lf 810740295393411096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248559295) (lf 1130493675550572552) (lf 17248559295) (lf 17248559295)) (node (lf 8929278100447367282850) (lf 134149948997646) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p30925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fc2b750758c42140483a4fd188263f42001c0570282000c049510f863a43e242bc7ff10ae196a886c6390a5210ea885d0d500b62154049878f90721e3a884c06b01450d2e326806f08950d261a483930695441e01e90a4a0c706ec83150f9837a43e2882c1bd0626086c0ff907f0cc1440e3e7910190d61e5287fc53b089543f6007800b02a143ee0058152a1f318c403181fea1ef06f407e815f062207fc0a087d10f4721743d1424d849a0c2e24480a4860f0c2c1c58306a1eb05f42d283d90e9a3efc0d350f38b6e10fc2a150f18b3616bc2e6482d80f620b2877c5b10ba143b62de86c10eb140361f5900ca1d700f404e8015019505660ac8e2302d63b020acc16902de38a20aac159002e0552874c35d21c5439e87390e91d3a087c76150e98446089474a50e79ab6354c1108d4ea1cb070c02381e4944b0f2c2d3905286a70d841a9835d1449438e5118363170143868708e291d82057c73050e1a1c2388c0b38e16a1c305b40b08e5ca1bf03fc09350dd8e022a1a389c59b0e1b15ac2e646a98e26179c38646a58d52179435250db817e415434d826b21b321fc3eec8630fb9435e25f84b7016a03ba86ac62f0cbd434e1298290a1a318940f650cf89f21662866c0ad018d432e378870a871f1bc4310870a836b0e3c1c485b5036943260718026a18f0ccc19683a0841f0f941f4820ea18b104c31281ed024610c2861c3e30685430607f8152a17f179436650bd8c3a1aa285dc7ff10ad3ff630e8ffca17318c4033865f0eeb1dd442641d3837600d413281d2a16f03fc09650b5815a03ba859c5b70b31429605680ca8e6f1cec3b647338e6617bc39b4fe583063f942cc411b82364292858c1c5215f193c10750ad8afe21c2855c5b10b9a21c62c184b68bab104c2cd8430836716fc0d945d38baa15fc2e947ef90e21fba854c6470ea61cc2853c4130c4210c42cf850d033542962cf819aa01f0fa480750a38e621cbc1a08544833b06040ce50a18b6a173284fc0ad0191135e26b86f8a13b071c12c8026a0fb016c83e509b862607fa84cc78b0eeb1dd440b8438a12f00642ff50958c7a10e62068438a1271034033843a90cb2174432509185920e82847c30906f142360948308a1170134094508983fe421e448878aa10b16c425c508381221f0e3e1908190ea1e3283fc891109941f62068439012241ee40b88730f1541e62398459181541de67682d918b1208e4388822a0eb104c2428043085d41ce2ff873d0dea1662838c5c30ee541be31f867090f30f241f9478390f21e0c41e85c49b6700d401d8db2886b103421a506d8f8241ae4398816a0d306ec0e9495792ce257c09e8956a0cb1cf483250678b621732832c6f30b31418e16c8609006e0752830c60708d2197a3f9c3650f9621cc3f9505f84ae02cc077505d81fe04a2067c5c107da1d72066c0cd001a033a829d0530b89416e39d85b90e561d6a82cc17d07a204dc0d35057879240da82ac3b50d361d0a829c3f720a320fc4208808a09f060c0d942438b661cec3b2812f87c21d72095c12b001e04ba053c1c30082188c17b824303d50296053800b0149413603580a48ef30134215477780121de43bb504b910a20ea3d3c8710f4d41261f5875ea08f185c2145045838a0cd411d820ca08718240e950418a72112a81fc1c50c8a08dc105503d8c2a19c280ac00700024052168c2d1074140ee1648344a0730134096503787560fda3fad0250fe940d6439884ca0670fec05f8a60a06303fc0ab475f8e761d7a3fbc85d0fed40be20981c3009e009a816c61d085140ae814865e90b321cc42c5029a04a213a813c625009e10b2409c8391025409643a87c2a0471bc439a502185aa0dca3e4c35113fd1e0602582ff02590a663c087c8816f061c05b429585320a541d050158c0e197c7ff841e8f6f40543db501f8e76083c325864f0ebd4076327820ca03707141075019820a054280bc0ff02a13eee2ce8fbaa02b221c41d50138242046c01350118dee1cd2807c5bf030603b40da500d8e7616f4365875ca0170714328820ea013135428b50038302400a3cfc85d0f3d401e3788708a00b21d4408482d8ca20832413c887104d1f6e43d87da9057210441647858f0a20aa801c3bd0339400640988390f8d3ffe4088875109d3ff634086a28fd31fa4438887c9ff719043374ff98c2a1c2c2f7866e8cf3178c39846778cee178c33c4ff78f0e22027fac6470e613fce1d98fdc9fe3221443b4fef86fa0c8a7f6c34d07360a8a7f5c1c703920e827f4c8030f5b21ec3d64fe79fb20fca7f2c10703651f9e43d87e69fc7105c20c85989fc3134c2974fdf82161bec2894fdd8d2a1d0a7edc2c904ae0efc1d0418f82f6063a7eccfc710053f5e0ec82c09fab06740cc83c102593f4e148838506453f46310842e9f9f1f04448c8730f95202e44883f30f131e2440548458eea21142f047e390c61f8a3f0c8870fc13f3607f80269f97060c0da4fc989aa144a7e3c87b10f13f160be83cb07ee06a47e1c8011f83221c3db4fbf911e1efe42087be910b221c4424fbd910a221c4004fbb878606727dcc3c90f670ea40bd83f7017620240c887878f0e1eca7dbc7ad10f61e621fdc0c1017a26ca0cdc18103350fe61fd837b07f13ed60bd83a9031d3ece0be85a70796069a7d8c359078e0fe27d7c497096d) (ReplayFast.packedGroup 6 0x71480f484b807a46ba424c069235d210622e91848ce718fc33944bf80b212fa41fc413222920e6033910c906f019c439483587de43a2406c1bb2085068e0be81a2835305f40d441d1837607420ebc1bb03ad073e0dd81ce83ab06ec0ea419182f606420c5c17b031506360bd818c834f05f40d341a582fa0692100c1bd040107e60de81f88877103421d41fd837a07f20fdc1bd03f510f6206843c8f6b20343da47fb90821fea055c84101551ffe420883e8f5321043d4477f8ffe1dfa3c8c7ff0f211df641c877c903b20e440e47d790c61f5a3cec8630f391e4e43d87928ef721ec3bd47fd910e1ff23f5c8870fd520ce42e886c8bc3212c2f04831909217822bec8350af91ff6418857c8ff720dc2be4793906615f21c3c7fd070d1dee3fd838681571e4c05540098ef600223bec77d00111dfe3bf8008a22f186c88b516b830245aa8acc06122b147062ce90a0a1e31594878513d80ce44f21a5c4150695455622f9154841f071410750d18386434226bc73d09ad074e30681d2a1db1cec876509580ce42526d9c0371b65418e11090628ef3104c3bc412f8e7604ba816c4132059411e20990469f7706047dd4109830a042237cc73d0df109860e382608eb31cec3ac475b8e761d6a3aec73b0eb9082e0e2820a8413071410441978302065a0ccc1810331067e0c0819e83db070c0f641eb838607aa0f3c1c303cd07a60e181e8840f0714103442b882610aa218c41308611a2639f86888897105422542d383920b4a270c41909c107960e181e48363060c0d841b7830606da0d7c183035d46fe1db8740885b104c2164429882610a280ec077203946062de9180a2ff19348bf504580ee4112341c1c70d0540fe039903ea0b70f9c82d40cf8e76033a805c07b2015409e2099026a37b18c488951bb838a081c0a680eea3730dd41dc8376a36f08d4826511388d2444a8dac247209907fe31881bd233a07fa8d9c583097946c602184150c4210b28d7c247013946b63688658a35718b48ce910ea35311fc20a8539069540d62bf858309711f2e31787cb206a43528b1c61d22c93f6e1f18fda8807100c8b1515785aa04b23eac7ff0fa921ae3a98732902f086c8ab47cb837a10343e5881703fe10ec186851b02ad0ca619483a08f2b21ac3ca80daa34f03bc15c90b5058202cc8d2c6e5050546463239190a34741fc32e51098086121488451a18c5e1dd2889c03920c23ffc88950f9843643e28cfc21b012e467683f865ea03b07141a0901ca337446c32e51998b221532106c1c5041a082c1948294a227102c3039112905b08cc416518380b2197c8c1918aa3133fa41f850cf881a462285ec27f2179142628490cea32f06f414581fc883f102c20f51958c0a197a8b3c1bd03fd455e0de863122cd1a0e3419156a32708cc19a8376a27306f48ac828b227142663179098a3231d4c397518f81e20242857c077038a0d04857518d8c5e10e22ecc5d90cb920b60e2882ca31700b40b58092a313148421d482d866a20b28c3c0b10b31461630290d4a1771e4485d865ca30742ec3c851818d964122408c811012543fe03c90fe89eb13d42cc44b3896616628bfc41500f2150422550f780c643da339c24b0ce5451612591448d7306f431b828b0cfa07fc43086b88ce71b7433944bf82d20b743f944bb8976162c25f47f384320c4c3f9809690b721ac42d517d807e028a430c7d50ffe218289dc6172275219e04b86ed0faa1c0c3ff8866a2f71d848bcc5b30ba144ee281913a8ff3221c3fc8386a293190c8a45177877e0c228bac5b10b9545ce8b9808ea2db14848b651738f221ffc40f8437881a10da8b6c40d043218f48b68873862244f2417c03f013d158e40b8873105e158a89ac067226a44f28b8c1c51059146601f809c8a2b14542c08518a2bf019c8af516f80ce025c89ad1350fa910be209842ea2db448c21d516b8b3e06628b4c5910b16150a3d0c8730f41459e18881fea2cb104c024842ca2c70bc41bc516185e20ba41d0515fa266448c04b513780b60cce89b8092812f06f404b432d865a0ccc892515d8a361cca0d9c1b32169456e07e8140a1ff190c20a847d21fd40fe14d903ea21b103418e910d227a448e891881ca293185c8a45041882a190423e9040a2b318d421c5157852e09cc0598260a2ab016c89951538b7a1d7a19ec339067a0e828a8c4790ce521d619583310741211e43a88470bc1453e0e2820ca29b190c23c914b8c2e19d284dd137011d18ee0de8059012f18ec84d4095812a000404b514988f219ba8a3c40b0062107a89dc4132275451636e8676a2871eb43dc508184be0e82408d0811021450601884e4a277013489d513f8c8a08dc3738670a27b06f431e81fea08b1914822513b890610ba844c1bd02c60c448448094a1531d4c31e81bd081a42a439985f50a361b3421d82852273207489181fca26f1e4489ac7ff103e4252899c40d0c72147c21d5131853a40fa897c247014944b61f685c1209d44ae42a865e90af215c3ea50f986220b743f990f8a253002c00d86210a0210ba893c631062243e483f911ea24b09f413883a0a24720e43e9512184fe032a88fc6030cbd447632f911ba0d6213288cc27d0326433288bc6a30a9717d438444e58816183c272841e8a9315242c4854aa22b1bc431085fea227139c20f51118aea)) (q (ReplayFast.packedGroup 6 0x46ac426830d1e5a224483584a503fa42546ea828b1e423ca423f8ddb0c9a12ac25881948f2b18c402e8211089a205c18887d311222074426909510f61e5423f91e51e5d21ee098816720c21a141a48f3b0a4628a23cad1e51e611a1632f86610c0a181c36a8f3d1e711a0602e82470422113423d84850d023c847918839212a21ec89a8f2d20d63ca41868647109a21048118f2a8d0318c402e881706221f4c40e90951e7e059c6f192231bb1037606e8dee84fb2134083d06b2129037612382110bb211340838e771cda39bc318827d01ba1134739909520d6213489a91ed061a017c73b86610d9e42a473e427d9cee39b4318805f048e3184631809b0422113423f847b1cea39ec738864d23ca444c1868e1901ba129425584b11b720656340827d0b3240440ca427d8dea1cd20cac1950252049c285830304fa0332340c01d020616640ca80c8820f091c2ec80990136084422686810f2a38dc3428cbd19763d0478c8f2500c2425443d91d9226a207c7a8830d06261f540ab81551eaa07f400e8105020e191c7a1468584221a1478a8f1300c23c9e31784390c0e4472342c21123b21a147908f1f212a44d4835830d109a055c8ef801d0dae4484793468580be08443428157061a3d2c8b3468580be084400e8185020a041c7a5916703fa025c186868502a93d162e08fca8d0b0a2c1088685212a41ac426865f0c0a181c79c8f3b1e7b3cdc8c88f3c8d0b0a1465b8f471e8a191c3424f4b8fa6224440e884d212a3cbc303865e9c6f1e5434082470bb2026404d8211089a121471b8cbd19763d0478c8f251e9201848af909510f6476489a8f55103e3d4418686470faa055c0aa81fd003a04140838f43850a1a1681a85bf0b32032c34282b3224a0fb43664e37848e026404d8211089a38dc7908f110c5e425489a906b061a21340ab801d2242447c7934e378422113471b8f1500c218bc21c906b109a198488f86cf217a3c6a71bd1d9013208442268de3061a38dc0ab4de380be459c6f18891109a198436790bc9c6f017c04d8211089a00748908de3061a0c4c74c909510f641ac4268661223e1b3c7ac8f5721523d6a6f1c05f03fe459c30187d31e86207484a47958d02176404c809b089a11fc23d87949bb73c94318920e8f2b084474e8e9300be1e5479891e5061a055c00e84a3019609fc7a547958c62017c74b91e522260c340ab80ff1c3d1a0612385d90422113490f8de3244a1a046e98795094a3c4a6e9cdd91ba6375c84a860720d6213486a4795a44212947974681889a08446f18099090a376c340816d0f2a37646e98db101fe472c89a479581e602a49138f151c6e018431784392182206c0d08794a44f488474c52259e423c449108dd49bb73cfc78b92211bb5378e7a08f1924423772340d2231bb2374c030915f0c5e425443d91351bca41ac6f0830d0c8e21340ab8841223e008c6f18ddf0d0220fa911c0f312d5488602f80a901e6425489a881b061a44040aa81a101b5487e2ec920988f61f3a71cd21524123c4479291bd1c7148562528ddaa41305b48fcc4a51b61479630381fe9e673ccc7898dd700be18c48b380f3015247928e5c30d02ad46c670f8e9502da3a6a2ecc5d900da472c8d851e99baa129478f51b1a21a46c28e5c2350bb1472608e8108a3231bc48c851458c1e107a2ecc5d923f2451289cc13b087517662ec8dee9cf3140c21745d9814a17648e491e9048e084472c8e991d26485474a45d980de17640518043007a1f3e9048dba8bb3472403791dd0696091c89c40dd9cee39b473c805f05161b540fe87cf1122216c42685d90d6d002600480dca393487c8e591c90ae615c42cd91fb21dd487e12591caa3b7162c2e851d98c6218f47a051cba39601bc885844b0bc6476c021842ca3934724037910b23b145168a284baa43b01b411a80a0a4370ef40cd521987be06ba90bc3e5035d48561889134a27344e474a5213897a484605880c8a41f3c7c71c8f2522263c8a906c2cb0211482e36d866ea413129474b4009a2020022903c58b0b99481611a806d235d39ee73b8e6f1ce239ec736860700be221a331c42d0856188428946618cc6175c33052038b6a06c2900c84d0cb147fe74c8e9b0a4239628fec50d1fa147ee3738676a3f301bc88551f78c7e12ea8fac04323e7185c21651f18b8206da339c673097532d665a8cb70b313fb61f18feca3df16fc0d851ed86220c4c73d51eb894a36ea8f4c06b239a003c89351e79bde03cc6dd51e58f2a1f3a8f1d1df0c0e00e44279005083d478624c84bca3bf181c32e51dd8c92112a8edce9d08ca3a5a8ecce9d08de3a6a8ebd1232279475630e842ca3a700cc3bb51399d3a3a4c75291391d41474607f9126a39f16242c884b8a39b01ac04f51cb9d3a116474c51c99d36115c74c51c787ca47162da8fcaa38716740cc510381ba440c0fe51bba0ce16c48d951b1897646be14e919f8c96082a8c2c59b21dd45b62df83ed1f9544e602f86d52189449e0a9815707ca44562df8fcaa21b1944225510b8c86112a882c0d90eed42a632390a8a147193c85150e980ee46ea86dc47b23610836119820c8d73017c35c50c58c624412844c4612215410e10c9088a03f070c8624fd583023f52443c631233d21ee31a91388fe701643f9487380ce45b2436c21b224d218e1da90da90bb) (ReplayFast.packedGroup 6 0x173a8c7c3ad018204540c545cf8aca173a8acc645041120ae415888ea2af1eb43d251518a0a1aa20f2c04b03c945160988715068d44fe30c81e6a00716748014e7f83ce07942f1800b041535d62ce819c9a931e743de4d459cfe352403380651a89352673f8d7500c6352273fc05700b2016c73f512b80b2117c31e809320f610ea88ec61722a1446e79082db0f3d400601d8f21200213927e6c0711f990a8603982a0a2271824017878d0f164094448880d03aa21ec1d68253070d44162dd904ea20303dc04a43878c62016443d9167058e0f3c14887e3070d2046018816f10221392275c4eb2289205e0398816a19f18c432f50bd8c6241822efc7f90fb209aa0fcc04703d104fe3c587a111221e340de8e3b062203f42ef81f9220a04fa85dc3ff07413cfe3128f3ea1671f0c0ea424580960912612c613184942a62dd8fcaa0471fdc1b2501f8c4a013c6f35011809210aa73cc4771cf13d6e3028f59805a05a48444f578c4a013c2184f5584c20e827a8c03101253d2e36786609e8f00ac02a918e9e8714ec23b910c9e8308f417b81ea9e7f013c2174f3d805618ac07b8f3b8daa14de85d80908a6b14dc29a8598822f045c0ea4f398f1e44aa79bc28b10f53cd680f80c69e6705740494f318a061de2258c62b09613cbe0278e049e5b01348fe4e058462381273ac6171ce912ce25684b2848b091430c8f2b85ea07aa790c2db1e413ca630a866e9e4318440ea4f1f8c6a00ac07b907c8feb0b241a3479f8fea0d9208bc79f022d3c56083878a9e27185c24186749cf7190c23e86749cef01dc702420d84ee08342f181eb03d20b9c137829507420cbc103427784ee0bbc0f24e7588f210b2739c651041539c613783a09cdf01548ac907b011d39b603680a29cb300e416c81d49c77018c18891668afb208c2be4e0f8076114c70781d49c7336c44274e3785920f8c1a34e198c3207a2707d025109e4352706c4d52165382e2c485cc89cf00ec30984e705b20a6640a829903a9139e273841e9c1318fc9054e07a23610ea702c6450c32379e8a7820b03d63f6c0f44de58c4a07aa6f1c62503d1378690284ba9bbf09e40f44ddd82c21ddc29085629bb701ac04e4dd98c6240aa6ebc04103c937563188dd3a0c618248154db980da08d404e4db1a04a075265ec5bf209d1e7e3cf87c498c3010c24380a0984f182432f4c258076107c0ea84e322ad21ee318821d03f91fb63bd87ed064521d602c821d231521ae4f489eb0aa22792150c2a10c96406a40bc2a1233d1f3e013814301dd13fe26f86f7021113d627f84f4827f03f40af813e8eef0194867468585920c02340c64f041517662ab89e88577097c2ff42738c2a44fa06fc50d0861036606f827301b201b48d78433097509ce11a80d8834302bc13040df81b208d406c806d0f2a17649048e9881bb0f7c88a40d981b203742ec80df094a128c6dd8e9f04fe43aa07dc4c913d9037e2438e9681b303646f740db87ce0e8206ccc610d0a03742ec8db91d2611348ec8e99212a41ac426881701b2479c74e8e9712b2181c74f865904fe1b3c43d82c281b311348ec840d212a206440f881b220241ac42680d91d3a113484a906b109a206c880805f23b225643e780db01be0a1414580fb0c0e196436790eb058209fc2038f5a81f73cd479b827f0db20af206dc96b0d02396206cc7d500be06f4035879523ce32f44ac80d901be036c142828b0152309c6128ddf1bc21b646f3840706f20aec1df837704e621d206cc05f037a06840a98155218203ec186820101b21ddc4358dd7007236c2435c4a5006638ea40bcdd31d3a425440f87d523b23a5402f886b102e39c26e9d0951036440440f840d00be06f4035879523ce47a465e821b2442374a435c6070436197c426886b094a01ac3ca8dd29b73121474d4c619bde3a4c2ec86850a9e122c06e91d918c23a7265ec06b0f2a377405480db0342054c86080fb1c7a00cc3bf4cbba06a45d2630c5d9089a318402191e7013a3a6400a9095224241ac74f884d12b131862ec844d18c2153c8ff89e898c71eb47da4c6180d61e548f38e99081a425440c881b2202017c0de8dbb0152036c0d08153218203ec8e98e1e92b3180c36b865890d7017c448906b102e425473946859d261a146f7432b8656055a425c063102d1a16342806f10d6212c8f5487b880e3a9a435c5d908f63a5a3cac03d01391a1674e868504363a52342c5d908f601bc23f844d0d0a212c3ca92151e611e56037884b0f2a3a5c74e805f0c62181c83081ff109a0c3444884a503fa36e41458a291bc237944358de68f2b01bc425805f1d2e1e542528ddc8f2b18c4303911303fe0c3481891f88d0b176423f8e9b0bb2113423d847f01ba256443d806f00be027401f8e9d0c621e5483f868492b301bc8e891b1141521ee43d8e7b0692256478f8f2d1e4a28a630391aa92b347b40b38a0090f7017c037809d001e00f401f815302ae06841868f3323ca38e46ee80f312b11e563188ddb102e39c48898e1881bb092c06e4681827227a20cac27d0cc1037674e80dd048e08442ec844d032a381470380630c62205c18887d3103a07fc22686050c0e383c704907508f638348678e0a832b03742ec81951d2512c621c86d52335065612386810f2a091c78f8607196232bc318805d01360844226865f03fe))) (q (q (ReplayFast.packedGroup 6 0x1e241fb530b87ca0e826efc0471bbd4c261e091aaa60f1a4c3a153059bc607a40208492a6073fcc7fb9258a6030d8c1fc52ff87360a0a97ed1d3151d4bee05f826a8d7b1af435f85fea5f30f040cd52f78b6e12f209fc063027d4bd622791a09e7b11cc79e420d845a083279ac04f1e694b3e2d892ce864f114c19351238c7a448a72cc4591cb1440e02f9102a5531b9460752898c624aa2934c18124d14a1e1d59208a34701649444e7788be4a1a258c4590961383e3098e0e846308c473b446988d2468a793c4531e4d410e02c9042a5e71884214522187ae48828d6c62b23594ace302928aa0db1844836526f80b64aca8f4c5ab24dd472e2d691caa3630ebc8d850bd843642f2890c3bf23d121d623a88749e6f016479b432b820a0caa0bfc049224102ae0bf80aaa1f3057c87c52e3876649b28c8c5ad25c50f4e1e99190a51b0edc0c8514180f24a3288ec643223913ae2359140807300e4275522b876a48aa8d5c59f235539e60268e7884ef08f413b4f4380f23d0a88cc04522314bc61ef91c4a5ab16fc96a40df8c42037a6f1c04f1bc547d624391f4a21b01ec88650d1809e4342977c4db0bfd4bb61fa8fe924d94bae0cd819d015a404a974c121033d4b9e44192e58f12415a971c3d90e99474e1db87ad1f8e063c8e991bea5c3043c96fc3b7031d4b7610190c2a32316a48c852db8b660f9c3ad52d9874e0fc296bc5ad1f8222140d383150e994b561f480ed036d4b4e3b9900ca5a3168c2e25217829a485a967c4bd0b06172a966c5ab0272069a7f7cfc110021eec3f783591fde0fc2965c5b50ece1742825c5c520961d32964c5c107da1d6a963c6c1019d42c603990b0a5834b0425e52c580ea42d2961c0bd03214b0685a8075096d4afe1f08bb6a3e30fb48f852bd870a0f1c1f8830f861e0a32947c041047e4ae2193c0310c0e4224317860721aa00c4427884d200a41ac20f8553251d0c96193838106494aee107904ea52b00bc304908890f7016443d51e5a00a409461240df809a037a8d6c6032359158e03281670ac5120624091f4a347086c8f251238eee448c71d5097827204ec55b506d85c2075272cc0670961339611e830499a3468c0fe4cc7862207fa657c07102b50a66309803b09d60b8414c4cab8076184c83449778036425a4aec6131cb125564aa895d021e25da4aac115022625520a0c7c10f42050221cd06d0871303e203876a980b013c95c4c01995e303c600821b18092ff66558bfd1802084c6024caf99a23392655ccaf043e08646554caf998e08546574ce599ca08746634cd1844a08646684185830a061c94a52b984f648ea7a0c6231e81045e30882e1022d4ade45980bb11cd4ad63e19062a567115421c470f8a021c3a841c6130076420c83452b18b2e163c0c3818301de0a7c25b52af842a024219ac335040d4ab67a081eb05ea144a881c28b0c6e440a955c5ad03514a9e9538c95094e3082954c603043a1972953c6e5194d4a961d48a24a5470edc3a152a19f860fd2739c07b1ce54a7e239860904463cf294ec7dd100d4a6e1fd89809e3f116c78f487388be21ca94cc1650a4244aa94bc63d21ed4a562f485eb004d26b620a84b692f725ec06089ac933b25c4060899ca5271914338529185aa1aa22bdc04b0af54a3e02d843aa51b06140c1853b02a54a2e316865ea50f016c10f9286a5130864943c16f01254a162f686a6a50744f4940c7d3103a10f293fc6d10cb549f640e885ea4f7169c92e515b8a360c3402b815d22b549e6322820aa4ef14e41a35275882a1302939c3cb07e930ae25384a3185549c6317907ca4df04e40d245638a3e158c899501f8ca201ec80f526d81820642935c55b13bd49a62cf80b5015a16641c8819ca4cf05140a58026a4cb13542b385108af70bfc2bd526387ca16ec0a6904ea4c317bc2f1870ea4bf0f940a481ae8b1716442c58546a4bb06a43dbc7b70b89496e4428fc107b248f40d486ab01a213028ccc5b72332130287ac4d50b6e10fc2b390f30a8a1c5409890f4a4b30ecc05d81909b07113c2338d82a4af14d425c44ef89a6154c2774f1b9ade3d3c10e8f1aa4ab01d42a6457b8c4607b224dc57b093613b2929c7610d86493a928cb8506a22e82927c3eb0eb949367de874ca4971d9c2e947d98fb249263f0828ca48f193c104524584a6218a921c4dd021149061ee82bca47f01cc103522984a61a5c060826a90fb48a443e523d87b216b43a7523b8c3e07a28e9c10b23a5463e1d9918f0e021ed4441922aa473167483352378b3a45e291ac3b9081145e63b2917883cf187c0f352338b3a43ba2e7c59b0b9d48c6357874a8fbf0ef4204418b8fbe1e1c0c5522f8fc20a42916c25304d548ae34d8744a453208c2774fa38d523e8a913c7230e521a7634f869d0bfd48961e6874c90570ec438087408a5f20ac297522383b20c02910c6af0e9d487e1648304a42b3f643a0520f8c3a10ba3fdc7fb1101482e7f38740a4130fcc8ffcfd90e8547f63b085d28fd30ec43f48740a3f3082480586c9097547b63258208a3d71ed441251e983b20c0a8f3c4d50a89476622385fea3a71bec182432183e20c823f8c7e30fe147462ce876721dd472e1ec874d1f7e06a28d8c10d031d1fa63f482e4a357048c0cd519f89e616628cdc59d2435464638e874c84db0b5c13645cf8b5e) (ReplayFast.packedGroup 6 0x1b3c7668e951d8a36fc37386df0c1a00d47618ec703ae18ac33e9332a3a72a249c6885d23a63aa29e7c737195131f640082c507260b249a08a89271a21742e08ecd0dbe4c7c1d5871518f94f363ee87bca7972d9c9538acca7931dc476653c787524eea1bfc37f07e11a262cb8688a5ff0efc97f830084bf097c9b2535da6ba15129e2c43f09194f0e06b8316a78316ac7e253bf96ce2b349898bdea77b076c18053bba3124b0a42ec3ed0b8247b442e931ea6674ccc3e053b98e2a43b29cbc6c1272d4ede9838be6a7230eac1a783cd27220fd29dac43f09754ece25d917105454ec68c893af9f7e069a8a2d191228a069a9d6c1c926c54eae9838b0aa03b3fdc94646cb8d9640727ebcfc70f5a063c8df810b0df63f5a9c2c6fb2709485690a83f6a74b4e941fb53a98e7e096c1d0431782fa3f043f083170ff14a9e2d692a6a74f1bec18353a590061eb496153a380d20282544c76d06423b32533ca8914cd4dde9bb8b64a7430fb40688f44a73f1bec8904a4d953e496452650c981d24322987c357261d0a363f587e103e20d5c14653978b7a1d72544ca4d26262a2286dd0db0a214e46546936d90061eb4913c3ab258513fe1db9227031d039e073936c89b30f04165811902120c1427f84d90e114dce1ad930ea627035c1ea9312a6a33fbc5e151f9a47e47e299acdf3247e3aa2987c1f11d51489e7fb91bea35b1f743d848518d9e21447634321961a0d5c5d6428d86420e141464fefa7222fa45c78dfb26e6489c367844d266a1b049c68ec71fde214637286e71d8a3b0c33e862b0d66216c42891ac9fdf4d04876871516ce2eb451f8acd026e3fbc9875335a7222fa45c78dfb26e6489c9a083ab0b820fb4360931f0e2a21749c683f510024cd463e8ea9058a4e5c8e9d34107560fd440183bf23a629e453381f10566296299ad38d266a4d429cecfaf0976038c1305335a71a0fb40c193350e760f041d0934107560fd44018fc704de4e6c181533587da060c39d83c11fd64b1c360931f0b8226b41cd82cb05661b94373939d088212ec07480e3004e4cd40628282a73b0b2c166839b135a1cd421f8faf097617fc07480e30d3e03140134c7d8fd6413c7638c7d1d5204c43fc832305122d2a34fc3bf0d3e0784141539b8df61d029ccc3f71006474c54652498792415c12992491001489e1f383ab0d82489c2de875f0e564e1a9c4c1870b2e12dc25e844301dd4d3e2a98bd8a44f060c2e0931f135a4d3c395872907ce0b2439d83bf1fd60e84913825b2632199c0f0934506024dbc2b782b3107e124c9c4848aa72f2d9c59c8fb915194e563848304a45f094c9179258a727046408f8026a7234dcc154934ea71f1c24183538d975a0d6451f538b9f86068a9c4c4430a314e1e5668bdf147e0f2c9668fc307ed4e168df8a8ca6fb3f0c0d45373a6e64df29c1c3c907962a9a9c0c3f726ff200c7e39306a6fb2f9c1d5930726f7220c3c49379a0ae2d9a9bbc0d715952176857885d00e647c29bac85d00e63d127ebcfd7060d4dce9698be8a6e32f9c59c930315194dbe1cd838d06054db60708026a4eb105c93a536b859a1be29b4c303060a012c0f447a98f5220229b3cb2106b2284280ec3eb263e095c07692d5054a40741515365892e1a229b1c2cb004d37ee6fd8bc2a45f48bc3d54317851a0c5c0d1535187564d429b0c8030f5a4962904c3ab26a648229afc6fb06114c6639493189bf72fa45c786911bf64d3a9aec591096d4d469a083f110061f6c9a8535b8c9a1cd29acd2591519412639d90490b32193437a853f0e690aee1f5873b0e521c8c15d53578092124a9aac19b269a067215dcfeb05760e829a9c3cb078e2ad29a8cb671672094c97d4e19808e38629a0c3c926814d3e9868b38a69b0114065534b833a066c9a4c04521494d1e7f483f8a44f1b042de83e7244e1d7a6fdcdfb17854cb60f88df09bf737ec36c86e5056616f49965341878e2d2a99cc2cd074137ee15986c10b7a37ec373932da65a1d726fdc2b31bf64cb61f38376a54f035c0d44dfb869e1b0437483f9100e1e7440187ad268216f415982a907561cec95384bd0b06165c9969339267a37ea9a2c4210e0e189a99ecb6701ae2b32953c5bd0ebe0acc1df873b254e469c03484431f5e123c99e8490a687179c2f18734a67b0ddc39587230e524cf44bb52a784f24a9c17353418b7a0acc1f6875f209e0cdc1bb533fa5fe0c226fdcdf91bf630e41738def0446129c07c533d884215ba99dc3a11fd6096c2ff49ad882e26b299cd2c314b14cde9509058a66b077c817809d091d4cce42c86b2a6631b043744e7195b228245758a9707924a8498742e7877e0b9c738532f809210c2996c3bf033a066c1749124a65700740ab53299f9e0752993c06923e11a463488bc29bb301b410346919bb21a42992d00d057d376634583ab069e47fc1fc46918ee6376415f932504220a141238233049208f45f38ebb1e0635947538efb10f61a543488fcf03a14c966ec82c2a64702cc1304dd9889a098c80682c104220764119824917ce3aec7818ea71df61a446ec81d0a6430b9c1d0531f8b820fb43af531d8e0621942f0531b8246067a98cc7230bfd4bae2cf92eaa5f71a6c97d5317878e3f9a98ac337209d4c4e2d581a8a6230f2c0d4530f81ae04dc0d1530d8756415443188830706)) (q (ReplayFast.packedGroup 6 0x4cf47014273844e07cc139836917851a262db935c84e74dec58681f3044e2f0c20382b51d7613345b281f1175507ce9bd938303e6285c55382c9038a0ad41df84090ed22b3c1a3864f0ea6082c00d806d0d120c0c13990e68d131cec16483bf03c209bc13d93190d120e82567c077068246bc8a94ac38c9e01cc1054aa7856a13345854a17a7060efc50b8408887310e48cc8aa6887310e49d5937701ae2b3c8cc86af15861c747d64a17a6f64e0c15a81f323da491c8a98768887334e470a82251c2107ce9c1937b077e07cc9cc840905920d1415a87690e520d0c7a2843918022ff20f9c1f326f64e6450b8baca03301a49e1809c942f4e6c5668ea903e2285c04281371aa6397403590191e894f2e3208730a78700340774b4ba7562d2a5b0d28d1f6e03e2553cb4b16c22da455385ab07b20f4c09e93aea7572eac55a8baf0e970f543a5503da07a087c10c8e92a07b35441098d4e95d72bac10d82191ab52bae75882251aa12b6656c8b0b15d62a5c58783cf0e9507ce9c1937b030607cc16483431e8a10e2285c7090bfe142c7f14439877e0b241a282b508121da439d8729074209bc1818b0d207a439a0fac6410e6a179c33841f3a6f6098c16a93ab142e2b645a5808506b6354c75480a5197a07d40f9844d1e8a01ac165809d26f200a40ef80431d2a3af421f861303ae10e475f53aba7324eac5d642ed85da0e829dbd0c905960e829d5c1f11d524e6e1ad8a3ea7334dec5864f45877e01ac7a2809ca72308847494f4583be3d129c2c07300ee37b29c1c22717854dee11382b117854de60358156980330040f086709fdf0f842044fbf801e055a547c06d229d1d2e35792a71f7e48f2113c3ef044d0b1638a86ab0e95089e54782a5044e2a3c162818106ee4f3c7ed4227951e0a947f782270e8e1dbc9e88ecc9fdf2a3c1529379069e089c1fc88031f8e0b547f780a5151e0eac16281810ee60ddc7ed8bcf2756022460d5379951e0a949bc88830f124f441fc537985aa3fbc11380a507561dcc9e88a3f1b1202149d54a8f8756089c54783cd07ee200c7e393b6a63716a49104a8fa6362a3c164836b22420eac9bd939a951f4c6c16a8fef151e091c51f9379044e1dcc6b25379810e2f3a547c227151d4c6e11382c0a46343f46ed42278552089a7f0c5531fc1482609b8322a40305dc174c131209d089e15983ab24020f341fb88011f821d1c58682e905920b143b68227014a48241f293caa41306041df8a3f010a306c89287d70aea36744a2cbcf0abe2f62113cb6707560f341fb88011f821b3c953822715991f5e2cf931a844f28fc2269263010a0eac1e683f710024f4440387d70f3a200c7e38885128a25245ef85a90e9a1d3c31987170d62089c145822901f1480616a8fef014a2c341748a3f010a2f3c9008be923a716dc1f3872b23a548062b98bdf0ab23562174c37705d121768f6885c9faf16b482c4229894e1d0a113c229044e182442292009ce301dc8cc4a898016081a174c2e90e8e2a2251bd1cf0a890ba61bb82d51fde02941d583211aa639c41748085161928ae042808715f12176805923f09750ba60528a17145628245208a3703e221740448d72858b0b143a392090ede329c65482e91fb60b041b582c9079a0efc1d5939885d30b143a392090ede0ba415283210b1f0ddc76642e9858a0f343a392090b1e200444288030ede0b040ec8ea704223f1c1e6826305aa4e14786861103a21f048128891109e0ba4124824704663bec6b28ebb10f618c451f8087256648c432e42e987563b347eb82e8a4130b149c89208a6bf063c8df92fd82164d7a904d2091d9a0acc9e85209858a1d1c3b64fd385660dda7a2c03f060139c60528e711aa629e60428089146d0b165f482c514f24b4a547d38d0ee63b3253cc2a90589299e2e083ed26e91d5e16580ff0601163e1fc83f707520ba64fa835914f10b1613182d5279e163c3b98ca7058208440ec8ea7151e4e0c533834f046609241b5824707f23aec77d8d6510021824318805917d21f843f581d10b7a1f04448906b03fa459c16282e90eae3c3c8878e6b02aa146c21e8ee9096a31f607a8e0285d30fe440093831e120a241d5920927861b4456542c5877e1d743ad86ab0e2a0b141d0912504a237440788290858b0d3c16282e9064638d40ae8a3e94cf0efc766938d16ce0b2489086fb20ae0b244018a6720b64bf2547c58f0ee60b040ec8ea70422098c16a8a8f069e08cc124836b048e0fe475d8efb2682359440086090c6201643f087eb03a21f0444881fd22ce2fa41f685c1019e4b248278fcb0d561c5409880d11fa52a3e3b98ca7279e0efc766938d16ce0b241f283c90742094482b880110061f8497e80cf1e8a1aac06882908b1f0acc2c7485187561d022c7d37927a231f4428837717d20f9c4008fc110061eb47e383770b1e1bec53393d320b646fc54753d38eda1b7c2dc93bf8e561d7a533c8031f8e20047e091bf14cd163e1bb82c9279e0efc2c78ca705ce0c2408593971f6a2a3a2c7c37705920efc3b686df0b1e0b9c184810b0b7a1d7c3958fb514cd163e2c7875f0e564efa428cecd0dbe131c4284c7d98fa0ddc5f4933387ca1704827833723a71b043af4c7d83064f449bc93cf077e098c16a8c7d1d9a474c37283e5074244941379332a7a328fc1b18b0ca667) (ReplayFast.packedGroup 6 0x5042672d40d0f5d0a4e1db8ce4851f0a4c1c1828e99cb1eb47e3818f05ba46fa1d7c3af022a063a5e2d35f1fee4c1a565c04f1bc92aee30a870a956b003c00b809c94ff0edc708928c94f3011c0228300949b2eb45f48a418e3a2f7a134c3a704d128ae672830894231dbc7df80ca93eb0e9c1354863801604a23b7c0150016032a351c7331f151a462d683d9034d0c8601e921c844f0f6495542058cca110424741f3a812403c1138321040a07cc1b5932883e70814190940925a62fa4113940907c60c8410281f30586080c34883ab0ede32a465382c9246229049f78a9f15960f04401869521021f6c78186a327ed1a4655d9231178908161909409044e0f8c16a820506d61a443a38dfb14f202946b293d317860eac9c346918642089c102876d17d22b3465393cf06d650241f182c903e61a441e083a1052e380c07980f51ba243ac6b24691994e4f3c0f9836b28120f8c16485ad07b21a4443189f51f82221495581a7232204c438a834d052a0bc471a815d1aca50540798dd08d230f645928a1107564fbc6b28801282a3f046e880f325550816190940905aa08143a39351055a02949d78a2a840b502415683212812089c1f182c903e62fa4520820527fa2a7a102d40905920f8c5f481f30d220ed41e0818128120f8c1649231228a08144008bab27de505c5fd82949483290454f8abb149a0ed44fd4a418d224514431c3b50f56200492c93ef14fd1a465928b3b07560f2c1fb914510010c86a04822707c60b240f983b906421cec55a8181074209444318b3886430ee4113836928120f8ca1e4227975a3f7411382d506424b5c3488a4126121dcc2ba89451de94ca60f982c2a5af502414281f305aa1dbc16182330492091c11e82111d763bec6b28ea710f6182401793289fbb089c1909409055a0dda4a2c945147d29061908227069e07cc59c8a41157629349a98bc19fd24b62520cbc307a24b6440187ad26b127ee7f493ee93eb0ed451889f514824d849f74227975a0c84203832113f60dbc7ee8769159a2c3451f8137010a089a4fdc2af28110c865e0832113f61dcc7eed00d28110c865e089fb0e8e502416a9351055a0c840528a2b9456354a5e0d40905562f0415781f316722f9c34a86a51d892f069cd8b0c956b502415781f326e127eea1f8bc1156a2aec4fd835928812f06a1f94430ede3b345e0938d17312f060f9936717822f141ac8a4097830f441da92d7100221dc9f78fdd1781510ea2182ad28113f5e1fa8fc31fad510ea1f832128831db4766543fa8120ee41ee943d88120abc3b4543b80de0282a1cc3c707e150de30c8615060d50d621f8a378b6e28daa19c119248550c62fa85ed0e691a8e30d86a2a85f202c3a7542d892e38320fcc3c10fae048c0fc50818e7e4202a15c6ab247950a60a48143004d4ce639e9338a84f01140238306a84b0dac15c54239ab6354410b8d4ea84336f46e38d29043a5062a0dd41b2159507e2de92c1283b160c24c9354a83715040ab4a799bf628ae53c8a2b141150666de8dc71a5236ec6e4802f0c1207542399025109e4a22a0bca31010a2bcaa0ac795007a00540634a119422021456a4f459e8a027aa09c6f10cf21c229dec3c1023e4ef29b3d367164950461d383f6a81f1eeca06c7a702e9476625e84bb092e4762a05c5a90e3a0f4c2a984d3027614ba0fcd40703f20c028a2c5ad07b24512a04c1f3167249145b351459f8222148a254078602188c18254058e2a1532a01c3e50689500603c8156a7ff1264065530b85924c2a9fed30d15754fee040808703fd4fe67e091e8a7ef0c0c1d081cb04a209a23a2c6930e894fd63018e589a93352407c53f3a35a09aa9f8c14d22a54fbe1e683f682a301c40a853ed823a43229f5c3e127b54fa61298266a7cf413c07192669eab05cc0988f55035d4f96034809c82e302140b850cda16a002c86653e3a2fe12da9f0cfd9237d48ae1ef8fcaa1b30ed491590d925f54f7e3268730a7bb46b4133430f8f721ef43bd87e3061d38463da8e1096c302ec5b04f558592454c56183469af3165405a84971ea935ce30d86150dd1359e6b98d67044235e299acaeb1d864cd410e8d52a7b71d8c9cb53d98f560f5c7e092a6a7af2bac6a98ea9043a3b0a567c63f159d455e8ab8178a7ab42d4005909e86430c849cd8af2a7a30ea49d8c10f031d4ebe9e88bc289df043c27753ab87be10229cdd39b17594e660788dbea707192c366537b8b7a1d743ad86c726314dde00a8206a46316b41ec82c9068a454c21cc71502624ec2113cd65246239aa0f9c22703e610e41ee8bc2816f030c05b535f876e4b0a99ecfad0f7510e611381f308720f845e14dd9a19247ba5a5c441097510e61138bc303e60ff421c4ad98d3a4d942ff443983e60f7c1ed82b505620ffc56c8b4b201608248f69247247e081c6ec864500ee10e25a5c1f307b60f7c15a8b4b05622b641ff933ca6bb07c475d532d81ae4cb299ecebb03e22d9a993c3d90b5a4ebc91e41f3a7060a9c0f9515385920d0a7d6c7a702ed3d1603593269c2b0edc9af4e1191061d1269cc5bf1803413c0388fca97fb0efc08f80c5032d2eae04e8795007e065a5b2d0c9035d2c2e3848302959f19043af4aa7887e16dc25b4a17807a027a139c709061107ce0f98273044e2f0c1198369080e081c91f8077035e)))) (q (q (q (ReplayFast.packedGroup 6 0x3bac7798465218907e636085bd03f212f41e0826105665072130c6c10b7a07e425e84bb0dce1b9493a82610ec61d1c196535b8ebe4ce49ad53bd87f2200c7e38850865b45c424c85830782170c888837725f250740ce886104f24e4c03780791616439c7578ec11cc20c4419653639fd64d8c1d04aa395364ef455154499fb20fe2a23c86b087e49ae93589e490d7170c4354b1f968e2c7aa22c5ef0bc61c22585c44308924cca430c1c303922c2a0fcc86104c207e43b186c10b7a1b9c15482b3283f0344a229395283e42c2a22c0d1168e0ddc55e923f0b865054a198ec11d523b0c888821d21ae01a46a9541f8b4e3f12a06c6fb242b0eac90a50b193fa15745604b47a4f6267c1ea83d1168d2c2e2fe85eb16152186430875507d60f14068826103f20f043b186c10b7a170ca0e8151096e402c88890b11de6398493d8eaf063a2ada858d39521624ff41fc5311a73a42c4a088a12a17f132c4c35037a17e068c7e08801206d42fe550943d1fb2504258fcb1f26222a8a858c80110063f047e3943d0b4e06a2430c26103f20f040c087630d8216f43af86e50dce218499c8297288521861e086c10b7a507435c86c10b7a507425b80750c9a112c29c917f01a2218485f855a90c31b043a386cf1dda3bac7308eef0cfa18ac30186b310c242c414d82ad1d5e0ddc4258ec0a1631b0477782b92162507c9d082111d5e37146ac80631e7942fe85f940d282d510e1e081810bea4c8c99c543fa8662a522adcbbd0ab62eda85fc3f91002200c7e08fc7217e50f682a8aa0952b26149868a94a8670d5c55b542fa83649ec1e884cb1399506e265898ea82b132c4c254078d7212b424853bda48a263a9caca330aba2ef2988c3cf24f6263c9228a9aa4bb18dc87b46b9954e4d6c25b45e58b462b1a139c551177909861e091ab0d8216f41f3818107821cec164826104e612f42c19355224a0672196cdf71dde3abc35c8eec84e7126498842618d8216f41f3875f24ba1c8c1e0873b03023fac16483a101660a5c4d682610232009c038807500e63ebc25b83432646160c1968fd484c30b241e0818104ea0dac130832d032d098613085e504e54cce9ce84d884e707a4139525d823e4974988858325f14c4636085bd097949761f383c10e76060416483a103f2002c006829701dd42fe2d39310933f169c1e5925c83f307e48b647d786c60d644cf44d9947a155451c4275860a1bc49ca41f983f2506c3eb93330b7a0fb4360931f07821cec0c08feb09b209d44d690c884eb0f040c082cb02321d5c1d08275032d136626c89ad282913669a184d9217e4322999c7631fa51f5ea0d81f907821cec0c083ed1fd61b0498f85bd05921c8c39493bd07424ea407487d726664e5408c89ad21394e56a0393948faf0f040c081230fae167c13a8fe30612509638385fea8372ff40fc540d86b22c8c98689d0a73b155c2ae8bd683f3403c1e0873b03020fb47f586c1263e1d8c2de939d05920e840fc93bd262a50329dec6c10b7a49d49de540d81c64c8c2fb85e5219250a426c41f985921b0498f8723284a07e2a04cfc728114ff6a0b835916462d3c92289d0a73b16f41f68fcb0b7a0fb49ba86c1263e0f0439d81811fd61d8c07193fd281a506c9ce8f4505721b9c12789ad03ba499c26c90c8a8370f040c08feb28624c8c99c83a10e6a0b2c2f890c8a82f503c4b5540d8782038c2de83ed0e7606047f586c1263e50344d69267282b43241659432a73b0f0439d818107da3fac36085bd087e4e744d693b6a81f4c34509540d81d20f040c08feb28624c8c99c83a10e6a0b2c19585f116c94ff62de83ed27fa413aa04d05513654ff600780e901c61b0498f83c128364d529ded1f123c250a20fcc3c1023e4ef4a03830503f21c229fbc763164e27649e9d24516ad4cae00a932aa17f17ec2f88734941b283450a924512c12c7e5a389cd248a2c7a143c3d502fa0a1a708d2e31fd2504234bc0c10d2e3842837d06f0c7e42fa910c139281e4b327f8d2211fe24c1a9e1d36713d50a1e7e087eb0ff2068c143831ea77f3fc43a150e5a1ca07940cb433986720a5299ec139267948261e892089f8b0eac7e253af8c461c2a9d2c59f03394dc691893710bfd4e8603493c3013d32be9c38cae82a34e1c0a8539b9fd643223f8c3731d99041619d8104864b07c414787f106494e6655a9378a71b010404e5387803a005c077537192ee008407752f7896a122a37bcdf32732354a082c1050dee0b4a43cc3ab06a220ac7ec887885d316fc174458b8b164bda974c59f078603149744bd98e022f629b3c4cd17cd4d861ef8cbca54f0f5c9535241a48210229acc3a5074e2c6a9a9c04921494d463b78a16a0e7193483952098f761fbc904477b84a60eb43bd5209858e0d54904532981a212ea96ec00d003a04b221cc3e304060f642d692dd08720d1296bc3db06da1022969c35f268e46c2955c0671e4d4986360931e8d43187c3505231803e006407751b38b7a17fc98c86c90ebd2f161db8bc49faf0f647eb4bad8afe46ca37cc3cd285d137e26f86f8948329045d647e98e02044c3f4522d87524e9290ec3af1fee20aa8d6c35f231246c2840c03d01913fb616783469fbb1cac8c04fbf87ce4efa7c5c6430bfd3c0e9d082909c2348b48d6926c9bf71bc493087309bcb080c7f64dd18796) (ReplayFast.packedGroup 6 0x29e2e186c1021212ec88880a689bf36b407b8d34814f1d8c15c81df04f21b0408484bb1ce61b9c37280a704e6511ca1d827909be1bdc575945a89bf16f425e8597077e09bc06d837684e73bb4130c4a71b89029e36085bd021212f42cb876305720efc13780db03be078425d8e731eae070c3738499135a1b3c5a5843f0886124c56c935b004e0b341e2875509be1bec0538261242a09ca130cdf71d5e017c130453fa3a644320c2c5a70f6e069a084c1f90ec61b042de86cf05aa034437286e70212061410882b3055a43342aa853f21ae01a40399419049e17bc1b584910a9e2d1c2f2caa1017e21aa29fc6c105660ab49c3807501de00340c385e50a7d17be10885c3049e0d3c2ba94590ab642c42b6c3f90b4e0f2c9be453f80ea03bc0599365030e00342568555270e43342e185bd0e76168421584b30ada111c29f853509b61d7ca2a9371078a156ca0686268bcb12b42e18aa70b4215b625685bd0e7612cc27082cd20ca1bd43af8389025228aa2aad0cd0422170c2de822b047e07742aa84b71f5e435c2c880711eae123c2f2856d0a9a1c9c39093708bcb51642a293328aab07749c3873b0b8601d4077818701664d942aa85a1096617bc22384db26e1155603a80ef01664d940ee84ad154e01d40778187246203442de89ad0b8616847ab939509261d7c2a783c507ce49ec58f90bf074e179482941858ec607e408486e70dca061454a8c2b0eae0aa414d80a501a20b542aa486b818225ba2aac6c10b7a12dc06685c30d9e50842c8857510d615548e990fd08563c923abca950d8216f425b84990b2203bc9ea800b00e210ac6b645558a8a1d5ca2b8afd0aaa2c226b6c5c30aea15146b64c2b8ec607e437286e70212061454a86c10b7a12dc2c880d11e7e30ac1548f25819a170c2ba8d6d0a8a04c4a2a855b21620f2c81b4f1985de4c82615c5bd096e165c15c83bf04de507c06dc73b0592036a54ac6c10b7a12dc24c80d118563c6415480eb0b862a5404e8043007e122c2a7856f23a650bc1bb899f287e4e9c9de4a958b8612442a7856f23a650bc1bb899f21ce2a5278cd38701de0ae49ea800b00d20efc141848f073610c4310908c98573d5c2478069271906163b181f90212170c37386e500ea30aca299171030a3c5c8c0864d22fe112c29c8a27814a0ddc873945b1dd639847578d591d8211cc1888163144d061603a9453095a16f436089ad0e76070c792918104be193422587210bfe078c0c28f189e4b070c03a89ad270e03bc15c8187016607842d09365096617bc22392ee9e3316848244f17a34e35e61df82b898571b042568aa700ea1d8c0fc81090b861b9c37285bd222230ac8b8815506ee35e41df82a9270e469c96081df271a04a48708f1715d6282a78bc1551cba354c6df80f712ad35e61bb86c1154e113439485511d363bac7608e611d5e18241108063198d30ae03a86c10b7a1cec16a82c907ce30ac1df82a920be4e241d04c2b8d8216f41f3875f0e46170c88884ad154e01d439d82b905361ca46bc879508f62ad427085a1096630ac64a4d7981a21b3c435c0cd28421d5c8d594568eaf508c4358d768e53378c9c6849282131b9c37285bd0d8207e43b186cf05aa170c1f680ed01d23f9425b936f0eae0acc06681090e524dd40668d79048e027c02185c30aea51542ad93fd1e233af42528dbe9af3170c2ba821128325134a2b47298d8216f47d7931f135a474c3948d6d8b8615b49f34109819a08442c880e301da0fb40c185bd135a170c0e1822b047e076c86482cb1af20bec08492670aea4ccca2c47578b864dbc36085bd01da0fb44d6873b05724edc3ab842b0852188499f47578e7616f436089ad07da03b415c93b7077e170c9b78faf01d251448fc87569ad3132c4d14d679ada3c446b482170446359a788cd6d044a086c6b34d699ad208747884d6d9ada3c5c109821f1acd3c5e7b082151b0d35b67928f19043235b26bbcf491e2e085c1118d769e2f35ac10e8f169e933d246cc82151ecd1d5e0c1873b07da3fac98f85c30aea0ddc052904f21ce1d5c0ab87270e4217fc300945b1dba3bac7778e591d5d516e505856115f94ede0c183bf1fd609bc0ef93b6a8a3060c39d83ed0572170c8e982c928b644949f3d33328a94dbe36085bd1f5e03a407180ed263e0fb44d6936f28c21ca4a2884310bd64f9c9a154518136517c24847299eae0fb42de8723262a1ca4a3183070c425142a31c0e901c603b402684310bd61f3c82754618916517e2b7945d8a7a413a9b7c6c10b7a3ebc98f82b9077e51747ab883f26de1bc43108708a6df3d5c1df933f01920a0c1bb936ea67f0efc024804d267d20fe0c1873b07da3fac16493150e5220fc181545d8916123c840945b013a077c01f837725fd516e8e9856e9fcb1b0498f83ed03f216f439d8fe4a8b3515c6e24551a73a28f42a88a3aa8af3bac7778eaf1dda356430180591e793f9625681830b861684259944f0dea3f9427054559da212946e254538d8216f48e983e708961ca43af427384e62efa2f7c44b0bde1382435c0f710d551462ff870903860c1aa27c53f096551362ad94170aba15845e55395895a41ca988c07100e6454a8d5d39521620f2c98841f9878246ac0fc48f781ae23daa25c4cb112d5076a17899f287e4ef2196c39326b509867688eaf1d82)) (q (ReplayFast.packedGroup 6 0x9ce1df873b06ee0f9c3af8feb05ce4d1498c425f8d8216f40f184bd0932165c25d876303f2029c39d86e70dca097c084839528a609cc9eb945b15d60e5c066827107d64eca1cbc2b904f22a521cac4bb0016112406484df0bb22baa139c6c10976514c1bb425f89762d2c249843f0886108421180c909be17646fb8eef1ab237147758aeb00aa4a7c6f38e9a83c71d8c35c80a70d8216f406881e30dca1b9c4d68395230203ac12f82a904e646a425b85910b060294513854f090a4e3404e8517268a004437d9319283909ce1ca829b052e0aa436086e504be0394075918107d616f44d686e703c603443b181f90d72029c3678273256213f41cb93d7098635a21cbc0cd0a9e170c39d86cf05aa1bd478c942f2842267c1cb84c3132113f6066854f0e760b5424785011bc6140c210842328420c1c9b1839723724c64a25899f113109ce06884ad0c9a14e4225853908661c542de89ad0a9e1cec066898709fa09cc1d1851527ae289228ac0cd05aa0bbc8dc9421268a0e5c26b8515112d0e5637386e503c6153c068876303f21ae405386c10b7a48c41ca869f12c2435c9ea89951496298c5a393352829298e1f393109497170c37a8376932b16f47d789ad0a9e123c280842109ae2d1c1bb853f266a3afc6a98ec71e3e36fa26bc2c907ce4c6426b91b292c30ae41df85bd0d3e0e542a780d10e7612b403a92c11e2e417c4c381e126ca09cc27a84fd01b61d7c1c983c509ae0c149b8834f0882111c5a38a4b28360ea41fc90531006168c3d6935f13291bd68e9857286f7169c0d4837b07960f5453192c3136d1a7e0348acf21ae11fc9d145158b4e267c2e2896113aa20ec09c88270a65136638284d6872b01cc585434b89b2155c2b08bcc83c7029c36085bd072a460407580e50d3e289c37286e70552097c0f184b70b22160c28880430139078e51385bd0d8226b432681e30dea4e8c1a5801100861c84a1285148deb193451389ad08f64d1428a87050bfe004404e41e38dea4c142f381e2944f049404e469f872a039407591810ec607e405386c10b7a1b3c16a86e70dca0aa414d825f144e12dc2c88583019a1a7c6f18a538a220bfc2874a278b7a1b044d686cf05aa1934529945322fe112c3908a2703c7070c6f185ff0e0e078c28a811d004d294e2498de3019a1a7ea1083971352129c7598ef7042e3a7a1cbc83f01ee508a1cac6b9159e4f9435c81f927aa1b9c9188763014e1b042de873b14a61d7c1c98389072a0e5c1f391f90dca0ae4575869f01a20ddc99a945b092212b44d684930882142456c87050609294e35c81f927aa1b9c9c38763014e1b042de875515861b9415c898715d6294c78b807100ea12448f3945b09b21764042942294a70efc56180d10d8216f439d82e704de294c99c9335280e516a567c00d001603ba2ecc5d912d5294e8e9931102a6454a27ec4fd233d20fe05e80bf14a51ae61f685bd1f961ae405285c30d821d8c05386b9159e03a40768b0b01a24c7c1f685bd0e7635b47d7904f1e7a409c15c83bf107e3c941bb933528b63bac6ac8eef1dba3a6c02d860909613cf682784b7135a170c6bc8f258a7a15ca6bcc5830b22060c288850f024a047417e939a9adb1b042de8723a63e0fb43914acf8b7a26b498f83ed159e19d42f587070c2e1c8c25b85910b06145c09293ec8e4745fc82746b98d8203a407685bd263e0fb405387630d7235b4856809d024a108c93287229adb03a4076843f0e47413c9c6809d2732049416493151af20c0235cc3ed0b7a029c82780e901c61b0498f87630dce1ae424784910a02108421185670a061c8c1bb8157060e0b2c6b64723a62a050c81783068d7310fc25686e707da16f4053904f01d21b0498f87630e461ae49a1837702ae0b34382800f023a0c1c6b6c305077e07a2391c6c1263e193407685bd135a0fb40c187630e760b2439186e505724edc9a28c99877e4cea647cb2725c62a02512ca99144a2bd2615d45320150a361e4828c9497130c5254b0b8b7a47e434083e70ebd2bae7758d5928b208747574ad781be0c0a4c3cc951932323c63c8bf91842180c02c821d1e7921ae30e932e8eaf0b2c184453f957a50cc54c41098a7e45c2079d27d0d65029e0fc86c10b7a042425d916d014e0acc15680cd0eae137c11f824700de03cc23f91a9105e1d7c1c98389060103ce08486c103f212ec373916d014e0acc06682ad0eae137c12380f3047e08d42aa93f727fa474c2a840f39be603cc6df4757a88e4fdc2f7c3ab144a26244b789870ab70f2470844df8bde137a053c1090b861b0425d9111014d09ce06d87550a724d6a053c6c1021212ec3b181f90dca1b9c0538273055239cc1df85bd097a12642cb87570192420413880450092036c2498a950ab6289c8bf875f07260f144354a959bee3bbc7578d770516130c56b47578d82042425d81f90dca1b9c0538273055239cc3ab42738b861b0425d80cd22221b0425d8a9522e2474c2a88272952b1b0425d87578eae1552435d40d06111d5e26594468aab37dc7778dc51d363bac75780f30152085c88140a78ec607e408485c30d8212ec37386e5014e0aa406691110aa91ca6a04883c8bdf03cc07a8d288aab1b0425d855504e6511c37a85ef1616514c8b846f580de010405045ef9616516ca298aeb06ee1bda2aac4430e51) (ReplayFast.packedGroup 6 0x2f3631a884496a741ac21e4b519d2a3aa410a8d52968f00ec0eb4b1f879a16a4926850a96170ef49d249dd8b22160c28745898b12172a261c4cb09862772431c01710c52bae1dc856108110f4609b83d103092b662cd85651f912b0e96f9143034d2ae61d5869523fe504243ec82b0e0221f2551c07324f12a6e1eb81e2952b088c94a4a79805e39da531c3bd2755294e01b906c870f08741c34a4b843a444a3e5c0670f9529262db9256944f16b492d47cf80e21f3a512d111091e15d24c2c3a91309285629d8704941b0f341e483c716a127866c584651b3127561818f2d060126861d98190932b193439c499195424b8c528498797421c745e64985a31206424bdc4df135125de310843092df140418249618b4a169c4cd48e79fee4152459c3cb2599226603b90c0912f06144cc47b78b1a165425e47238b6e1512382c07908951bd632885fe85770aec215425b8bfe096c56c46b98bc6112a2f7c5910b06144a2ecd00f0571165e24c84b88ac30e4c1c483028aab007400780ca89b316342ca84b687370e6c4ef42cd859a13622a5c183261514569c9819a8a170eac9f745078986278227ed4272149125e265926a872f409c21487790c420c1a1cad00706050dee30d854b0d4d0d2e30a861906050ce61fd8a9285970f3490a42bb809e4cfa12fc3b325d907e6028876c83c7169482541098782047c0248196816701442e1876c814f0f049d683050606070c9c940518b7a1b0405980a70b86014408484bb00de027c008812503c5042636085bd016612f424b85970b0616440fc8109056612ec028823f055a1b9c37280a70e762d2c9a2847b08fe097c28793f70df61c1428583ab0671078e0219275097a16442c1825f0a2e15cc383870523b101463b181f901661b0405384bb0b7a12f42c8858322da126493a810904221b3c15d86e50dce0acc15680cd09be014416581e300f630aa165c5c30a9e15cc2f7853b0892226416541e3819a0b540f1945928320e6c4bd40518b7a1b0406684df097a164425d927504221b3c16a85c3001600440ed80511856109ca0c897b073615542b985010a724dac8ec42bb8d8212ec8b6843f05660ab406684df0bb217bc5068aa3136e275409c83d5030902ce08482ad014e1b042e180b3057601a42de809f2742010c2b084fc857702cc08481f905660ab437386e5014e1d8c15d85c30b7a1b0406684b7093216447d780d104221b3c16a837b01de01c4039834b0a9e15cc8e9854d163e1c9c39085ef12ee1c1c0ee941901ee1ae21a5c34b28b10dee2de89ad0b860fb498f80e9209e14548579459072e13f215dc0750166514c08482ad0b7a1b043b181f90e460acc06893f727fa0fe440088031f821eb41bd84cb0a0d02ce08482b30b7a1b044d682ad0dce1b9410880b300d2026c6dc8247057612dc86b849907da413c1ca86f527fa4fda37ac7cf09af132c44d43959d863b147638ea927ea3afa19cc851242a22041e48787116649b447342bb821202cc0fc82b308fe10fc23d80cd0dea5152059c76303f2042405382b3019a16f436089ad055a1b9c37280d1042202cc7d7848f09221404210854f0ace0e5415d923128360ce426b93fc857716f41f6931f209e42bc35c82bb1b96371c6de8dc30ada373235ccd5f1aa2356c6ab8d610adb181472c42bb894e3bf478f8ee0816710fc256844d021207e415980cd055a1b9c0688211014e138c3b186c10b7a1cec36787b7271202cc2a7847709ea0e544b0941b217e02fc2f740b38d821b9408482ad00ea1edc07780b326ca16f49c4923103f210fc25682b3019a26b437380d10422029c39d86cf05aa124c21082bb0a12135c805945927ee17649fe86b90ada08f455080bf28311ede0fc8109095a029c15980cd089a16f436086e70dca0844271873b0d9e060c3db847709ea225c4b0cdcb1b8e36bc6e0862b23c5225e25384a51da91ede08482ad03f20fb42de904f0d824c7c857843f0566033437386e50422516437ac4cb0bb11ae67118d5302d6503a34fc64f215e4aea2b0c3ed263e1456a2e85728a0f26cc971896e8697479c1a544fd8b7a26b439d83ed263e413c6bc93e289ef130c4ef439b8ac225aa028c12503b601421cbc34b028a1c8439383970bd6109c0134397885a00442ff43958b4e49ec4cf83d50b8a2d4c50a93f910750ce61ca85c50b462a9455c833907924a1a1cac83d10861eb43c483f915364b8c52443398d362a72165c02705964722196c5e325090aee28384f7096506962d387b703490a8e1d583cb07ed078e8138a528213078c05386c10b7a12f425d85910b0604240378a2704be09ce23f80a484bf436c28941098d82078c25d85c304be09cc08491810a7215ca084c76303f21ae40f1825f0dce09cc15c83bf0d8212ec084854f0b7a12f424c85c30ae6474c29c83770ebe4f5c1c9839709be29e4064427383f21d8c35c81e304be1b9c2a786c10b7a12f424b85970b06164425d9275014e1cec5a5847708861b9413981c51ce6453c8c0833926321c1c9a282fb0a2d09ce25d8443087e16f425e8499092e165c2c1859124ea09cc15c80cd07d6460415184df07360e341cb93d706ee0aec383934505ea145a139c3bf04e64f5c1ca839709be0324138832d14f10e5e4c289a1254a25c21cac3bf0e760b241f380db22a6449413790c125fd))) (q (q (ReplayFast.packedGroup 6 0x348c688805908ea05bc88f8cd110aa0a2c3c78c4310ea440462d87d31869176e301821118fe12fc79e86290006333402c856d1a0e191c68185db109a2154448878f22ce3cdc1868c3f0fa233f423a816f10ea44046278c2d0fa709e40568f348fa31cec29e87328bb73cf431486030ada341c32390cd1a0515b642b863a897f3cf420d86cf0d4215b46668d0100b2180c3688d030c8e341c443844d08ea3cfc2ed85030a02313c25f8d048adb3cf431284130e7e16541cf858d0b0a070c83986490ada348c3688f008adb3cf4324841b0daa347466b860300b2221c22684751e7e176c73c850118ae12fc690443b98aa12fc68f431588ea468a188c02b01ee024213ac54103db19343974003847e084439e83990e760e741a182410006301c6648ce718ce0164318831119de0c5413a8cdf03da215421d878f19c220dc32681650e7214e467141ed8e7a1cec8ef86cf0d423fd40f68ce8887718c402c884d10aa2244835878f227a10ec09d883684eb3cf43238ceb0b1a070c20985850e7e16541cf862520e6338411f8c070482339c108873d0ada33b413a81d9275d09d6868858d0386104c2c2873f0b2a0e7c312907319c20e441ce857b189a00b494c8ce30a0209d218ac46d08c2337c670864d1e790c4611f8003180e332402c8c670482339c1088391073a443c3e988910f1e21341888315089a11d4236846119c6337c6708e7921a225bc79f4315a56633b42bd8c4d005a3cca188c2410006339c664821118ce443c448884d0c6208fc603827b19d211cc88f41ed8da233aa001c2410422000c18881ed19a631bc02c863b02c61f4c3c7831519ea00c42338092862b08441208cd30c761f4c3c78163062a434416a87f286cb140438443158482334c02c821104f230bc01580f7011907b6001839d07320d0c0f683650d421f446328cd5062a1b445d847d186ca18b418882110c76224442690cd0d42325a1b2c31104221b3c159836508e619821b2c84d10a6215444887f70f1e18ec6328057062a058c1b2883705aa434466541ed80060c441ce8399068608440f687d119ae1b7c66e47d18fa2016423990c483db1f443508a290c0631c40f68cd4945311cc5148059110d28a6632831517611f4636786a10fa220e636b8cd48fa31b3c35081ed0dae31c2350c73f0d4107b602c8097112221343e9878f0c5a058c3f982d508e6221c0499101223e180401481ed04f609e461845db99fa33cc68686491e790c46120823f042230446018bf70c620c442ed87a3182a192460588390a5243f422e8c0c8bb708448878891109a1f444198063062618c411f90c50cb611342ed86070c0a1c7c6048c170a463cfc2808c0c8f471cfc36786d10d42304a188c211047e3cf460484651451000e120839d07320d0c11f82110e7a1cec001831127be3062188c4150e7e165439e839f0b1a161439d81c30622334c6328cdb00ae058c32690731e7a1ce43118ccb0a72336441b8ccf0f461e32188c059062218a43268d1918ea212c0b187d311221e3c426883719f231a422684751e7e34442818501209120de2368f508623016420a873f0e7a1cec0e18f3d0bfe18043118311106e31ac39c853918a531ae6638c7498a71cf42c6873b0b261cc42a3483786221cf439d8c6f1a3233d468b81630e7200c404985390f1a34243d1d00509d50c4639e873b0622346467a873908d614e468443118e7a1cec23a846d19f233cc29c8738800709041ce8399068608fc108873d0e76314c79e8003217e424c77e908d0e723c5c28d831108c211b46784311847e43f460540039a8a1cf439d80030e623062001c311000631aa188c73d0e761cc463a40038622058c0018837109633fa001c73d0e761f443e987a30f1e000c049851b00621ce467c4c6b8e7a1cec7b34c53847e3514120839d07320d0c108873b0c52314c6698c0318ca333466d84610c8e335c635878b20d6457421d4c6b82c611848808093185200b413c8c4b0af6336430284b098a718a411f8d450482084462986471a32306463a8d0708c2212c0b187d311221e3c4268c69a202024c8ca8c35005a349413c857b18b5314e11f8d4504820e741cc834304221cec3298c5306222fdc637873318d611842f186290e7a16342c9851b0a8a10ec40c881d200a21548ca8c730e1214042718c690c0e451a629c629048208fc108858d0b26459c3e887d30f461e3c40e8fc90a3615146298cff18d6302c87b8163189e000c226846d21b633c2629c23f042210ec22690fd08c231bc77e90f71e7e140c62950fd889a08fc1088c1117ee114c87b8c0917ea436e2818f3ea19b180c93f50bf9832341c22a8cf8a127300c6668455199542368368c0d19fa1154679506da0da302422f8cf0a0db11442358c0aa0cb1cf439d93caa0971414384504998b643e4692503788de323273cc6251cf140be302865a9fcb11642328cf09f931cec3994f678e62336a7b0c64d0a821ce27a4c5cd0e6d3cf639f873d0386104c31285fe9e2f18bc3188ccc9dfb33fc67a845518213bde3da935e9d3f0ef40cb4cd18c62334273bd42304460874749428787960e9416383f1050e2002672c10f19ca4ec270cc5b507be413a6f3c213224517762ee87029b1701a404f4d69848235a26bcc02f255d35b613c8de29ad309e470c4c2b8c7a424a547c30d151d) (ReplayFast.packedGroup 6 0x11042484af78c3e189402780030b0a164c95649958c3e000c39d86cd132a35b47ab856b0ed22bda5bac6d71a352bde2538c36932b187c4ca862508261cf40e186bc95db1b5c3698d14932b187c366847709b11b36813861f8d9a187c64b47b785361eda366c4a3190913962728fff20c10a7e366829f0971187e39f861f132928ae030918c9453205c25c4a0f8c7e13624cac27b0d4d25be3208274922331ec10d8c7e90cf016c8c6485380b600b40b4809290732bdc3808ae0906f2ad409647d38e32211a3e8ccd30e2a0e641ce8ce7068a08641898aec8f471cfc39d829d27051dd60258f2a8c77086431d4739901e1bd6835926e8d4316342ca84c08c9f33fc2278cf48c9b33f422c8d088c531f541004619838618640184623a2e249dc88645db8d36283a2b6c73f0e7a105437a40038456000a275c53d097f1cf439d864f0e5d0c5639e873b06291176427866088771cf439d93de866711bc60643158c9a14e43974003847a000a17fcf15231509d639e873b0e5e1cc428d830d0329000e0018241192107b65d08359176d07769288bb6832b475c61540978a7a1cba018c73f0e7a10547c5400398fe000c11f81950062300c604809700be2fcc11f84a517e2011e02382792149025e11f81dd181618c4108873d0e7607b44268891012e459c60c830d1ec107b611f81dd181601e43038631042242f4606853b03da3064443865b089a1e8c8ee8c1483db1cf439d81ec83bb08449554031832a0844018805b1e4e118431781dd04ea19820eec46100b64682018c19518fe000c10881c30062332c02c81dd0c76224442684730c62431413ad11f0d9e1a8467b41dd99e21cf439d8cf906661504326917f0c021ce4226830d03fd00c6108860708da00c4802884f0cc2433c36786a1107100c6108800318fe0bfc22e846d0c0e00c43c78855219e09d2018c211000631fc17f845d08da00c421d81dd19b200e462541dd88da181c39e873b00b207fc41b830d02d212fc627853d132900c6303803108da451c2718211000631fc17f845d0386012c07f827500b20c540ff830d025a0774645873f0b2a0e7c2c68585082a5004839853b1a2109d639e873b199a09d466d445d88da181c1cc839d0e2a18b41a2865f109e213480288910c76333466c807909d600e46678c4b0a7640c217fc46d0c0e00c4108873f0e7a188c22e862d0cbe213c4268855200a22443c791470c76138c38881db03b20bfc3538c4b19aa05a42548093185201548528c3c88bb188c23686070e7e165439e839f0b1a16140e1845d082a17fc83986290cbe213c42a90050f1e451c21d84e305fe1c4222ec46d0c0e1cf466690cf109e40148a384e30e1110ee66d8c5b00b205a441b43338e7e16541cf858d0b0a33e4678827d882a41ca0cacc7f0876065413e85db00060ccc07f8461042211743ba802b0fa2180c3028d0f1a3e15b48d147d180561184867908910aa05bc3c787cb1e8e01c462045db866614342ed47758eea3cf430186051866347c13c832c8eeb084463f843b032a09f4199845d08c242e222ec05b1e7a333c22e802b185209e42bd8cd90c0a2104426906b22aa336c32384b119ad1176667816f08ba422413d86050af63362199c46100b608441998ccf189600b48c5845d0adb1e3c35088551e950cce25f846100b610cc79e8655047e0844248833308c200b42b68c5122c6457c62a8c5b0c06191c72c8c568bb7189439e8708897f05bc0b48c5088bb333c66a816f0c06422213ec43b032a118402d862504221cf413e845d06ca336222ecf3d0c521dd48ca427d832a10ec79e862518fe1cf413e864706ca08441c8839d08ba28ac8688279097e15b42ed81691e3e30722edc461226d15b6015802d183912fe6908f5b18ad1176312804f0a0610c213ec43b032a118479e862918fe084422e84bf1a4a09f48ca44bf8c4a1cf41b2445d88c208448b741958876189411f8c7f00061cf4601819506ca019c79e823f04220e441ce8c170c0a117479f84e30a062fd451582dd21a20acc15884bf10ce306225fc73b0e2a191c29e8c150f462dfc5c98b1f17151176033844d110e306472c86471829065611f8f3d0422303422e915f1832191c60a87a3032910ee79e86290c4a104c11f8c7f04221cfc2ca839f0b1a0e642c2873b073a070c21d8c03181606f48398649068a306460a83130f46306c25f8c0d0ada176c3508bb31222304c301867d219a213c4238717088e2e9a2edcf3d0c5208fc10882b30dca43442bd8c1305aa2fd4866816d2046214a2b6cc1904221cec60b86050dda2ec448a8bb50cb60ab44278b4f0d62211a25fc23f07220e7473c847717ea3cfc2808c1714560b7486882b316e910ee79e856d0876340413d832c887715b463f84bf0c4a104c39f8595073e16341cc8585073a070c83983450876176c13d86a121a21b9416a8cdd1a4e016418987f3218a021c4e845db99aa3c04685805908ea431221dc58d0c4a070c20985850e7e16541cf907307220e7473c84771e7e140451590d104f6335421d8f008adb084463f84bf0c4a104c39f8595073e0e442c683990b0a0e740e185db20e60d142b68e7908ee3cfc2808a2b21a20acc1588b91178e0d445d8456d9e7a19242c686250386104c2c2873f0b2a0e7c83986030c521f442b68c7a8fa3180c79e862919b6)) (q (ReplayFast.packedGroup 6 0x302c812889110b21dec5f9807517e202e40568c89000e000403181d5101a2fdc1d6826322fe30640fb81fb0512177c14290b5057e0534372844b182617cc25187cf009230222efc73b17462e5c3a486b107e6211c40086ef0ff107de1d68007037a07dc18d82c70bbe1f4c35a45df8cfe19f42ef4c8980062ffc10b86310e1a213c8128bf1015a21344489167061a10ec60c910f17ee101c2c685850e761dac39b85cd0a760ddc1598a1097e3000c5ff8bf1006a074c4068c1304c6304637286a48c9f0c540028ca919fe34242ca858d0c9e12f23bdc28b00be3342327c003072216341cc8069236a101c1238c5f209e31ec64d8c7700c6469c36a8609042e0a14668431599aa3242002ccd5192233fc66a8ca9080e00146698cf508e6119418a8c0319960d9432740059952335420387370ef6001418a912f1821001665484070e6e1dec232847308b2001467c8c191a0e0d94686477b8b1a16142e6400599521cec203846508e60d3c00180050df60d946048cb3048e085c57a8b13079a10521b2c73d0c420d92002cca919aa33fc39d84070ed61b94684834f1a06193c0028c168c9f0e641ce82471a1a0ddc644864e800b1bb431881bd00061cec60a8bff17da304c10b867d219a213c4269025108e2244002800712a6249440681d503fa1d241d583f305ae1dec4014d0d80060e441ce824700de45f48474d09880e1b7c6314d03800618243028cc2866711cc1994cff995233fc36f87a28c9f3f943274cff84661edc26c4c11a0f2304422d8cfe8f6f1edc7394cd399a6116466646638b0a164c3314cf588de333a678c00318ed339e27186a899bb1a2c0ea84e325213356654824923f53226884834c990717343b44c758c7a019c9414b5396a61f0204bc73d07321cec1ce83450686190404b4be780061cf41c8839d0c2a2f9c55d4c7386262dda638c03f239931be42790ce98d7178c3974c69a3e2150425d4c6786be22f2287c4d50aca143a0c6c10f0319319682b8fc3254d318e39d876a98b739746a9815d1c45283e5058ae706be2bd24ffca0f13fd315e00790fa91870f342d288c298a7318c41e4c51874a31421b3cfc1110a3ecc1b3922498a30d7c1fa4c4b8b661d62621c76b21dd31061d4889e987f16142c685d0987b0f9c3ae4c2f87b630ba61bc369207530d675c8f0705163802619d32924f530c61d993b0985f0da43fa4c2d8b6e1532614c3d925992dd63c187429297016c841401396ea004c4a54c1b89a6044c43e449b89a6043c24d87fc97cf412c1804b9fa77e48f25a8c4a514af128c6e449ad87920fda314c629103d24be867907f03f51a5e1d98696922f0f2c1d483f691870eac82948bd91663f0c93948b987523392261c4c9098522569d8810f22ad187e82883f48bf701449cb45f786d210222f8c10d02e917a638593090e110c161dc830488333afc6a984611d85105e22a8d5a882b0eac90544139fd2063a182c2c906d20c121b7c2c906d20f6c1a1436782621c542a4429fa07a2d42012c5af0a8900861ef90a88037021c1b34013804224bc009859d117a133444a40138042306c49789ad053e17c42f480250036004c2fd841314ae419c5cf856b0ad20e741c8861f0e121cbc3b58ca51186066c096830306de0da48a79031122e31ec18e8c5e853f2f9c45c859d14ae17dc2f88415082e10642d88599053e13624d6cca91836105c20c88c30b3a30a2497c021125e1674461492fa1de24bc0108c1b185a2e7c20a841309161b6c4d6492f97ce24ba4d6c5b1135930b620a84170b1a32a436f84b6985316c42cc4c1b8302230a5f3c4151852306c5f3844f1911306e20a844f19152f9e5f38c29082e106460d85c70b92166260dc415183530a620a8413190a3b6c7678c8308ae2e7c7684c1b88c6113c76e4be7882a104c76d844f1dd12b8e57192de97670b241df922291cf239c9714ba782164b7a5cfc5c90b8e3f8a5c9c7af104613b244fc3cd07e9008644f8013031200840648413017a2bb46e04b8b894e3b525bfcaf710792dd6265889e95ef0edc3d68fc704524a32576c4a509462952571cff725452b2e37d810b09fd295e39d85b31fc5295680e92a2865f00f49ab4329865e0ca2507c113021a295a4ffcae314aa043c4ff499580da45f2048c05501ea11cc04846d380ae1b4a3e8c89120d644e48b3470d8c121972369c02f02c6087c0494523877a4baa290c5211cbe148c77345218a42147c73446cd8b361732345c03b083d18662c685930a86300c60c8c0b181a0c4c28f8b9e873f0edc7f392a28007000c30f8c05192e187c79e86190c3e3d5c813858d0b0a1c341cf873b0ed22dd4329cbe7099627b21cfc61f204e0e7c329848517f5194e001861f1bc60ad4369868b0b2a16342c2865314521b32329c61f0da63cf4329864709b1194e30f86d31e7a1894209873d03861af432946d38c3e000c6b69027073e11ec2538bf0873f1a2c30f8f3d0006378c2c6858500fe26541cf9027056a199424886490d9b3d24374439f932a01fc001861f15960b5479e90271eae2bdc1cf86d30d9a12443248aec8d9b18fc32086451a4634346758cd702de1fca1cfc9950c3e3d5c57b8003204e1b3479e86250826070c1cf86198c32283a1cfc07f0e7e16541cf858d0b0a12442b690730fa23462366c6cd0caa265403f861f1e7a) (q (ReplayFast.packedGroup 6 0xeb2272c003073a0e441808c5f143e2fec0ae8c46875b000c2728ce1196e34146838c4f075a4aca272cd0300064354427884d204a41ac4338bff180e418c5fa436580060e741c883010e7a1c2c1b284e48877001401d80030e7a0e441ce84a908760c0c79685050e12139630d8c850946325a254c06d046a45f221dcca9000a006c01d83470876454419086550006439c6458c77190a025c707443b8a0640e407f8c5f18fe2fec0b18a38868f32a4002801b068e00ea199cca9000a0ccc01d434786420cd622c8c8a86670c8414e829b0d410c9e021842a86430e7488685390732194450a83472016188c39d82ab055a1daa092c29d201500ee01d800500061cf41c8839d066a001409243158d020d1c10341258666000c1ce839106062e1404b8c76823b00bc02b809280770ccc09281c50036001400183211972338c679843b0ada00ec3c6884f023a45fc63686d3062a303208ec0031972338c11086092516344201dc003197200ec67182210c1240940ea8327023910ee0018cb919c60884304873d19fa383c86a82d5023a213c802868b09c61c44193c61b0946342a190c333024a006c002843b19e2321463f86090e7a163439d85930442400419084e5064e3414254803b0c121cf480290250d16075427182d50e22186c2518d0089cb18246058c171c1e435416a884f200a339c34543218642322a254c84f2516428c68343218442139c80086090c5e383c86a82d5109e2134802906b0d161ddc27184e5064212a2272c4e518bd12a639e8c59183a1c44254861b18a9139607f803f23c910ee67881250666006c0028ca908761b3c3d186d5193510ee0e2856d062a139411086550cc2213c802902517a20c540e2856d0c02000c37286df0c4e1edc1598563181210ec0b785da8ac700ec66e44e599be301c11184e50dca128c67444e58076158c3d18ceb0c5613948ef8ced109e186c8128ce90d3632aa2b1c6cf0f4633ac31586d109ca33a430d8cec8667006c092846f066619543264333862a0cca21dc6210c3633da1d6d02920c5049600d81250666006c32a80050006049412782e192222bf2092cca905c21b94002801b206e0eb421d8663024910ee0218124875b31c41d641258006323463b8c7b188e321409291bc875b317c63d8c7f10da325a1c7c35128710c4e354838f0a210b86654858d0b0a1cec64141258442085c664401b99523244373801b049619da08ecce305b6343a04bc2e118fd006e6488ca90dce001400d8677012e303460386e700061cf41c88399073a08dc08e8c1715763ca418086410c863cb41a2906d0c3104760098c0300062ffc603873f0e7a0e441cc839d0df60b6c181811d183219042ef8b85121217fc30b908c823b1c54189834516ed025e0018bff180e0e441ce91fb17ce08dc1818c171806025c16d906518e6306200dcc9119521b9c00291fb042204746318be707de327c6788003073a0e445f3830318fe00bc16d8f210f8a2e144e487f7003504766488ca9000a47ec11b82110006049465c8471023a330c0018cad00b232c42ca858d0b0a164c4088cb30c2e0eb465a915f12de33121d6c003195a32c41cc839d0bbe00c41a28cc50626243a092cc91195200148fd8237042200bc1d6811d024a177c30a85631a2233bc21d8cda8ac700bc09285df0c2a0e741cc834500060e44181856319c6333c16d831316e1158e001839d07220c0c63f816f0ac60b6c3f9461599da343c66c8d252346421c31d45df87320e748bf834320c9158e66c82db200224146658617006104966468c7f005e04946828ccd08773c843e191a2824b00bc02d8a790f1a1e2c812906b1e4244cc66c896f1a4904760098c91046e32a437380050006165439e83910b1a0e6439d839d0b26185455d8f290e121dac70483010be6190432184e3023a049461b82ab0a8613048648caf191631fc6468ca50ac6317a1d6c3ad191a117c64543ad992232a43739149191a11ac642438786b23f5a170c2db193d0b7600182e11962330c16e8c4885c341dc16d82e118990cd6796862106370c043854315846a48143db428980b235e212ac647193507ee835843483ef2d4c529400785360cd2002cca900061cec18a80050c12180c9548cbe800b001c6548cff000a0c5414481fb18f60c34001825503ee213c426902520d6101c1c3831b19890e1e001873b08761ccc28d8c2b196e0c6e017902103a907de318873b03ee197212ac31519fe0014003828918f631bc1c3831b062a33fc63d8631037a409412a8846870f0014496431b99fe001418a80070512177c0fd4255995233fc6848005062a001c14481fb18f60c6418d834f0e760e1c57f840717720eac1f9880110063f1c1d68b2b054a0acc5ae8bd304aa1ab45f787f8875b1a3c3a143878c62000c32f884d10aa22443c7887b0d6209546608bef005e07544068091075a0e1a2efc73b0e322f52144c003043a088c65641fb800e0c540028ca919fe3424001873b03f6330466b84070c6201648b388910ed62134367870c83f7001c18a80051952000c39d862b051201648b381fb1122213420386d525121dac3728cbe851333fc63d41fb8c56459c448884d0e761c340fbc6cf181d001e009864f062a00146548cff1a120d3c0018c03182a2ffc5f68407037a18c436a8609042e1c3472c884f109a) (ReplayFast.packedGroup 6 0x6e42fe872f120e25441e68893128216a448788a9115a1a3c620839f116a200430588850e9e489433e871b0e2e4c72487c1c5069e20441a4490792a22504489871d163d24163b092c691ef16cc92948d78ad2174a466c31b07021fa245dc2c70fd122d69f083f49027060c40948ad875246249e848a7915a4f4449d48a587960f1c46548a182162b6212fd27310061eb49e888eb0796097a42cc55d0b89204e39d83ed1fd50b861708859114d0b861708813120d21b62b5917490cf2424380893690b3229408a88a09027043445d4811838a006401181c902a6500c0ab43f390fe220c3ee878913ea0e0c1f9463b8786032a2f4ce7728463ac410a8e9c88d30f2c1e688d6868b0f3418dc82b1fb23142170c10f022622d2000c1c5002200640e481c3003e0c3443388110422241417086fb06360d142348303014e0ee40638dbb1b7a027c308844d0002092c15f8dc7050a18c44974001889a184410886cf0cda371c33081ff109e00046d8446992120d16170890510ce00440e1801f01960d1222ec5f3038a17f40e4834306920f9c39743459b760b6c6df431b920a07140e4831b0686430c1ed83e707ca23f4491895118ca234a18dc1c310220714482824f05c208444338019061a21b46dd8dbd1b7e34a430882db005e07543e087c711221e3c89e863b1b86373c820917f1b8a11348d142e1920a2044433830d10b20d141ed83e507c648c41c48211063617a4466850d11ee1134409824b057e1b3c22e82e1091511760e280110046070c7498eb11d56479422e42e18d9e143427185eb002217f400f846900be0b846e380c726121c2a170c1c30c62459c448884d0cba1c3417044699be637dc6fc8df50c6211a2409c1c50386204a47bc5eb002217f400f88f70e16137c98480c691ef004400c809e919b17ac2fe87089027093c33682be8bd317ac2fe904a863717ac2fe81c903860c6a1a2c859120a204410888670bd6071400885fd0392070c00f830d068a0d0c2f480c71b7636f46df870909c6233428285011b5e37046d9861312ba1f043e38891102644f420f8dc3089a45fa466c8670022007c42c85e9018e30840e38c23120a07240e28343074236fc6e288cd1b5e05b445448cd85fa437a3cfc2d920c605b43cf4469a02a11a22f4c5eb0bfa17a242cc01f002224144338dcd018e327c42c8911121e0f9c1f192311bfe25bc47b88cc92df25444698c6511f9243e00f80110032029c64f81c31d463b2464e81c70392243a488c01f002200640538c9f03863a8c7648c9d038e07241f2890f8742064c71882d912112416008801f061a219c408836b019624120bcc1810216064c0bc87a71fd620141e283f0920b17ac2fe870b1b9a22a40e18dbb0c2207146de82110492091c6e393fb1a5121660c088589023238440888670022007c0658887838a070c6dd8dbd042636fa408c867038a00640e1886d184636ec6de8c2111c2085c10a88110586371c6948c610dc621ee52b8dc090db004400f80ca90cf02fc478485987b60ef47f5481187b610062008fea8fef236405d88b08fe722fc05d88f08d871b0c3af4203840640ea064c69b0d2626c200ac015001603223e9d2a1034d1f3e1f491c48f8704e42ab81848f6f1a6c38847a987d21a023d1c13103451e0e51b84bb02621aac9934719877a16746ba871903351dee2df87499f96300427547438e4e1c841a347358aae4b4238cce190c9e4bc2388c3ab23fe0fda377c5a50f0620aa364c43f0e451b1e2d9876507c21d6a35ec3a90826310235ac10b0d631eb496f46ad82f21ea41fa46a19f823eca34ec4d521e51a3e1e6868b874a46b2340c5b5238a004c827467f8f5a3f1c96f8fdf0e81078e1e681e28cc71b2436383468c0f473c87942e18c02181c1708e968c9f02b402280128c9b3f2c1c4819c8c5b01a44174623a68e496208ec15d0239186e70080f51ac5064607c8fb703210ca6325829d0652082206dc73501b61cba009c0131f99148e00985228a2b004c28a40a78026029a30cc0131931096e009825a8c2b004c9c945ff802650a22efc0131bb1177600991d88bb7004c35e459580262d922c9c01326f515b600990c881cf004c073456380264c62275c01325d5139e009869c89cb004c933443b8026404a1d6c0130f9d0d96009909c868f004c2ff40278026009a19ac40d17990cce31880590c12087c017833322ce0cd404983551c72433a19ac6091e710cce3188609043e467218ac05914960a22170c04308f610b216ec6050bba465213ac0f520f909560258e04812f08ac80f403b8c5a40ba00dc63d00ce133497a870c800b095416e803b00360014001839107320e7463d8c7718fe0cd4239846517f6321483a91a90606025c1a28c731949095616e803b003619540028003062a0b841278911000631ec63b8c7f1876182402f8887194a46a46458e5904aa09d218ac00500360b74488865500060c541278afc864316945ba431580d201fc068800500360b74488800307221cec1ce882f06020c5463d8c7718fe311c318906305b240945c38b79109e4654165431580060e741c883010b0a31dc63f819b188e0b645708a7113860ac45b08b1885c3001400d82e105bb0ccc0028399073a0b740368235236e0c5216ec00508760d1c654801b00760c841b2800305ba195427284eb21ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c700805500fe04c403e8211049208dc7658eb9027e186c046407d80fe3bcc18a8ea512023ae403e821508f211c450249019c02015403f807b1dce148430d845f22e50c560058ef31c0235a46e780f11cea15242908966822f38cc18a807100d201d40398e691ac63b9c75c815d005a045c75289011de624cc22f895d20f630aa480c241090647ec7874315925e3a9418a8ef30906409a18acca3125e3a944a88ee712023ae471983151ac600b40b5845f1e2a25766b48dcf00b203dc0474951809e39d2497c2ff207e3ae208bc3151ac608540178617001601c403a8e691dce4a647798483227644a42178e331e16138c0ae80fd022d0bfe0508ef9062a358c10a82ff04923b2c497844d08b611c47738ef3221612d489d853b0a363c1c719925d1cd124be0508ef9062a358c17f82491d9618b410a802f00b2024c3c6878b204a3c8478589511c663cb423c892e92a3028477c82ff04923b2c18a8d63005e016410a862d01261e2c3c6902505b207543068f010dc64524497c1071dcd18b60b781691de644ec71942ff81423be418a8d63042a00bc30b862d12a211e42418ee71de64a6473482ff1c660134497851b032a0c3480b85bb0a861354218492f81423be418a8d63042a00bc4a884791dce120c77992991cd218b417f8e3301fe01646518ca512ba1e2c18880931b9e24bc88c90c102ae0f947f5495d81423be418a8d6312a211e4773862d020d0bfe0508ef9062a358c10a8ef300b20bfa4a8c0a11df20c546b182150c5a185c4d180f722ca373a316c61708b611c47738e7b1de50c56034824b18c1028618a8dcf009202b40bf8f010dae25446b1806912de113423780a11de6091c83a91cd0c5a2574765496f80d2012410b86310c12197442681071dce11ec04f4951862a373c056817f1e021b5c0248217005e11cc944884f204a2034424c26321490c560688ca11092358c02c847301ee4a7c18a4849842e18c4304806900862544773845912de121477988491d96379c6e98e691c6603fc3e5496f8086027a4aecf0b1cd243e47194951808611ec25391d51e0124ee2538dce926f0884752493380e201d4290492f82d60594719864f1cd12466007800b02ad24460208e6c921f0f2c6284909875220044018fc10f5a3ecc0b0818e919f08947ac406380c6233a483c3a518cd025e001809684ab000c12a490180063cba118c003046121b62cd886c8d8700fc6ed43eb87d61b0a47ec3db186d143e2cd850e91e308e44ca48eb88b228aa474c613168d0c3e1e7830e862f0f3c18b437d86fa4af2467c21b198d22fe9958a108bbb16dc2ee42bba05a0aea28ac3c10a29096e2ed825a916f0ed497d42e780060b9a106c0030419187e0018f188b270f9c2c943e189aa159c36441c98c3e17120e3c1c703921cec1f083a0914f02f452a48a587564dfc82b481387564e02385c1c5038636ec6de8dad1b8e372c145821711b5188e45b80bb11d1181e21f860688d315a4833445d879a0f2448042e187fa37ca12fc1c5038e072463c8ebb18f642ea0dcc011004606e412f856502521174170856510ce17ac2fe87091c61117645f81b904be15942f585fd0e12008c0088129120e117445481b904be1594234834f117e22b41e583cd078e2544484872b1225097e0dc825f0e1643c4234460b91520d6448944698bd6004401185fd038604a49c7426587ca4fc212fc1b9117e17ac00880230bfa188c45481b904ca1c542d7825f0d9a06e42d788bf0bd6004401185fd0392070c094870906120e243ad876111e1097e40988bf03720d3c1d4846907ea200c3d6825f114e22d445092de84bf22fc0dc834f1026097c30582f105e62b6212fc8bf075222b42f58011004617f40948709119e241c12f4813917e06e413288a90e2a22944a8881311fa23c2452c34f079a310445688030f5a226c1a7860b24b20efc17882f315b223aa132c1b9117e17ac00880230bfa188c45f81b9114a0f341e583c504ca16bc48484d50a8e243c39d875b0ec223c46518fea921f0f1c1e68469029a2462484c8bf0bd6004401185fd0392070c094870911a60c24478895111fb1d8496448a5869e0ea41fa88b510061bec3d692df02162b64487890708ba4b8445448a18df6228222ec8e711d5099622e81b9117e17ac00880230bfa188c1a783a90392070c132872b11e2204c45283f5116a200c37d87ad174e0c22478c34f077e253447894491fe509961a783ef0ed625441e6860b077e0bc4179826515b224cc55c88ea88bb0d3c45f85f30bfa47f4398870b08ba0bcc47e445d869e1c2c0dc88bf08ba2b6417888fd8c16254222ec1b908ba22fa385c1b9117e17ac00880230bfa188e385812715b2243a22ec3f91002200c44287ad114e464493188d284cb0ea40e188b507ea26141cf88030f5a4b7c08584e9120e3d3413288f0837322a445f81b908ba23f4409862311e20efc96989088c47188c44d48fd90260d7c48483bf11e223f44a69303113523f63b088f7019e23f435583c904a64b8c3d587e11e05117600c802302a622a4488834f06b21174489491191520ea44a088bd11a5243e43382e109fd241e0e481c322ed080e1b582028d6b0b2c28586fb10061ad4183489386062b2c180460b879a182a38dc3c717824962305c3a90392070c45a92fd0d7906e645f83a90be6) (ReplayFast.packedGroup 6 0x91c6b1802f00b2013c77990cf03fe213c4268855204a22443c7880d03aa07f404982d705be0f3c12981650fd9013e02a824700ae001c0268503241e013c780405780aa091c0f54055814a358c239803715f9013e6b180590c6200bc01b80071e5a3c2c30280a10dae186c29b4037800e084401b8ecb005a3a9411182171ac623c475c402d8c4a1dd2003c0551df2001c765804f005a00de10882250442086c6b18ea512223ae2016c0371dce013c0168e6900ca015c0038ecb00aa3be4719807d1e16233c87c8d631d7248142588f0680fb013c01b8ee7000e3b2c04680551df238cc83a85011ac63cfc2308853256a3a92027c0371dce001c765808d00aa3be4719844d090a358c112805b05b100b60038ecb00aa3be402b804f126e00b202bc08d00aa3be430486051d4a01f4785402d806e3b9c0038ecb011a015477c8e33009e3a9483187c70f1e00b478590751ac61184429402d800e3b2c02a8ef91c66013c7529063204a213c01b8ee7005a11648ca404f806e3b9c0038ecb011a015477c8e33119e358c11f9108806f00b40038ecb011a015477c8e331946329423b80371d4a025c79f8eb90a0213ec278821b1e16181487c8e69142a19242598f07186a380402f81fd0daa215a01bc08d08ee00b40038ecb00aa3be471980370c12418c1109025109e013c6b190751e16196c02b8e6921f2057c75c911b0ca208d45474057942a1924339404f800e3b2c02a8ef9009e3ae41738332809f001c7658e3300aa3be483187c70f1e02347a18e6908e61b4a016c0071d96023402a8ef91c66328c31786310c563b9c75c8f0708ee025c7a1910d240a0a747528e690a36358c805906300ae057407e830d0281001e02a8ef9000e18bc3168ee6800f023402a8ef91c66328c65281171d7208cc0518d63000e00b4752804f0c4a09dc04b820d1bbe07a4773807300ee373c13784611c0239a419480f102ba04fa003c08d022e3ae411980a31ac6015477c8609044604748d78f07024a001c23b8ee700b612c2092c0551df2023411980a303d5001e08b8eb9046602340518d63023a46bc78380551df2088c0038dcf22c63c0433e86d10c1238cc01b81bb11be1c344279025108e294c0ea86eb1e160b54310870e823b015477c82231c6600dc039807b04ea3802051c043090a39b2003c1171d7208cc0468e3301463c2c83a8d6305ce074c08e8f471cd238049c280068147045c75c823300aa3be47198a530f821e8409286591ac6010c0514659889a08cc2308ee7105a45c4886915b1cd104967198a53204a213c02a8c271df1045e02a8ef91c66045c75282170cb204946b180590cbe01246e7878d0f3e3c2a3c6c65f0092373c08b8ea500aa3be410b8659024a358c02c831103a7023428080551df2182471980370f1a1e3c8128855101a074c32e82631e021b3c88b479f94a61f1c3c783108cbf045c75280551df2085c32c81251ac61824719865f1e1640ac529465f80aa3be410b8e33006e02343108501085e11dc77380a1011e3802092c1250119196602a8ef905ce358c021824701450b9e02a84731df1045e02a8ef9009e08f408b80a303d711cc6b140a3889a028c03784591dcd045e04680551df2045c10e8d63090a409a08bc04f0c4a08f40f48ca303d60b9c6ef8dcf1e823c2c04680551df238cc08b8d63024b121489741178c0a0164019865f03fe213442a830d11221e3c0fe80931e8e0a140ae8e011cd206ac0a8408d80aa3be47198ca31de602346b18475022e3b9c0928ecb0c5a1964752804f1e82025c7858eb90c0a08748c1465980aa3be408b8ee7024a3b2c3168ef3011a358c23a8e330c12088c32c91831d71196602a8ef9011a358c1118609022e3b9c0928ecb0c5a38cc7798475005a20b403d82331cd246bc73980571e0e0a6c30d8f3a8c5b18c43158eb91e0e01ec23cc233235d049608b8ee700aa3be4779808d1ac611d4719822508f23a941998dd30f3e3ae4315830d024a3c1a23cc0551df23bcc0468d63044a045c77384751c66328c04b8eb90c6221d43c78855223e198478086cf04f61b547fe8f06822f38cc779808d1ac6015477c847500b6045c765822505b34264429411780aa3be43178e331de602346b1816b08ea00b465181171d4a013c7a08f0b0c0a13a48448ddd043a39a475c80770419045e0b58a94811b3bcc0468ea508f23b9c02a8ef90c5e045c3048e3305b218b440e88550cbe196410b8eb9240a19ce36a8f068c5b015477c85d78c5e010c3bb8ddb1cd10b66108824705b111e6779808d1d4a045c02a8ef91c6611e41088235048e3ae46ea8eca88f3010c23d943a85b3374c765411780aa11bc77c408da51e3c04312823f1bbe24ea03ec5011e7d015608b861700fa120c02a8d63090219ca02ace33022e01f47008055011a47dc789413f9cde3c1a046c6171cf5015607a802d00aa08441248241046e3b2c7528eb90c5a0b64046878d027e409473481d521fe175c13acee7011f116c13a407d822e01f46b184810c2e121c339407d9de6045c7008e3300fe00b40b5807d0c3611c40478ee708f2258a497ce0100fe186c238808f1dce44743738f0e811f0154047878b20d642547378eb922623c1a03ece331de605ac01681171c02015403f807d1cd201e403b8ee71d72117c30d909a80fb38cc779816b005a)) (q (ReplayFast.packedGroup 6 0x11f4438407d8b3615c203dc051258d017678d805d1ed208546cf405d8446085c6bd40598912174a02ad0591f863ec2011c3ab260d007e5a88b8a80333ec409b938a8023166c2b585ca8003007c02c8019056a000420283ff002206047f5858526a9004602c8019056a004400f80c700020ffc2028407056e226c12f802303063fac6788c7f1846084c3fb40239136016400c82b50022007c06380010dbe1b9c15b82af0bf217cc2f585fd26e21fcc385400180b2006415a82af113617e42f985eb038a00442fe801f00fa4dc403d800100aa031c011805d0c464cb495b405d984201741fe8886804700040e288c7119222bc01188ca80ab226c02c8019056a000403e85fd0bd617e415785f326e201ec0e283bd00aa48cc04680d726ba232a046c4cb11f101560e281c31be237bc02a821305c101ee15a82b7055e236c462817d11b2094c1da80d7000230e461d88dd062e1eac92c88b1077a01ec7f588e507fa4a9c1878df280fb016400c82b711c2226c02c8019056a0f7c0c182b70022007c03e80c70fe6017203ec3df0306071400883bd1fd616346788c7b209e08546ed8bfa804702ec0f88dbc8033006426b89468033248c0dc859d20ce22a400c808d0aca498c0118923037216740088fd500b2007c03e80cb032604b4159837710c1023649183ab0a9e00644a085b50372167402c85f30bfa146c877900f0ec2117439783f7100a1e9c046904f07120f940cd860b021605d409d8912811b04c4408834f02ea042c03e40199152226c49181b900b217ac00880190bfa007c046809d013e0acc123856b00021c2430580a710ce3b22046c89b0a9e248c0dc859d075601642f580110032008c2fe801f011a2fec04889410aca3f543848d6110ce4be4053834f02f1024600c80230a36054c6a1813911a50236042808711a606e42ce83ab038a070c470892b0cda093c234834f117a250203ec59d0022007c0cd863b238501ee0c083bd038d016602c894c80c704c4a02405d984610044434059899a226a02bc0d71b59015661c8c3b1fd5013e26a85650a8d00de21389dc805b47b49238758801301740548008800f001c76c84a3094a3c046e78f0f04fe3042015c2cf2485001e0038ef9005647d46b140078056358c003804f0d8600ac6b1805500b200b46f08eb8805b01540158d63006e121477985211cd2015c40e8855103e1f54027802d1d4a11347738007042e212c0ca88411d960c3478582f906e901660158d63009e001c02693e480af013c0158d63006e1214779844d00aa175c773404f805a3a940158d6300aa3b9c027884d20d623ac70080a1046a3ae2027c211005a3a943048037089a015486a8ee6805b001c0278037089a0154773862f0056358c2428ef3005a39a43bb881d10aa21044ac8211180a3c02016c02b1ac6001c026806b005a3ae4117809c805b00ac6b18037000e03fc02b8f0b0c0a01ac22680551dce1f2c108821b005a3b2a02bc50d0f0101560158d63090211ec01b8ef88057015477c80571d4a00ac4a88ee68057001c02a8ef900ae3a941228ecb1946013402c8e6904623ae410c80ff22763bcc0b781c3194a117c0318e0100e2193c0098dcf016a00ac880912b0f16146c448913d061a056c0d685091ead018e02b8ea500aa3be46518007009a016473482311d7218f41228ecb043235a46e7802b011d016600380551df244ec77980571d4a0914765816f194604c402c8ee710e63ae412a80730629016602a8ef900ae25447524057805e001c02a8ef922763bcc0268e751dce015c75c8215253218f4734808f1c0201c417f4057800e015477c913b1de6013473a8ee701be3c2c02b8ecb005e08ec8228e6902ca40fc480892e80af18440178a7905b6087c859405580aa3ae402b80370caa01fc003849100b2140c7ab8ea480b3015475c80571dce18bc111802f011e3804039807c80ab01543c78855043a00dc226800701be3c2c30290ce80ab00dc226807f00aa3a9414480a10c35015602c8055000d016610e8631006e11340038ecb06663a940e1807b00b2373c13c857b1e1618148ca8063109a39a4835864f089a01fc30d9095012a3b9c0b784771de501ee3188037089a001c3c78855232a013a02cc059089a0c4202bc07b00ad01f6003804d194601f411282231d960834752407d80ae3b9c31781c5006e11340038ca300fa3c1c325829d235e08ac752802f011e380404680f71b9e193c0d9820f21690236017927080fb015c773807f006e1954248805b000e140c2588f1f0c06373c4358f0080af071401b844d000e328c23b8ef300ae3c1c31586d5012e3a94111802f0e1a21543c780911c020a6c73982331d9605bc36991011cd2193c6e7405780ae08448d7405780ae11e47654057806e11dc7798007194605bc04b829d1d4a402c017830d2236013e06f8f0a806f001c0268f2d1e1600dc02780571ac6409c752802f1e424094427807d241e3c0423986d70cc101f68138ea5009e001c7968f0b006e015c6b1802f1e42409442787c510ca0b6c271850305ba11d4779405780ae12a40034057800e3cc4779846f009e001c7968eb91e16181402680631cd2015c8e68d6280af3bcc0b78a38809f001c765804f1d4a015611e802c809f3b2c02a804f04663ae2027cecb00ae015401b80071e5a3c2c3028ca10c62) (ReplayFast.packedGroup 6 0x2141598b088be70d645d4457b81f205cc068813124050afe2be83ef0a6e0afc2bd85f317c2204c2fcc3cb07922a922f9cbe110260f241e38a65169217761e1850c8afb28f42ee8bbf0afa14dc54582af13d24d7c3d58fc10bf24fac2fe8ac7056a17ca2fed35f0f621f742f58b628bf327a405e83df1c3204c415a80cd0ece0edc877924b0b36153c5eb810f19ca36bc1a79235025517ce58a92a716690c5618a92a68bd7094c45b45df821e2b0a2eec537177e47444f484cd17c1176e1f385d78ec24e5a197c32f019642948f04595a0221de48e1437f87821432000c3c3000102de24c80b685230dfc1484593a61a297a2c6c6a91de1162e4738b328afb2a2c2bdc9e9178a2f8206dd33901b515b61ac93368ac74c3459a45478b3e088229bc53717bd0c5618a87b88a6f132c4f44523a7b24962290c70121b1145691f820700ee4862289cc2f113223f2286c59d1aea066c022822e8a130f046ba859d25f2047c117934b117e480a117c3e5045e02b48e244fba4124162276c3bf03b20b2444944eb8eca4032273c2c906d610e2272c3e70e5610ea26bc54f0b1511e698f84d50b8211e48f844b58e560faa258c3c9245902c60588026887716f421d447587be16ec23a8020836f16ec05381b689532004a0842d98b3e052c05380a305b10916380835104890b763a6874f0e2a1aac16e43998b7613542cf818103623f2c32680a70732461a240c11f01e11176395845d1f7d11e625a854c88eb07fc827445d8956153212fc89d0996097a21dc75b0ebe1b043b9441189ba051408c920c881f0fa407381ae85d30f94174437d87ca32f2191c37d06451036051916a881707bc9244401877a0f7c0e3425f84be25221fecfc70f5a4b7c45091be809f16bc02743ad814e480a1a3c0050b3107a61e18fbb0186066c06281e884bf097c49684c711390cce7f39054859f1d1c18682ce86531ccc003431b885610a400586b8862f15f4276431180860be6037809e85bf16741e18fbb03fe066a16cc42324c90b3e399871d000d097e44e825f0ad60b6416f8939059e0f342b4854f08161044206840f128622ac46085a90636167448592f9021613b441087fd190e11dc64042df92a623042ce917b06210b662b5854f12720b64455425f84be235412f8317059e227417c922706521ed444182df258e254a194c3ef099a4c3491387ad1006415c194876112060aa447a43298ed623ec36588ee85f30be44554305887e1c8c3448a3709b6137436d92f7024a109407842f985f20b3c12f83170b521044207817b0ffa1eac91342f992860b3c1e683050652062449c82f905b10ca612f8316860b0b3c12f8305062f23548e088c0860b0f343d9868f060a0d3c1b188e311e6242c0ec86b4860b0f341d586bd114222d2167c2cf11390b662058411021e2e4c97042cf859e249418282d922f10c3e8f593b0860b1b1c38a87650b66097c38985d30a9e15a418b8131225a23441878304862f1044206830f060a24c42988829062b1eb49af430f9dee2092182c40b082213b408788aa859f2494182830f059e174c3b38311899a253a167c56912a606240bd8943115616a4167430f861e16d43898938861f097c46a430584be23540e288c0859f104420787fd0f564b84460425f84be0b3a17fc0d10352472c3df8715111e50ac16ec43f22d22a9a12fc2ff04be16b44a9425f91560bfc16e825f02fa104420783b70ffa1e4c3d5880110ee1ee496f93b123621d0482c810b0df60c14187813902be49cc48e8ad9123d0c3e34881a70796249a182c10b061e1a44486830512350c3e205840d02c205747688edd08f6356217fc8ab02fa1044207876105fe0edc18783cb06221ff43c987ab10021ee496f927302be069a188c3cb04be16ac1888939062a0d644a1891509aa1cac8794315876e22d41fa839f0df6200c3d692df02162b64349893e86234b8445687ad06b2250c401891520ae3f7447f430f8eca249217fc5b304be23042ce85cc85f30eac90a83f709d2200c35888c085cf07ac289862124c90b86553875321e50b7e1d59307129d0b7612f906705b3167446042d78d264a8a167c25f0ba50a7621f878284bf22ac2b4829d128616ac0be825e853b15a414e85ab12850a76414854f1286104420681390a5909f61dc909084ef167c051851684eb20d4507425f881e10443c9425b8aba20ac43e88810aee1ffc42c42559d7a3b0c2298ebe848b0eac98b8850847708ec1aa8359170108ee51183511465007e00f887a84632f645c7422f8b6a056c827422b976e4afc9ed4225975a174210cc2191b0a08547914219842608646b54127804e049c09680c3274908861e1819c843f019c3149094841f388c106c20d041e27cc08a8a34841f04340898a82841b29c450f810f17050006000877a83ff000432741fd8002198a0f5c0010e8507a600087a883a7000434041c780021d220e2c0010e31004e0008012838700042914031800200c20dcc0010a2906b6000825a8327000430a4179800209f20adc0010bfd050600085de827f00042ee41258002176a08ec0010b29045e000859281e300042b640e78002039a06fc0010ac5031e00084ea8153000427340a780021392051c0010875028600083ac812f00041a340278002009a04ac57f209d02462e990ef08fe40d2046c5b121de))) (q (q (ReplayFast.packedGroup 6 0x1cec2dc84d50b3e166497484cb07864c2408d819b044218940938449029e19642a7839b23ce43cc08287552249012e265861b018e012c05b81d70cbe192a0ebc9e5139218b44b5404b8096170c05b85410aea113488884cb0c36031c2dc851b0ee6266473586251dd2019421b8819204a086439081d703d607f47d741d785aa098c30081e11d4e075c474802f1db612146b242198b86031c2dc873b030210ec2a683c50b02164493d80d1149102de025912d018d012e025853d0996186c09880c7016e170c331843a82a31dcc31240b7818e012c29e85c307da10ea025c15101fe132c30d80c70ce6113421f85410d82474c02584bb00e2405a025c26307da1b2c05b8a67023e00fc025804d06e608ec7af8f231ee63de46c28219129519ce0a884cb0c36031c26191d30ef21a043908727035a02a435890170ce63bd2358c0ff07da02dc96385fb00961aa437386268d031b0498f90ed202e19ce028801682a3132c30d8131018e170c3308151087e0a2c3b985410a7a10ec9648663878a225a2a0c5c30996186c3b98ef482a3198406381510a82130c145c6c1215905462e185750cc21604265861b0262031c2dc91810876150c26183c507da0f9c360818502a2402c77789891bee0a2c75746618786066a22ed1cf0a99053e0a7845c8cb308ec1b98ec10ace130a22ec5b908b902de05b811c8c4b416c32c823b8c4a08ec5cd460b8c162b02312c23b0c49197e8e986c10b8601442fd8ef505660f148888c330a7d196e003853d1cd5196682d87f08c9f474c1b9464b80a2474c7e98ecc8c4b28b41af8b768bff205c1a6444597021c045de436786ae257a122c993131a09144c540c7888a0d9c06384cb0736151c90b896126121714421878913b226644b5890f1391151e1cd86250a0d11161b384cb24d6170c3b6854686cf192c2b392e90b3e132c1e185ff12c24c2408d819b024e11144ec899912d627241e58c5110020d9c4f745ff8bfe192e06384cb0302170c30d8649279e27bc3108fdb0cb1188632492170c3625842e28999107622144f78fc10c9e1c5421f8691247a04c431046498c3627bc312c5a50b8a210c3c489d912d63ec44e84481939220ac4f241a593ca1c044e440c7834a01d41e180c70996186c2e1876d0902151e2ba8ef4890310fc0d2c1a50c49078e4b085c510763f044cc899f044e276a0d2c54f090203442e184cb0aea13542a381e3034a1c5461641e393de078c4ec4629a39627ba240c4810c4b132c1e186250c5201c4063462989aa1c8a312c5c30eda3bd430dc64b13c9120606884cb0a9e159c24081a50c52096c30d85b70c4a2762314c0d10a9e132c24081a5018a030c22685c30eda0f0c28d865b033619242c0857f2809069626581310c520692324c64f01ce192232dc1ff03263ba4735806900e6359475d863d1856410c40f8ecd0f220bd41448ea689030f0c240819684b725b44f389cb0226096a240c5670902153c265810b04b619664e486ef13c9096e4b689e704b6272a240c3c3032e132c2a780d1044216042bf84810c921c542a68131034b06944cc464992c2171441d864913de0f640f1898e89030464240434d85920d32327c9ef03c62a6c4db464b8aba25aa324cfc1110a06a43a6899a8c330b24396861885774bcc15d42ed80060bb2314c0c30c5118b6089825a8c53031405346258e4615342a7871503c50e3e1d2838e8b27030c2c94623948a15745ee46218d56466230dc3c30b021374110819b018a04b230acfb1169d17fe1e1811b25d203c42ff40e78b760fa47e5904f028a039a18fc1f1063d182e3808ab28c0b1c0451d460386aa22ea2ffd2e907310d962088bfd028202de078814b014e0d9405b4017802e002c09645fd82ba39122f0c03f106d15462a88bde8b270314013457d810a0d840bb4563a1be388a147c1f1051d14de8a684ba8a132e343808bd6864715fc9a542918646068c38a87bd1f82312c3f188010d560a42191c3cb06b204dc0d187bd0f763f043f187ef10020c8a00cc3cb00310fde0528d6684bf097c51e42bf8b5a0f2c40983ab0e2248541fb86990d1a20044429225247a18cc37685e084bf27a42be825f0a6e0afc2848563201e0a142c986cf261a0f341d583f7100222144768a9d247a464438892150cfa18cc37686990bc31adc42d85e08b270f341d589e907ee200c7e39307261a2cc2284c3ab11ee14245f0937f0bfa0fda284c8f713d22f842ff8509178a164a2ffc3ab260e220c3c483f906be2e322fcc157117e03fc8e1457b8e0621942bd42d18e7a0b4212fc57d04be14dc15f85f9055217fc1e683cb159117fe1d583f710063f1c4008885260e1c4490a893d17c62b143468699247a46441c386330dda1c7c419857a8bf317e42fec3cb158d17e61d583f710063f1c47b930717c1097e80782be83d316740f4400984be00222f9c25f0efd178612f88308b1f097c423457b84be1782285c25f10890fc612f877c857f14dc2be82bf07e227a49868b3287e315ec2c785f913d20eac913850b0f5a1d849cb880307ce17cc1f8458f8af6163c4f4428d87e20a34400458f920a142e91387ad1006142c5f2457b96c615ec4f4858f17ca3194563458f87de1d849cb83e7056617cc2c7457b96c627a45459057100a1e9c403879d0b3a0f0c8e08fbb0336153c05c810b0af6) (ReplayFast.packedGroup 6 0x95612a84cb12c109562e284cb04a9117615780c888a70f3456943b5a0aa2c721cdc3a90736242493987ab02ce1a821cdcfb5075224240b6927286430ddc29f8ecc84b7096c2648bea8633132456842dd907a1eb44c842a186f23b3414eca0f06c2438a136d1b125c62c7212dc5a70b8a0a74261412591ce132459e411da5c603049f94109876a1a6c97180c10f561ec453f87f90fba09b2064c4530992132c28882630212130c4b480c9137a1a9428385b7087e239c1da825310ee22044bf8fc10ffe0ef408e899707be48ac20089e32696413c9318c930aba42b45d882a11dda0f3c759853d0ff20c6400341098a22132c229810912b6239c82a85b727d625d44408fc713821ffc22e85a51312216420089e48213144413184cb08a6170c16e85b727d6141426d88e710ee220421f89831f821ffc1de811d13360f7c915840104b64d2c93181e328861604856833f02123fd4092803d0a86199c51242dd8a22132c1eb85a5076a415434d8877064222142a782dd073504762d383d50352069c2e280d10239144626585108a831d8c82d429d8b4a1d1c87a829c8a23012c4d94507a0aa26c212ac39b04aa186a282d055136913de4d988e713010bfe5a191b114d1018e21f8062823b04c42a7943480570534015811c853b153c31190b1053a0f6417f4063910a3f042db8a270d2246442c8806285cf057c629428b89aa474c36085b7087e4ed41458faf05cd136e2658506896b0d7c46642fb80ca12d2176c2fb05d909d61f7827484fb0f6c13e42cf8a360b3a23dc55318350c4623d831086a301a43ca420387c6080a143c351050d0fce1d383f289af0f2c3e944b58c7a1f42240cc69263d11e61e483cd07962ab2229c4cb084a012c4df8453136511861e483cd138111762d388890f7220f48c8923d0d22089c2e287150d5604c406884d685cf10fc2db83e10ace01c480b82e70a8503f69728842801303f4004445387921eda21bc3c910262b42211c3591645106606089aa882f0f24a084367821e2dea1a0c0a7209d0cfe1e0811f032d0b4e0a6872b08f109564f790f51331012e02582b504a9084e91f821285a30f6c2fb4255899603ea109d21726ee084a10fc73f2859086e2fe8e86840f081c2a440d587b60b42069c0d501a60fc210cc5e70cf1084e90b8a89036d081e26d8730828f13540fc8147013d07e6021803f0a21051e035806f23cd00ae0a3802a83ef019c0fb41e38b6e413c0a280f0839f073c10d9390839f3a741098eb082b3056469d8d5302da35620a8d00b247e47b410392471ce102ce9c38acf025902a60a282d28097012c21240618916010c248404b899602a402580611952329c7ed82a5068102a62e1876d0096170c028877280c302cc03080a90a9e132c0a881cf0ace1924310926301a2078a0e7c4cb0152012c03080b302a2153c1df85c30aea151c164926312c217144218789039e07641b583010a0a0c0a0e7c3f913520d8c4b54151a3a60acc1a040b38b86012c0fc80a9809601842e19071098611342b391111dd2054440c902505820b54131821103b23a9c0e88cab0c123b6c2418efa80c3132c02585c3279e073c03080b31dea0e6c12a844d194e135421f86c91dd242bc75d90951032207c8128791043e0d043968725067e1864054821886830ddc76687d706ce26a212ac4cb01663bd41cd869d039d02ce02580b300c108660f08667268901860e784d50996012c28d85c30ee6130c226843f21e608643648ee900c242bc40c881f1d7640943c882c1043f0b54131821103b23a9c47481d105123b6c3048d6523ea3bea0e7c4cb0c363bd40e780b30095073e265861b1dea012c28d85c309861dc4226843f043e3b743a98eef0c6a073a10fc0070996186c261844d0096146c21f8edd0c72073e21a8819204a0b0416a82630422076474d88e903a2073c7688601005210c2082c0a72485014e2dc84b48097012c08280530682159c265821f082e09544c790f513b509562e181050682014c2b3804b0996087c20b84d50d921db42db843f0a861c5412a86c509760344314899884ab3ba422690af1d7609541868337226a20d4766421f8ace1354364843f029a10641b9823b043e003421193c509163af484086e116a1109626589d88833498c12ac37304763b32029c6a900a63c3426581a480a704142e1876d23a6095426580530a9e49ac20bc6c1154e126421f84bb0d1201c415480ee84ab04142e1876d0d821cdc02585a1030645b41f6931f01c61c8439381ad289e09541a0c4cb09ed09562db8667209e14f405384250915091682b882b1689087e21f85b7060a029c0a7c0e30b2d0416082907109aa170c312814f0986159c10cc43f1dd2113418690f30d920d0475d863d043e44d414282110581018621b9095086a018475d86351c060a8478441fd83fa0864229841684333b7c2368d5683fb3b3c76984611aa9041602585c30256041426580b70ee238d20ebc6a91e19054628d8435086e18e4032865a829f0dcc11d93c8824f10640218254820b170c0a840c78b6e117205bc95512fa259408689c480a7014c2d385c5107a3f1c2404053848a263a025c0b70d9e031c025859f25d21d1c1e1851b0d82474c984811b0336189411d8373024e3b1c02984491d7e18d421e881b10b61acc33e86e51d8902de063804b0302)) (q (ReplayFast.packedGroup 6 0x4541b385f1821a044c53e45d78afe0672283c907158109b6808826c86970ee41a542ff87660bfa092c5a9024910de9ce843680570f940154497892e2512146c3cb05190d762838b4084d30d74134428d87b20f545ac40c981920a322e2d0332535170e80789be8b730f241e68a6c87a70f4c7de838e8a232a4c38e8a7a882f105c94e85108b6f403c55045a7a61a2cba2d2d00726d1168e3d98b2e8adb15b451e45a187664fcc4d045978766339222ec45d12ad162e22d8f9488db11b4768452f9f563e642948e8e82c7058c297456d8a361ccc0038341868229122aec06d0139151603093e4840f081c2a245578326065a09ec13d14010b461dc82d08aa31b0425d454791ce2c9a29fc0ad004d086ea228f2882d32d8c399800716da1c745a74163843605a40b18e1c8a5f35346c4815f1a81014e38e89d08097012c0294511874e4fa2283c04b143114163b686a289f70f343d94215842a35c47a9821d1e39088e27b89e080e739cc10580730975033e36c86e5019d085610a8217044635f210acf6b042a368227bc46308de11c46c644db84920de2267ceed1aba05ac71644c99c52385c0b28d3a893f0134216407980f2054a127d0d1049d073654f81cd155d0e161c28bde893703fc845426da05a09b221bd34f0aa10d2e1b482c9069619c4949864111f910961d9922887d72da45d781f1161d0ebe5f487331482001a1c2c559179d07360e68a96836f12640db41c1876e1c041d78ff70e8906fe0df81c10ff10d5e2b5906686831c745164319887e42b423442298452127c3fd42e188d215a42c0858305c2174a12dc5bb068106160c2825b056a096c51f8185055e474450989f701422862084c2530211096e0c283190552096a190c32106ae1f22190ca0106ba286a12dc25b14650a361db867e84b728fc0c28319051a0acc50c832104b627f450583c30a1a0ddc516885d261d0c8619088a3057d0c86632896a851b0acc1c28a19075625ac19080d7079629141468a0a87a30d5c516428d8bae43b41f38715145a0d5c1464385948a24144fe40df81be4b6a190c76114890c66a0b8a3284bb0e3412e9354862f4a9c9e685ea85ff03049ee92e285bb202c91242a1897a12ec24c8443032509d606f875e84db3d5c141425b946627dc258896a822b27c451781151439091613a8a3283b31aa477f4185948613344b5415b8786071a092c3d30276096a08ec88b0f0a3f8207ec35f0be103ee252849f062d01463d580510f5d02861db869b04a6047203dc2c706310146411817b0935012e07d83ef0142170c028804b0ee64c92025c05101f60284092804b04be155c2d185c510861e2441e8fc700f60ed41af83f880a303ec05081250096014412f85570b46171442187890d9603f482b815a81fb1b2c025825f0aae168c2e288430f1220f47e3807b01fa1854122800116bd049607d80a10542168c2ab85c5107620f47e08fc7116650f42ab85a30b8a20ec7e088b307de170c0928773201a10dc555415b96d6133c4df41258aae168c2e288430f124c0441d8fc111660acc54c405180a203ec050804b030a049454585a30aae171441e88431f8e1e240ec900f02b5076620b8a60824b06141f6858b0e6a20f43d681250bf609b20c2c1851516168c2ab85c5107620f47e08fc7116610920c2c18503b20b7439a41d9830a239c54e415ba0aa2972028c04b014203ec02882a10b46155c2e2883b107a210c7e0878911660bfc1df8fb109920fbc2e18773201a415c55483eb169a056c16481d885ff168c2ab85c5107a210c3c4883b1f8222cc3d684c907a21b2c17f83c918a22e42028c25f0b46155c2e2883b1f8222cc1f7838500f617ec02883e705660c821c2c5a30aae171441d8fc1116620f43d684db0d960e1226dc5a30aae1714421878909b629ac1e48c5114e9136e2d185570b8a20f43d691b101fa2d12265c3690d0903ee26580fa898725f497189ae88bb04ec09c898c884b41545234319879e0c6212cc3771cb907667e387ad1c29056e0ec873b077e152c12c83e70592060c9d481e103be037c0ad931f0bfe47c21f5c4c914d103ee4ec80a127d603ea1e8ca4f23622ac21c2ca5123622aca050c4cb014227ba07ec5a30aae03f42e240a18996028402589e90aae230a171c3cd07560fd2134c3a5039a09a41c282e2873742dc7f6812c863f1b9400f400187ca000212ad04f07ca2732050c4250142095218cc35b063d095626589ee8143028412a42e7894e34ba12dc71d0a5d028626580a080ef30bc47e807702a50286025825f0b4a155c2e287290992097c2d285570b8a20ec44283d304b60ad45d889970b7e403c1ed922b0802413c07189e3014211ec5fe89c684ab095415085570b4a171441e8fc709962bdc82a897284ab0ad415084c9099609544bf42a18096097a12dc3d90f8509565bf873483930f2c2b641858752169c1e5839b0b8a07241738184819313443fe404b8192403c0258053899625aa025c4cb1332132c12a80c9099227b42d385b90096014c1f589d10e2a0f4427d861b13924c2427b425584aa0a8412d83188543132c12a883d1f8e012c264850684ab0954150883d1f8e012ca1e42a190861e2441d88851f8203242d3905908ba132c4f78691044e48f48c889d10262034435587151bca170c3b6842505420eac71b834f113d) (ReplayFast.packedGroup 6 0x17fc314851b00ca1d1c272862104621aa41b986cf258e1b047c38195089a10fc7bd86e51f0a19f431a80f3086906562ba84971f0101962ff8149002618840d486290eda08c4354858b06e60de4186814d1d2201942ba849706b9019610886cf0a36113421f866d1f363ea403281950c5e177c7b7822d1eb90d763b682311f4505261d3814906b90e9e2ff8bc511ce194c1ae82b50cb50d762ff8629201e498c1d386d10e420d7439c8719076e0f241ac93ba874f0e9c388458d856629821d3d263201e023c0c387430d150cce1d383328b171db4340457f8752104e20989ac88db1cf4931873722da0fb40f1900f0e5211b40f992e90e32180c39842e586d62eca004c3b705ca16b400445219d1e368c0ae8e568a2b132422c8d98805b30f401644c988ea11bc22b8d9488eb11cc238858a88871604705440186f20a7462d43eb86420d4c50e427587ce09d21cec12b0d410cfe732833f1ab90dd622484430ae101ee8a0807a867f0574716432b9cc60574715432386023a8c3078e968603184c3088ed685cb16b47f84287850e2bd216ec36306b62e6a163c65f204d0a1e1b1835915dd0a167f493d082d70c24164837682c313240b0815d02d639820b0cd5902c2350a135c58323b5096e2c19206819305ec40080c9100507fe1e682dc83af0f046ba84f722da07fc89641c594ee4f445ce412589a60492004c17b0d2600220e1c5a9023a48920cec137050d03be0778614831719640a4c013011d044e1d9818b04d503be157867e812b0aac4df84cd012903562fa81a101a9030e0c180ee812b0adc1558b6a80f731145fc815d18b900861ce80030601004e00981c50bfd004e0e2809500f6004c01080d124c6071431093eb055e0adc39a86a30d620fac1e782530fb217aa03dc07b038a1884157861480f7071403d8095856a188203dc01307be00840f1814901860714266870300f611d42dd84010dea498c38780e3050a061482782b7012a43a436b8727010a07c40898d3c80f7071400985bb08021bd4931870f07be413c0988185077a065c19f810b0e4e0d5416383b10e020b943f287eb056e01ec36b4149807e00f474f40c380261d1c0e280950292094c1de802107be038c14285bb209e1004203819d0c92030a0cec21121d20af487281938dce359a0a4c01324c607143108a63056e0dd2061c6bd0a421baa04ac1c503e5004e0a49361265602540c983bd0b7e22fc0098196812b05241ef83bd012a246406285d7209d02560c2900f0292071404a82b10a2a4d8499580c30e821cfc9b986b681870ef406180ff0026075c2eb40c3838a030c74f409587be32f41de83df029202540c080dd03fe01c490d832b0b0a44920c9c14907be0ef448c92190646413a04ac19d012a15fc600414987be32f40a18149224e050c0a48185038a070c0c98e9f0b26441c2b7815906d2121a0c9c149038606140e280e30326121a04ac197033a40c404a401387be48ac009904e8187030c1ef80c504b6486c2cf818503e6121e2b7843705af08c42c641d787be34e42c941bf8eda075a0d4c711034f061c1af862c80671a4c5714009876e0b5c5718a5510ee00cc7e081bf034e00240d4442f890e010c21745df9c0e1c321c2c5ab0272177a025c04b07090fae02583ea830b012c0c24231809608c20f9c04b03e51d0e02593408e83012c4e7473f809626ea39ec04b13ad1ce60258b728e6f012c5cc473580962eba398c04b17751ca60258a308e4f012c58d47218096288238cc04b16f91c460258a3e8e1f012c590470b80962c92381c04b166d1bd60258b2c8de7012c50446ef80962c1a375c04b15c91b5e0258ad48dab012c54b46d380962bca368c04b14e51b2e0258b0e8d7b012c58046b98096296235bc04b134d1ad60258af88d63012c5b446a380962cea148c359026e0f2c06b82908d430de4507869d93fe388a0e0c981139227940e089ec85333b9476782991c4d1a4671584591c4d197e2b58f568a6b35940ae8e3480fb16cc2e9807d0ba102b6056908085130f344c240fb821e154c26985ab02fa014407d818c82ff16d48e2926903a5041e2da859d0c9a470c6ba80e30712074a05fc2df2259024e05e8190811f012c546405b895a14d2017cd531d2a00bc1088ea90c7a016c75e8093011e37ca049ce951aa618f4017845b212a41f440c80f7204a36fc02480ad02fe3b14306884920d1016e10881071be618f437a84550c26016c017878b0f82203c14480931956075420f80bf04c6044c6df93491c45041e22a861300b600bc32f841f020e1e2c3e080931e8e32ac0ea8dbf04c6044c2aa8e23008a3092083c455020d197e31e873889ef167497c41dd83ba2edc4ef865f165111b60258b25248a2d520ebc04b0462075a111c22309ee11b42338f8e8d03012c35482311f1119fe02593c2839b012c0e6467980964d62339c04b179d19c69868b1c875f012c1d7466380962c3232fc69b017e0fcc82a465b80962ce232cc04b1599192e2d580d71f89192615b87688c5b1894314c04b03e627aa312c04b171d188e901904f07124d2a310c04b26cd186e0258a4c8c330f2495093128c2b012c5b344e18de613822ffc04b13d517f60258be8830f012c5e140ef830e03ba2fdcbc514d514462888a8a80a7014c4f7451f8a3e001a2fbc06b02a50bfe12982fe86cf)))) (q (q (q (ReplayFast.packedGroup 6 0x544031860b024a0ad48078b1d248a2d12092ca23046216c40a88b89088a0eac0ca812514ea043c20987b3168a0aa458e412594461114031860b0462403c5a2905710063f1c092850d07860ed2092ca2300c6182c11881512382153c2ce8905172a2e245bb81250a1211a42638b8480c708c40a88063088a058c5ca8761201a176c5a2829116ed058e6328b45055219c2031cb8923a24fac53a8b95076e4ec41ec87ab070a14242638063170905465c889c9033e054411883bd0b3a466c96e935502a208c491b8b950356182c4e48b910e960a9c5a24151888a05440b1860a82a308c40a88445172206dc58e81e9114a2d120dbc445261a06920a8ca2302a229d20d5cb91002629d45e289c8833f2f1453a4195879a0f245ca92531689058e1e58813172105465c4844527a21ed444187ad10062e4498090571fe600dc5a282a5163901562d68054829f44b4038916c8297017c448802e829306240868562824f02d427a4105a12e0d02078c4c908ea14546c940a98bce31aa01bcb030e022b9a004c3d9001100be31b9196805312ec0178029001600dc1f283ed07be0fa41e28389072600ac0c285bb03560c6407881050aca42b425b819b0b22153434f8219085202a40f681490422049c7118e171c4e3894710837305f60b540ed87c11c3e184c0ea4127824e08320a4c0a506ee316a093c1db28260c22054d0ad03360614263809701522604083c8ad13c9041601b81ab0d1103c60158037005e011402683ed07be049a017c037072603c4017810481e300ac2dd84c109320eb2017c03707ca0fb41ef83e9071200ac0c285bb01c603a40d580f10632137404f87230a9a1594798869f02921044083859d26aa37ec1b9823b0072277c75f8ec91aa6021413c802f1071052601b81ab01e213741f6802b0e460c6479883df213e049e079831f0ed500de01b81e3006e16ec0db84c0820b038c08280f080770d9c2f88a6e806f049c01b802b0b76146c8079263238a413c18c8149215a43bc855853d02961d9c01d83c105be16541b9823b1d7e3af422781dc8077153c0988029074606140a783bf0076025c4c08ce513a626e42ad89ae80770efc16a854f02620e8c0c2800702a20ddc17982f105de464c01d4151819a0e5c0a88bb703da28341fa8dbf100a03dc7d64151819a17146e1844f1b81053e09583730476083c26380b6829710143b54127a1e200aa053c50f009a2b62032c59b1c1900de882814d006e00ac0c285bb097642b425b8faf01c603b412d932300ca0c6409390f10296053c052821302a2058c0fe8f311e7e0aec05389ff0d21058e13780a715f905462038376829f00dc88285bb1f5e12ec0a490ad024e03b499182b305621daa0a5c4bb01da4c8c0c291fb04de40fc12582490562052c04b84c703d900e66c18ebc806f136401585bb201e498c8e2904f0632038c0328039006e0ad487890ad21de09b420382b123f602940a881fd13be4f5c2668afa806f42b401591c50b76413c07180650072060c1d08037080e049e877802a806f00ac8e285bb209e038c03284090ece00ac18c90f1006e1a94066801e80cb167416f9354807300ac8e285bb209e05240f180d10632300493181830742061428d803921e242b485590ef0a7a1dac01b806503da001c7638ebf1d7a18cc21a8819204a12942518dbf1d8a033405682810dc2098c74a90e7195500de21483970bce00da032c76b00ca01040a740658ed6053c50b91a5024e01fc0c280970b8a0192093c76b0dce049a0a7c6e703f9052e0178ebe829300ac98f853d215500e60c183a1005647140f18029063216ec600904f24c6403c0c1851b0292052c87890ad06ee0dcc833821103b60b548b082eb0a7a001c01d901b208a08e42f1842903fa00e201dc211029e00ec7718eb51e0a3a8431c81f680770844367863302c63ab47728e99037a1bb43088a530f824094285884f0cfa00ec77086e11dbd058e31982110d9e058c7518e9300ce10f440e88550076092474e41638c66058c75b8067087a206481281d50c0210a41804163837618cc36786ed0c22294c3e0902520d60cd4427843d0cfa00ec0338eb30dc23ac20a7ce2f1c4e38c47108e1f0c66019c21e86111b6220620a5c76b029300ac079d0ad21dd02de354812b016e069472140a9898e276201cc32301523a5c74c8ea30c7210d48358e1f101e00e2054c29903aa18e40fd87c0814f08441fb409793b20d644e8406581f21e643d68c8f06b2131c0e24037829a02a2015c14900ca167c26a8185002618a4079814f093200ac22484ad0956028c90b803709020dcc0d7876d02c60e2450b819e80570524009806509aa167c2ff862101e6053c24c8183043e061431485bb006e1534053876d0296485c392872d01d212bc04b80a31ae600ac213900882971db40d483731efa19cc0438459089e36247c191f51eed029e03284d5006e16ec2a692d50292004c2cf85ff0c4203cc0a784990306087c0c281a908da0b4c0f591f10e86034407480a307f2201c3ce80a701e2490c1c5819f0172429407c82b3010a021c35a40a7884e09dc37d8414806f0524009806509aa167c079814f0932060c10f8629029a052c1b980a3014e06541f6843b03d63c941898036832b06a4a20414f8b76060c1a340f38b7610fc1f0814f05b101960a480130352) (ReplayFast.packedGroup 6 0xc5410e8091062e0bfc06c431580ae0ad40c49033019a0adc18a801f1bc636ea18ac057056a062415782b72066033426f8acf247636ea17fc2b70ece4e340378320843b0abc15b901880b3015c15a81892066033415782b701de01643148dbb1cfe44fc6eb8dbd1b8e087469440598d720bfc36b4057a7d6015c0c482b5056e016407786b90dae1b5429186ca80b3016418a818a863f021c0c243158ece0ad40c480cd10da0c5426f43178ad210fc65d43158ece015c15a81892066033415782b7159e4e1c18a88d7030a04a46d789ff02ba0b440aa8db6862b0ad40c49033019a34a202cc2af056e406402c4091856e029202cc2b7056a0624819805700fe024402c818a812303bc35c86d7062a1b5202cc7670121015e0c582b7055e0ad40c480cd2066015c3b381a300b20c5c18f9019064611fc2e943238ece0c861359084863f16c469882171a5609ac7398a28862f1d9c15782b7039a34c410b8d2b1ce603ca0e6d019097611fc967405983461d9c15a818920660334371818b00b234cc2518d2d0906174a0d1c0850309015e15a81892066033415782b701de061404286291a52073480c8056831306148e8862901de0ad415782b70312035c0d1831f010a1b5c9f583170d950c7e00980f901723a7c58585e10166137a0d1c0ef01ae0f5415a87970f323f043ed92a7259a068c12f8137063e15042f586a2863f17ac3874189a3a2062218ac3b30323035c0c840a1936a260c05089c0862702940438d2886131a6c4d94301930227948c789b285f71bbc45e86d4853f0a7c8ac90e685e7088c5de42f1857e080476842ef9dd6089c76942d585aa26a2175c5d30dbe46ea16ec44d0cb90b66226841e803311ac00c42d58cae0062044c08900310b0e2338018857f119400c429988e20062148c55900310a3622f8018850f116c00c428188b20062136c457003109a622a801884bb114400c425b889e006212bc47300310806237801882e30d8c0b8417f824205fa08ac25704b900ee01d81148037116400d40678c7a019a02fc3c10aad00b6927802c805f017c0174021872200820d9c617085d006e10b801a8187030c0d9406780ce4a0410042498ec2312a121c36306be0d6456e423986420fac501422d8b3a470c01f8fd48457185c24f422788c60062111c55f0031087e6ad80f51bf1084e07881bd0ad21594214407180e249520c5c4c70031021e0438018831306240c5420f9d063dfc0b28d8680b7016c225420d86be27220a9c06b26f2471c0a9415982b206120ffc6510c8a06f201cc039003107f61118493003107760ee8bbe83f712cc02d84f309c107de262801883db0a3491041eb810a198a0f1c1f30c4907762a98bbc80a7014c4f441d5a36204348ab41c98c3614120e2c1c505ba0f4451941c5850e282a04bc09712d5022e045801881e312440788018837b123c0fe8018836f107400c41ab8a6615dc298412586d613b2027c3cd18a22004442835f0b5a241c8c8804f09ad015616081e90585013e0988715009e097a00cc9df03562f540db8bb7079a01540d58bd5036e2edc339859d00322afc8e0900f16b6491459482cb07861bec0cd850d1e622e84092850f06ca2f2c43c8b84803306dc00c8bb6836f19cc0db8bd1037a474454241bd836e2f440de82b5165106f64ef80bb0ce606dc5e8869b037a2afc965900f0b362d6c5e582530226043c51c41bd836e2f444ef81ab17aa0c541578b5a8357277c0d58b29037a07145e841bd837a08aa0d5c673035606f45db92f101a2386409882430d561b1c38a876507da0eec153840916b60ac41a7833715fa0c945d041c5838a19cc0de8bb7246e2a140d592f101a2090c355922f09d62d6a0e2c673037a2edc91b8a850706071459480bb0d2a16820e2c1ab0ce606f45db8e190eca1b1c1f683bb054e10245ad8337079e2e820dec1ab0ce606f43b08bd113be204c9868bc507922ca454281e916b506f64ef81bd099a2f420ded2c703572afc0d58bb7036e4fac5e841b7899a277a0d5c01913bd067e2c0858882c305840c2419d86b62dba0cac19506c60d8438c41958da60d7c3754055a45a2a1200cc0550032061202ac3cb032a19cc02a85db17a901564948c65057d00665d0801916b619cc1e5805517aa23dc0cac81317a100665d080d70031054679f89d482670f3419941258e66001c4c38bd482230ee426541098b3a470c0cd8a1700d206d2069c0630e02034c118810923a22a1a069c0630c0a11141e58063074a08c41af8195126a049437e86ff0a1205445af88f717ba16b40e48c510df207fc26b8801100618cc0998fc10fb61f9c38f822710d221bc2c780d305520ab433e8111165e09a401b41958e02018a0a8cc6517ba06743b0905b1749042609285091476018c1188195088a05440cf8bdd0462018c092850914760654222817b07ae0ad40848b2e833f08c403181250a1228ec0cf8195a3621eb4401868f17ba1d8482d838f174904960928195033f4fac222419580c60ec4092823111ee2d7c0ca8a87244e1eac7e09313120a182a0cac231246e24140c284450c160d7c30c412580c608c45ee8185024a43740ca8445120e0f4c986860b174a17745974195a3a208c2092c18500c6062434780bd021a04ac22282b50249058e2588b5e82a30abc5af4125819a36ba031c9c91446)) (q (ReplayFast.packedGroup 6 0x4d5203bc5ff2336048c4f28185018a039c2ff919b0232004c2ce846904be266409c82cf0b560f644e880770e2a04743a640e78bfe47440fb89ec818b17fc91b89ee80d317fc05280ef1aa501560628629018a0dfc00983770b6a03141e08d7509ee0464009811f06fe015407382b90b26300413c80692612075c0c281e9053e158409386fb214e021c0d18af105962c1202ac01300a9049e2ce890508d2097c0608328818b06140628127032a066c04280870b6a004c3898379053a1aa40bf419b80d216d400980b903360f948e2904f23820344098854f01f21e6c3d3833902ed066e1b88d53048606720cac013018a049c0c2819503360dc433180851aa60d443ca916d00d606c42dd83ae833706140098195018a049c0cd81b503d6354a0dac35124be1e520cdc01306f10316093819b018a0d020cdc5ff00d216740938013045e0dc40f4876f064642942fc81b5073242dc0cd41e98bfe26a40f48279053d088612e800682ff00dc764412782fe08848e18fbb064603fc2ce818500264284093915102420de414e81a51d9105fe11091c31aea0e247dd832301fe05fc034818500260d1c69484a51aa90d1e1bc829d01ef03dc6df4221830a0d04110859f0056121a1a0c0130bb10ce6009829c864716742da862283a70de419141279aea0e441c485b50b3a19348e1818303a6049c7ea417fa07213e40bf406980d201ac3618795238501a62da9203209e01a41c48baa851b01bc417419f8c2a035c32c4019833e00641468ece866f3b046a980191d790cb6334866b065a0caa19acd55050e3b3a10ec13b04390cce1618d5c865b19ac0fb432b831627b2180c2570602411c7cf416b82d60de2190c3211b120a1c12b8f7d229a3e0a18bc3171aaa0c9615f8d5a862f095c18b432386460b0c15f8d868647360412b8f74864336241618f76863f0cac143853b1dbd0c5e1618ed286270c4c12d82871b210c4e6cb82c31f190c0616182991f210b9ea1b8307288a19d2168c5b1206a12ec36f85d0856b07f424d815884c30dac183425d81822c22120c2e71b35086e12b8fa0808318a42cd821b0b920904020832705dd0106052836b0a7214ec037882f013e1fd402083890d09090618a82fe8437097431481850b36086c81682bb0ef240441938397099e0dac18485c5062508de18b8eda843718a410d83ef046d086e31481850b36090410d82b50b920b44816877920220c9c26782f304c10b461798ed0856b09041808628843718a42cd8369072e086a120c62908360c7c10dc2d106d20ee42cd82c90b921d9c15a867704360904181431f8c52166c0db818b13a50c5e77a80191ac908de2e982b50dce1dac33b83e70e560dac11b903a862b0b0c6b243018b360bfe76d9047064e3bec178c2571ac90bbe76d825b1dd10b7676d82bf1df50ad617882ee855f0abc769825b1dbd0abe15f82811d9d09762ce862884a743cc19b86c8847317fc112c1a9011e061c9b683f8843b0a440438176814302848b340e78552103c07388be81a7182c06981a483cf04ac34e41a3836e35520cec239033a2ba41aa8ade833b0d4c0ce419f9aae09746aa41659ab60a046ab40df81be1aec61e40fb8b6203ec8ee921281f7484484240c195de1c7458940a19122213416e4025833e0092048c0a90b4902366a98ec102ca397202cc2af056a015c2ff876727d64744048886d011a1aac05092f101a2235c4df89b3030a094c06089830672279c0878058818327a42d483d721a61f8c446875100a60b440f340a180ae17fc04881850ece21b48e893eb056a0abc0608569014227a2060c057249617fa050c0a11366266461487b90f5a130c6188980811b015c2ff87670ba6024402b85ff0ece030404686e88183015c2ff8767012221b415780c10c3a10c407d92cb215a11dc2e940fb801616c486b8acf08ee4b3a060c6e300ae17fc3b380fb0182174a07dc0570bfe0abc15b90ad097606f496590188183015c2ff80910ad21d9c43691d1056a0adc06092f11c321a0c61f837b01f6068c0f3c3011391068e1ef81830772152c57591610eae500207dc1e705fe48ea060c0570bfe1d9c2d88225012211fc15b82af1ce6015c2ff856913d21b8c0c2876710da474415a8acf247626642f4897101f62692048c0570bfe474415a82b7019a024437189a90346061404580a5018212942538d8e8183061404580a50182128c69641a381221b7402b85ff0b620abc15b90470c2e10b42cd800b2596453486b40c1814a06140458d328123015c15b89a900ae17fc3b380910dd20ad419682b7014a0abc87785d301e62eb47398a151c322b3c91d85e881230ad402b89b30db20ad402b85ff23a2033434d80910182171412b8d3281831a6c0668deb018226020c4c0d90227353c07a8dee81df022404386f280b31a6c089405780ae062415a80ef2066196c129869b0b42023a02bc05707be0ad40c49033019a0adc3b385b51c32300402c92cb0b36068c10e831503960c7c46b83171b9a1aa41bd82d1003e24644bb43178df600dc1dc82d102ae40c43ab431583160adc15a8189019a1d9c02b9033187e386497888d71b76378c00f923b03ce1a0c17fc9190772152a10ed0331a51068e02b82b5031203348198059034634a202cce19056e1d9c2e99109014a11fc07986d9003d015e02b80590ece) (ReplayFast.packedGroup 6 0x204ec5cb000102662e48000812b16740004091844e3dc2047c2991f3d02060d281d880d343740314067853a091202bd0670001012e3548155034a11747424045a1de0002015d2330001007691c8000803719dc196866e803300646ac8edd04d23b42000c0010bfd004e885800b23e50006310805700010036006800b007a1032000c0130036091c00081a90c4203bc0c5801d0516510200ec0130036062c04c809b00561884077822500021c440d4825f027239742fb90c1003a046c31d916a8057000432c40138002188407781a90e2208942cf801b03e60de40348659156a00ac009825e8057146c26a856703f202749f2855d00de01ac6f98ea91d7e397406b813700cd006e00081f30e2206a431080ef00360de40348d53010a1bac36986d501ea0e941e5927305f620042b38fc10f46023200dc21103e61c4431086cf00560204043866d0036028c1b98233047a0c347538ebb1df6182431880a080371884388802b010e19b400082250566006c1568acf01de167c0f981a90eda1b7c37285bd214a4d2c8b5838d26ca03dc1b9823d04ea1084313915103f900ae310800100360ab410881f30352354c26d8233047a356c6a88d4f0c12359436f86e51abe357472c84a71aae4b14694401b803607cc38881a90c421b3c04080870cda087c01580f5042237cc6fe8373046608f4089862b061a37c430480a08057188436f8c7c803700043108d35055a067a000c1f30e2206a400083730056072489689190036023c0a481e2803701140d48621000207cc1b9802b039244b4360931f029e055c07f916d07da170407781c70786006a022c001005606a40f98373039244b448c8711009615cc0438f451b09006e0f98621000200ac9a190cb28620dcc0d481c901de167c2e08183201e006c02a866d0b3e170453386c1096e16442f78517090a093a00dc4ad02f1004e2fb81391cb9000e055859d08d2000c91980aa80070164055801b0562400c13c80e90ad602540488271054e06148cd80450b3a48dc00183bd002606041ff84070b8e030405780e28183097c84b873310ba03049f284890312040472d40af8a2603141b780db1b7207fa04ad19b2006011400982df01fe054c0aa90b700f20d2c062848e812302ac801801b04f20a9c05c859d246e466c00183bd00260244984846904be02bc0b4851305920da40548394812302ac00d82a7200602e491b80030122038412f80af02d1024605581852006006c158919b0b3a000c009818107b611a4022825f027202446a18bfb01fe42dc03c91250ad6355c19d851f1ab102461ab85e0803702ac0c29003017248dc8cd80030026038412f801b018604e40578095012203542f0856b247103566a1876f218102461de80132612144c16483690121030e055859d20ce060400983bd000602ac801919b246e1674070801b018615ac06a8369080e1aa42f0860b1b5103561ed80592482171c071851305920242061c3db05564b5c1b680d520ce15ac2e380e30a260b24054872f0e1217b418181a105d902be06b8d492625006e055859d20ce0384009825f030a425c00980ab01c248dc39980af02aa097c8cd9003008a000c0618d4d1b7208fc244848508fe3a0473e852f1d12006c74540c3802602ac07080af055605548cd9003008a000c2e383ff1a86026423f80c327fe12e2057c0e10026055412f80ab030a466c8018045246e01640018181057a0f74074856b0e6602bc203909702060412060cd471a9603041ad8ab6820b001c6a18e5d018236e424485e105da073a081c59d022902be0558059057a0f742ce80af0fbd04063998e63042e0882074d23901550386055859d08d1000e05581850b3a021c2348002815f101c8774003a46e000c00981550e66097c042859d077a001c0608105056203d49a58dec8007021c0429003233601142ce9237077a004c0c083db247215ac2b4825f01c210242e380e30592144c05490070606000c05740e3808a04b41cd90b7020604041a184bf067a166414a91250d0e0682070c36d06d21aa401b90b7153204e473340bf817e45b2067c1f7065502ae02c867e814706a476640838cee0cb47fd4009801201644f64009876e1a4c9838877110a00245cf80ab01460edc3498b9f260e21fc3ee88770fc2020c21289b313a217fc4cc92f101a20ac414789a8815727a498d80828013002435780828147498c4cc40838b862662029c0e10819011e3998053000d000608e800127d619fa000d00f023a45b408882390c2a17fc023924500021c2a023c111023a08e433f871126120154169825f0b3e020c13180e901c6028c02381988107044408e82390b820f940ad865a808f17fc0d483f9100e1e7440187db1002209c40480d10cf2498438a86c10d9e170439d874709c6060c05c80f900fe021c04180810cda033c32d855526a60cbc02381bd0a9e10cc0fd84b3095a06ac31384d102f2057409a852b0cf64d942bc82510156099c4fa81bb0c1a0fc42f9885f102a0b647258e490c561aca08ec5ff0c4201642fe8711030e18a4312811d0d1e023a08ec1870bfe0444000930d0cb5044633f805901df18a40df80ef022215bc31482d6822310dc38840ef8c524fac38882310d52069c3278ec881cf1d947f740c585920da41dc8ad7022102be0c083b907b60b2413e9125015e))) (q (q (ReplayFast.packedGroup 6 0x4c32286430c8235fc1898d970426411c294831d011e084463a401382b2368c00d803d1b2e004c18a8d90807b10cc035803d062505660ac815b05863b6a0adc28702aa39ac89d91f3208e0614005811302ba442c72741598586055410381851e62074a0aac1f3046e004c0aa82010532368a0aac1f3046e004c10d8d9c807b044c8234013a08e044c009400f801e00f40e3405b8a76016a0a5d33d23d102a618784ee80d7097c219806b029607fc157406b8866052c8fa80431b16154421680a9000e14a404f806b02b1052e0a584330431052e2198164813b027489e413d8022031403e405d8422019c02e8085016d04463c98798821307f418d80f08107020c15740ef80ca07ac18b40c385023e82048c0db010d0236046829101860234193808d012201bc41790e08187030c12f403f821200fc6388d8b23dd039e1118b2f05e64c344f240df864e030e07180ee81671b7483782bd05820eec073404b890a019c788402d81c2015a008c11127d603140d48011033a0dca008c0df0db206fc06180c5187a00441599431034d0046360811127d6019c0ad80df018a030c00881490eba30f401683890dc60ae413d814b0462097c02581cd1ace1bdc09e80b3032d04f60aa86a903ce00dc09e8e848223056c08841a7a6861a9a088c19d0222036c10f94310442037c0d382b30d4d069e08880db043e0884062939707120e4c0ce86c127d6037c061801102920ddc0d384bd200e2b3c95c8302827b281c09e89f881bf056c06280c3045a199c06f866d045e4fac0e2422f818a030c116866701be08c40aa866d045e016412c4231818a06a2117c0c50352097c11680c50186199c06f9097030908b606293308457108c59342278aa62a1a10ac35f14e903ee20c897881930f2c22940ad8942032200ac0150896442c2f1916503fa02b401e80fa834b409c193904725e610ac214902d005e002c2f1830905760acc0d2914f042a26a2112c83f133902060d28081094e3732110c0a9033a4d0a10fc0c521d9086637386dd01e5085e36080f284273e741438daa80a3154c028416582ca0a1c12b8ede831b134c0878b930319081e6c882571f25005e00b882e83ff092c052404d8092013408141599cbe0a047314009801227ba044c08902b244240e8853b02c907e606b84b682b341340ac41d1811e15c20acc08f037a14ec2b8414b858209fc37440e99352029e1b189d8801300244c0408f81c2022406b808e80bb0de402e408f81c202940478d55064a038406a91fb01450226045808912d5023e0708185011603840528bf909e2140c0a980e901c2001409f808f01c2054c05280a70dca00bc2538d28827f03540c0916b0cc2166402493fe811f012404740a781c2033a044c0891415023e27880d524221662045c08b010e26a2032c3350586096c6ab405d80ce354a017c02f050e3572017c02f1dc100c61158158805f0ccc0a5802f1a2633dc30b8030805f3b5406b81d102963254017805d00ca1de4823829906020c7c0c2405d992a0c6c00980d50b320a642788f9e805f409c0e8814b095a12ac047910d0636004c02e82991f3e14047988f4f1c263e947b48fa71ca600bc04ecfcf14a5023e25584ad0b0607440a58447011e28540718f31030a411c729815d1d19023e04780d7013a185c8f99047027e029c37882cd0dce3fe20e8c14b1b1e367c30b8429085a0354005910b01c6015a0a5c2571b1e052c1008d9a8297052c29d8f31067e06120a5c655221a35ec6098c95204e3cc418d8d6f00ba34fc06a850109e2035c2598da70b3234dc52984ab0f82052c6d2403588660294108824b046a08fc1238e3d1c7e390413681f90c7a394483a8043239a395470d861105b638ec3e690251e42074401a826326a236d20fcc1f905020afc72341f99c9a096c72441f7979230a455e41f383e60a641368d9683e736741438f9683d7190c00d41e98c7e006a0e9c07f04ae14820d1c06703a501ee03d818480eb1b94067405ba3de111c03a805a828f1b840fe81a3205903be07780d5028d068e06a805681ef03bc05081a3091603dc10c854283c70bf435441d98cee152432080ef018a081a05fc6e7015500662468018812302fc1368090817f3de412d8f72800302fc00040e781ce00020ebc2d100010096012800081bf037c00041cd839a00020e7c2eb000103ee07d80008393177400041c7845a0002027c04f000106fe12480008377084c00041b5a1560002053c0a70001019603280008213042400040f381e600020d8c2c7000106ae1bf80008353235c00041a784d600020d1c443000106860eb8000833f13dc000419d8bb6000203ec07d0001066e621800083330c64000419585c200020c4c5950001061e91b800082ff08bc000417989d600020b4c3fd0001056e482800082af11a40004153a30a0002008c0110001052647b8000826f21b400041358d8e0002096c7cf0001049e61f800082471b34000411d95b2000208dd17b000104566ba80008227173c0004111a3fa0002082d1bb0001040e8e180008203470400040ffa1e2000207bc5d5000103d6389800081df16bc00040e98b8e0002071c565000103862b5800081b715a400040d78b62000206ac59b000103163b08000818716cc00040c18b6a0002057c765000102ae2e980008147174400040a18b9a) (ReplayFast.packedGroup 6 0xdc6f484a71dfd006601780950302002c00a80e501da007402c818500260d448529353269a06f400c8555004207ec27e402f812a002c00a80eb01ca01640dc8378802b002c362801301ae2eb425d82730146002c009900f011e1b1425d837501ae12f424c801d00b2061400a934d019a032c024819f0033068c00c8400802b002c009900f011e1b1425d837501ae12f424c8059030a005408a810300be100c0f1829d0dee1b940404015830a023c2a784df136603a44cc8309004a036c12f81390029009603a802e803b004c005830b0d8a1b9c0798d6508fa43fc0ac401981b6315a00ac9810b2e2792009c0bf00161b1406b8013003243ac3b7855503fa01b402484bc8027002c154801d030a004c06b800b017e016400a81490b8a048c6e280e7087e097c0ee855301922a1c7088b2e80330aa4005401580161b1407884bb0a8a0292009d00f001701640c2800b004a005456d84b115e9002e00a8085004a05ec0058013003200c401a8b5712422f241db83d72586024c45387ab0f5e1ed4068868d0d32127444287a7110646fc01c825f0b521d3c3a687fd00a218cc38b851d0a4a15f42bd4039a76a0b143034035a6da4c02018c18b00290096005805514b6005404280310016004c02a8a810b724c041b188050f4e485437d8025026205c40bb810b09d2047454340258016006400a8031004a062a018c00b0026006400a805504be00c45408a5b15262a1c1d58035260202141a285a9163e154c26981310a52201c53a87150f3a14441f281af069a034473980f919f608a201ac08526020d8c40287a7044e05da018c0190072002a012c43f060a009200cc00b00aa00645408019011e153c00a800b15ea2ef45198085076e28cc087818f112a1ebc1a78067038a1e9c1f28f548033023c00c83a90062282c56d8b03050a26b2018c019002a06141d4808f0a9e02141b1889502c50066005801904be036c00280a5030600d404c91fb00b6059200cc08f0a9e002c00a80550182146c0e880111526296c4fb8a87010a4c041b1940b100a29ec3d383e5240100560058055030a004c00a80e90062023c06d801904be04c409d804113021184083404181820952018c18501d2002c0098055006100e60608122806327644c089ef08c222b4620839f0512279440180d502d2097c2d480ac8033023c2a7800b030a01544d480a713b2260445c89e4802b002c0c280550182060c0528005006a00c400a808f03a20264827926300b60e4c1c48377038a00e40a880b6802b00c4052800b00aa011400c825f00d60a4404580151b250066052800b0032485c1bb81c500ba0cda00cc0a500162a8c00c8041038a07648a6833680830d24132872d053a452c19b4019814a060c1bb837907ca01041a6872d2296513c00c40458062002c0229263014a0ddc0e2820f011a095c6c24045814a03c402a825f0522022c00ac147002a0902018c0a500160114018825f00d60a440458d931ce61c1432181fd013a26a2018c00b008a029402a80c1029a0ddc0e28031066d017636d85368063048c01882b4808b029402a808f03a214ec0449263028a0ddc0e28039016e422c79f82e6806b02940aa803503a205341bb81c50641004e00880c524c202940aa80350a7a0742005c05900e6004c0c280b100161b7c059804527ae39cc40b81d6808b044c4d48d650122097a01ec05d0739002e02280df06f20efc1bb8073011e004c03880b101ae1b7c36e80a3024e16042c380c302d600f4005837512ee06f201ec0df00e20ddc1bc80130dbe049c06b80a30b02161c06186dd0db201141df82c9030a02c41058079224a0cc401e40c3877e078417b826f035a431c9b5407981be02c414185e920be25ea022c37906ee0d3c03c8073011e153c00986c100e20614085886305ea082c06181ed04be036c02086df0089030e00980b115321b742f440798186004a039c0130dbe02aa009c0b101ae004c039819900ae03d40da8105012a2b3c9c3812900f1044e57a89a91532192c56d407380b2004c008818501b6097c0398af508f22a6496681099f8220041514073816204240388073011e016406f93d70bd20de47ab827903be4ae400f4109802611f410c4013802602fc0844013821202c408990ff0dce004a089c0710212452c05880648213037c0588109062e02240478059030a3cc415d8400821302c406b81fd0212048c2154109959e0412038c0b101ae178c35f811300e2056c22381d1024604220adc0f103760742089c6bf0bc602c45a58665040a11045678431011e03c2038c0d70c82190c25b84bb21ae1644567807123e6074400c40df80b20ae206cc0d7033e0f049a582a081871b7c01540b1a0320294058847f03ad02c680c81ce80f301e40b0409d830a409c1488d768093155402480b080db012429f40438396105a01ac185002600d473580ab05de0b74037824d105e3b340af8e34806b004c05282470026010c04f806d0622056c73580c3013a146c08981b31fa2036414080351eda4a5c7c140d99c9e3df47b28f9b21f23e6204ec0c30026010c04f806d1b160c44813815b1cd60364055907504be061409d809d1c9e0a0401a409d82be3df47c4809d1ec5030e00980430622037c0c291f31e623ba412f82910185056e10880a4807b14d4735401385e2055473581591b46)) (q (ReplayFast.packedGroup 6 0xae003835f13da008c441878905c500a600389ed00524f443da8883004500a64c08029012a0fbc00c402980520e041e589990342272410687e88053001c40989ec804f00040d089b3041a4b62010d2a311061e2482b82a5137d007e00380ee803b154c0c64019800e066a005c00b03e9003e006800e802b002c5884013854a26ca008c06f142d001e06b8013003a061400380f5010e009a003c01100b2001c5cd8019002201645de801300422f240c2801d0016097c23d8b8103560dac1648abd0872007c9e980148033007404a8018803b004402c8a330022016454080d7000e004402c8b9b001600a4091802f024a0dac066801d1b7e37140b3816d01ce05bc6db80311a52026c82e4029800e004402c8b9b0056004402c8029005d00c696f87ab000e004402c801300422e6c01782c900160dac17284ff0df6487c130838903b62f24593914501762af40bf8dae805f04ac01d86a9088a38c2015c0d70a9e001c0088059002600845cd80f501c6021c12f802b1702075408682930f4a1ee40b982e903ed00ae02c80110053002c09285468023035c008801301ea062a013c0d701ea048c071806b000a03540518025004e048401482af1aae1b6c6c584ba8053035c051828d0dce0c5a013c66102061dbc9a8806522160c5a012c0d709e2140c09f4011830a0094008801982ae009a008c011003200a435480250026160404a8069042a3b24786818b0132094a014c011004a498c00c8013005200ac52840298016004c008819d003200a4015802480530b241b58a93087231945354025803200440ce80130016097c0128029152629440188c6514ea139c535402981ae009412f8011033a025405085710052034c0178031896a141a017c2cb172900a606b801f012a028c36f80d8804b00440ce8019004a0df409883e5222a034412f8013001600a454381c90b4d00a61f2834503861c540148a7506d60b24101903b14d607bc92482cb273e2982014c1ab00c60b2a012ca9317ba06ac25a8b94803300440ce800b0566004c00c8025079a1ecc009801114261a3c58e802909622c5a014c00b09ce16da012ca45167e021c5b087b31f720344064812d16d9006606b818501ea00945ee810f0afe00645b6402581ae03d400983cd0b460f340c280130016043c2bf87b3055a2c5a008c013000e0094013801114f6007c5da84fb1645009e0c58012804b00940038a2d07de009c00f822a804f4c34009402581ae001c04a811b176a004c51683ef004a2e941a28b77033e046408f810b079a0eac050854f07ea1ab440280870f4e036c0ba825f0262050484b402581ae0254050801301ea038c984806b010e08ec1b98ebf1aa6003417c4013800e274400582b713b225ac00991d313de0eac014802513ca26044fd92e08027002c09e825f0026009401389ee8053035c009800b056e009406a812301c6046c12f89ef13b2009e4b583cd1302266434592cd13923f0409284a91365009600582b713b2002c0098095023627bc1d5896b133200944f284b513920dac27383c1059226fc08a92e70172214437d91210606010c4d94025a612013c4e44013a4c604f44f7800b056e276406b926307ca4454068904f0262097c0098025079a002c4b589e51302070c38a8026804b004c931825f020206ac2a7818513ca306c4e4401381ae0f34931825f0b52002c1f2911501a2413c0a181311802060c06a812301ea028c2a7800500d625ac00992250e2a009c4c081c9007e0c2401240278d1627241b58125040640ec4d9840b137d004e06b80d51112222c44287ad1f8e1e9c3c2852d09a2166442880b50df6009c009898125be03f4254810b13920b944d94013809a09da003c059061a001c009813d008d004e06b800713b20eac1e3896b061a025c07f80131302060404a80a10236055c4f78005070e266401f805b005206940de402981ae02540ab80050142060402d80a30db600a2009c0ff13ca22b44ec4007861a001c0108bc9059e097c009818a800f061400380ff078e0d64017811b018a004404a82ff036e00c2017c007005e00ae04a81570315004e06d8013087e00aa017c00701fe0d641e3800b005e00c445681330b1900c69e38a86805f2f744568a92800f0c34005825f027a1ccc167856d000e0d6401785110e360acc59f402f81ae097c186813d0ada04ec1ac82cf012a02842a78fb1100a1e9c10e817501ea042c5ee819f08f62e52015c06101ed008606293b9018a0044055807d000e14e410b401f8566002a00ed03301f50066156800a802b2c9c6328b16802719b4005c00b05520614009808f0a9e002c36280d7002a03440768019019a007c1a7801d00fe029455a827301b617dc25b825f092a052c4cc85e51582307c6e18db701f2134c2938110803b002c009801d00b2007c1bb83e306f20054076801901a2008401581bd005e17a414b82f500f6187a017c29b001500ae0d8829b0bd100860668020803f002c00a80ed003a016400c80cd01a2004c00f802b004308940108dc71a52036c12b402b80160a6c9eb402184be2a6457a83ab2781007e00981850016016400a8019019a0084075808f014a12149c68519060e0dec00f4021811e00f402580a48033002c00a80eb01ca01640c28013011e00bc00c805f053a040c28c81e500561aa4372829b0326) (q (ReplayFast.packedGroup 4 0x9400f40038006055c0c48009022a040c1e08017003d00260038189003e003c6c591cd0022020c0634003800e000400184cd17b5000e06b80030ae20282001c05700120614001800b003213340004019800e2fac5e38ad1034212d45c8400b80061d1c00c400380060002004c0070002153c12f80090016061c2668bea8017097c0c2800b021222ca005c007000213345e34009830a16ac0be84d3027230a499387b90f761aac3c2852d086607e424a87928003035c00587470002004c004809502ae03d44f48001030a002c3a3800913ca01dc23d89c8801727bc0038001030e02bc00581530381004e00380ce8017001c0008187130205e44df89ed0d2e26cc1dd83b7026a02bc0c2800b0e56045c1b482c913d2078418186fb0e0e02a44f2400b800e00040c3898102f226fc4f6869713660ac406b800713a200040bc89bf015e04bc09a8647135208240f880131d62006c0ca800a8027001c0008185015e061c4c089ed05aa04dc4f2810f006500064ec8185000e27b401188830f1200049809057133226a44df8dd10025000601489e5000e27b401188830f121a4c0008a5526020fec01089a88003000498489808003272400389ed004622043c3869306be00ac8d889ef1302220c3c48001004e45b40a789b307920fcc4df80b900a5) (ReplayFast.packedGroup 3 0x1099a00040038005000602540c28a91017a0edc4738b3d0562005404282a716d6024c0c880d101ba2b42002c001000e000c06a85870b0a02540048bdb15222f1c258930d243a2dac59e8b91201e3f6c00240098002000c04a800910260f2c1e4800b201e17ea005c001012a2f145284009800602545408bc50001000e00181850026055c02b80e104be000400380bd099a2f6c576801c800700040038003099a2a42002c001244e1eb4401922d122e0f1c55b4003800600b400480070006003404f806f1b16001402b8025055e07a425d40098002061400180ff04be0a440438d59000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30925 : (runProg 6 (evenMask 217) (s30925,get4 s30925 0) p30925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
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
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h38 h40 h60 h62 h64 h72 h76 h80 h88 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30925 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,(R Z4940 u76 76),Z962,Z962⟩,⟨(R u88 Z1643 88),Z5978,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2522,(R (R Z7080 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z146,Z3878,Z146,Z146⟩,⟨Z1140,(R (R Z5145 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1854,(R (R Z6309 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R Z7331 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4418,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z5398,Z1354,Z1354⟩,⟨Z2176,Z6584,Z2176,Z2176⟩,⟨(R u62 Z2965 62),(R (R Z7481 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6829,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,Z7715,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R Z4986 u76 76),Z1004,Z1004⟩,⟨Z1752,(R (R Z6042 u16 16) u80 80),Z1752,Z1752⟩,⟨(R u113 Z2556 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4050 u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1193,(R (R Z5219 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u38 Z1934 38),(R (R Z6341 u16 16) u80 80),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7407 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z503,(R (R Z4541 u60 60) u124 124),Z503,Z503⟩,⟨Z1382,Z5449,Z1382,Z1382⟩,⟨Z2198,Z6692,Z2198,Z2198⟩,⟨Z3037,Z7513,Z3037,Z3037⟩⟩,⟨⟨Z724,(R Z4788 u72 72),Z724,Z724⟩,⟨(R u93 Z1499 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6871,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3422,(R Z7822 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1028 88),(R Z5050 u76 76),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u103 Z1797 103),Z6144,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2603 113),Z7242,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4179 u60 60) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u88 (R Z1252 u72 72) 88),(R (R Z5295 u60 60) u124 124),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u103 Z2029 103),Z6388,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2821 103),(R (R Z7437 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z536,(R (R Z4682 u60 60) u124 124),Z536,Z536⟩,⟨Z1406,Z5516,Z1406,Z1406⟩,⟨Z2235,(R Z6763 u64 64),Z2235,Z2235⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7533,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4825 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),Z5743,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,(R (R Z5099 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1828,Z6238,Z1828,Z1828⟩,⟨(R Z2653 u60 60),(R (R Z7300 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z340,(R (R Z4302 u60 60) u124 124),Z340,Z340⟩,⟨Z1327,Z5342,Z1327,Z1327⟩,⟨Z2133,Z6500,Z2133,Z2133⟩,⟨Z2877,(R (R Z7456 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z569,(R (R Z4740 u72 72) u76 76),Z569,Z569⟩,⟨Z1427,Z5572,Z1427,Z1427⟩,⟨Z2260,(R (R Z6790 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3298,Z7582,Z3298,Z3298⟩⟩,⟨⟨Z927,(R Z4867 u72 72),Z927,Z927⟩,⟨(R u93 Z1583 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),Z6955,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R Z4947 u76 76),Z984,Z984⟩,⟨(R Z1655 u80 80),Z5992,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),Z7085,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z160,Z3882,Z160,Z160⟩,⟨Z1161,Z5178,Z1161,Z1161⟩,⟨Z1864,(R (R Z6314 u16 16) u80 80),Z1864,Z1864⟩,⟨Z2731,(R Z7361 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z455,(R (R Z4458 u60 60) u124 124),Z455,Z455⟩,⟨Z1358,(R (R Z5405 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2180,Z6632,Z2180,Z2180⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z671,(R Z4770 u72 72),Z671,Z671⟩,⟨(R u93 Z1484 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R Z6838 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R Z7731 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R Z1014 u24 24),(R Z4996 u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1759 u102 102),Z6052,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2575,(R (R Z7195 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4110 u60 60) u76 76) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1231 88),Z5231,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u38 Z1943 38),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7412 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4577 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1388,(R (R Z5470 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2209,(R (R Z6716 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3043,Z7518,Z3043,Z3043⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4796 u60 60) u72 72) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),(R Z6882 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3437,(R Z7841 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1033 88),Z5062,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u103 Z1809 103),Z6180,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2613 113),Z7251,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4198,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u93 Z1281 93),Z5302,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6408,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u103 Z2830 103),(R (R Z7441 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z555,(R (R Z4699 u60 60) u124 124),Z555,Z555⟩,⟨Z1410,Z5526,Z1410,Z1410⟩,⟨Z2239,Z6770,Z2239,Z2239⟩,⟨Z3229,Z7546,Z3229,Z3229⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,(R (R Z6941 u16 16) u80 80),Z2473,Z2473⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3852,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1117 u24 24),Z5111,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1832,Z6256,Z1832,Z1832⟩,⟨Z2667,(R (R Z7305 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u103 Z344 103),Z4322,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1336,Z5352,Z1336,Z1336⟩,⟨Z2152,Z6516,Z2152,Z2152⟩,⟨(R Z2887 u104 104),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z579,(R (R Z4747 u72 72) u76 76),Z579,Z579⟩,⟨Z1440,Z5580,Z1440,Z1440⟩,⟨Z2273,Z6795,Z2273,Z2273⟩,⟨(R (R Z3311 u124 124) u126 126),Z7618,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z932,(R (R (R Z4891 u60 60) u72 72) u124 124),Z932,Z932⟩,⟨(R u93 Z1593 93),(R (R Z5867 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),Z6989,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z4961 u76 76),Z989,Z989⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7127 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z164,Z3886,Z164,Z164⟩,⟨(R Z1172 u24 24),(R (R Z5187 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1869 u104 104),(R (R Z6328 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u62 Z2745 62),(R Z7396 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z473,Z4499,Z473,Z473⟩,⟨Z1368,(R (R Z5412 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2184,Z6648,Z2184,Z2184⟩,⟨(R Z2997 u126 126),Z7490,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4774 u72 72),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1488 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R Z6847 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,Z7749,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1019,(R Z5007 u76 76),Z1019,Z1019⟩,⟨(R Z1763 u102 102),Z6084,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2579 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4126,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1238 88),Z5243,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u103 Z2020 103),Z6360,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2802,(R (R Z7417 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z512,Z4651,Z512,Z512⟩,⟨Z1392,Z5495,Z1392,Z1392⟩,⟨Z2213,Z6725,Z2213,Z2213⟩,⟨(R Z3047 u124 124),Z7524,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4809 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5702 u60 60) u124 124),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6903,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3455⟩⟩,⟨⟨⟨Z87,Z3795,Z87,Z87⟩,⟨Z1042,(R (R Z5070 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1820,Z6208,Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z7272,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z4227,Z300,Z300⟩,⟨(R u93 Z1293 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨Z2841,(R (R Z7446 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4726 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1414,Z5531,Z1414,Z1414⟩,⟨Z2243,(R (R Z6780 u16 16) u80 80),Z2243,Z2243⟩,⟨(R Z3237 u61 61),Z7553,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z905,(R (R (R Z4846 u60 60) u72 72) u124 124),Z905,Z905⟩,⟨(R u29 Z1565 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1124 88),Z5117,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u40 Z1836 40),Z6276,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2676 u124 124),Z7310,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z354,(R (R Z4358 u60 60) u124 124),Z354,Z354⟩,⟨Z1345,Z5366,Z1345,Z1345⟩,⟨Z2164,Z6536,Z2164,Z2164⟩,⟨(R u113 Z2921 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4752 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1460 u76 76),Z5588,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6803,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3315 u124 124),Z7688,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z941,(R Z4910 u76 76),Z941,Z941⟩,⟨(R (R Z1627 u16 16) u24 24),Z5956,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z997,(R (R (R Z4976 u60 60) u76 76) u124 124),Z997,Z997⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6024,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z7174,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z177,(R Z4006 u72 72),Z177,Z177⟩,⟨(R u88 Z1179 88),(R (R Z5205 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 (R u38 Z2751 38) 62),(R (R Z7402 u16 16) u80 80),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨Z491,Z4510,Z491,Z491⟩,⟨Z1375,Z5433,Z1375,Z1375⟩,⟨Z2188,Z6668,Z2188,Z2188⟩,⟨Z3012,Z7495,Z3012,Z3012⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4781 u60 60) u72 72) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1492 93),Z5658,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6863,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3393,(R Z7786 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R (R Z5018 u60 60) u76 76) u124 124),Z1023,Z1023⟩,⟨(R Z1788 u39 39),(R (R Z6110 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),Z7204,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z4152,Z247,Z247⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5262,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6376,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2813 u39 39),(R (R Z7421 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z519,(R (R Z4663 u60 60) u124 124),Z519,Z519⟩,⟨Z1401,(R (R Z5500 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2223,(R Z6747 u64 64),Z2223,Z2223⟩,⟨Z3051,Z7528,Z3051,Z3051⟩⟩,⟨⟨Z830,(R Z4819 u72 72),Z830,Z830⟩,⟨(R u93 Z1527 93),Z5716,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z6918,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5083,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1824 40),Z6224,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2649 u60 60),(R (R Z7293 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z314,Z4254,Z314,Z314⟩,⟨Z1321,Z5335,Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z6440,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2870 88),(R (R Z7451 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4735 u72 72) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1419,Z5541,Z1419,Z1419⟩,⟨Z2251,(R (R Z6786 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3258,Z7559,Z3258,Z3258⟩⟩,⟨⟨Z920,(R (R (R Z4856 u60 60) u72 72) u124 124),Z920,Z920⟩,⟨(R u29 Z1569 29),(R (R Z5844 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),Z6950,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1133 88),Z5133,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1847,(R (R Z6298 u16 16) u80 80),Z1847,Z1847⟩,⟨(R Z2680 u124 124),Z7316,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4402,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1349,Z5377,Z1349,Z1349⟩,⟨Z2171,Z6564,Z2171,Z2171⟩,⟨Z2942,(R (R Z7477 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z591 u16 16),(R Z4757 u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5598,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2303 45),Z6812,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3320,Z7698,Z3320,Z3320⟩⟩,⟨⟨Z957,(R Z4921 u76 76),Z957,Z957⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5970 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,(R Z4941 u76 76),Z967,Z967⟩,⟨Z1645,Z5980,Z1645,Z1645⟩,⟨(R u49 Z2523 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z152,Z3879,Z152,Z152⟩,⟨Z1146,Z5150,Z1146,Z1146⟩,⟨Z1858,(R (R Z6310 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z7347,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4419,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z5400 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2177,Z6588,Z2177,Z2177⟩,⟨(R Z2970 u60 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4767 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z5610,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6830,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3331,(R Z7722 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,(R (R (R Z4988 u60 60) u76 76) u124 124),Z1005,Z1005⟩,⟨Z1753,(R (R Z6044 u16 16) u80 80),Z1753,Z1753⟩,⟨(R u113 Z2557 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4065 u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1200,Z5224,Z1200,Z1200⟩,⟨(R u40 (R u38 Z1936 38) 40),(R (R Z6342 u16 16) u80 80),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R Z2782 u126 126),(R (R Z7408 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z504,(R (R Z4542 u60 60) u124 124),Z504,Z504⟩,⟨Z1383,(R (R Z5451 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2199,Z6696,Z2199,Z2199⟩,⟨Z3038,Z7515,Z3038,Z3038⟩⟩,⟨⟨(R Z745 u16 16),(R Z4789 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1500,Z5671,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z6873 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,(R Z7831 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,(R (R (R Z5051 u60 60) u76 76) u124 124),Z1029,Z1029⟩,⟨(R u103 Z1798 103),Z6164,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2604 113),Z7245,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,(R (R Z4180 u60 60) u124 124),Z281,Z281⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5298,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6392,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z2822,(R (R Z7438 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z550,(R (R Z4683 u60 60) u124 124),Z550,Z550⟩,⟨Z1407,Z5517,Z1407,Z1407⟩,⟨Z2236,(R (R Z6764 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7534,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4828 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R (R Z6937 u16 16) u80 80),Z2435,Z2435⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z5104,Z1095,Z1095⟩,⟨(R u40 Z1829 40),Z6240,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2654 u60 60),(R (R Z7301 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4303 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1328,Z5345,Z1328,Z1328⟩,⟨Z2136,Z6508,Z2136,Z2136⟩,⟨(R u88 Z2879 88),(R (R Z7457 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z573,(R (R Z4741 u72 72) u76 76),Z573,Z573⟩,⟨Z1430,(R (R Z5574 u60 60) u124 124),Z1430,Z1430⟩,⟨(R Z2266 u60 60),(R (R Z6791 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3299,(R Z7587 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z929,(R Z4885 u72 72),Z929,Z929⟩,⟨(R u93 Z1590 93),Z5859,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6956,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R (R (R Z4949 u60 60) u76 76) u124 124),Z985,Z985⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5996,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z7086,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1167,(R (R Z5180 u60 60) u124 124),Z1167,Z1167⟩,⟨(R Z1865 u104 104),(R (R Z6316 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2734,(R Z7369 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z459,(R (R Z4459 u60 60) u124 124),Z459,Z459⟩,⟨Z1359,Z5408,Z1359,Z1359⟩,⟨Z2181,Z6636,Z2181,Z2181⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7486 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4771 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),Z5639,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6841,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R Z7732 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1016 88),(R Z4997 u76 76),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1760 u102 102),Z6062,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2576 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z218,(R (R (R Z4111 u60 60) u76 76) u124 124),Z218,Z218⟩,⟨(R u88 Z1232 88),(R (R Z5232 u60 60) u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u103 Z2015 103),Z6350,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2787,(R (R Z7413 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4578 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1389,Z5472,Z1389,Z1389⟩,⟨Z2210,Z6718,Z2210,Z2210⟩,⟨Z3044,Z7519,Z3044,Z3044⟩⟩,⟨⟨Z767,(R Z4802 u72 72),Z767,Z767⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5698,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2395 45),(R Z6883 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,(R Z7842 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1034 88),Z5063,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1815,Z6184,Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z7253,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4206,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1286 93),Z5303,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6412,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u103 Z2833 103),(R (R Z7442 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z556,(R (R Z4700 u60 60) u124 124),Z556,Z556⟩,⟨Z1411,Z5527,Z1411,Z1411⟩,⟨Z2240,Z6777,Z2240,Z2240⟩,⟨(R (R Z3233 u61 61) u64 64),Z7547,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z883,(R Z4837 u72 72),Z883,Z883⟩,⟨(R u29 Z1556 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u104 104),(R (R Z6942 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1119 u24 24),(R (R Z5112 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1833,Z6260,Z1833,Z1833⟩,⟨Z2670,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z345 103),Z4342,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1337,Z5358,Z1337,Z1337⟩,⟨Z2156,Z6520,Z2156,Z2156⟩,⟨Z2893,(R (R Z7468 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z580,(R (R (R (R Z4748 u60 60) u72 72) u76 76) u124 124),Z580,Z580⟩,⟨Z1441,(R (R Z5581 u60 60) u124 124),Z1441,Z1441⟩,⟨Z2279,Z6799,Z2279,Z2279⟩,⟨(R (R Z3312 u124 124) u126 126),Z7620,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z933,(R (R (R Z4895 u60 60) u72 72) u124 124),Z933,Z933⟩,⟨(R u93 Z1594 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z7022,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,(R (R (R Z4963 u60 60) u76 76) u124 124),Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6012,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z7158,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z165,(R (R Z3963 u60 60) u124 124),Z165,Z165⟩,⟨(R Z1173 u24 24),(R (R Z5191 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1870 u104 104),(R (R Z6329 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u62 (R u38 Z2748 38) 62),(R (R Z7398 u16 16) u80 80),(R u62 (R u38 Z2748 38) 62),(R u62 (R u38 Z2748 38) 62)⟩⟩,⟨⟨Z475,(R (R Z4502 u60 60) u124 124),Z475,Z475⟩,⟨Z1369,(R (R Z5416 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2185,Z6656,Z2185,Z2185⟩,⟨(R (R Z2998 u124 124) u126 126),Z7491,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z714,(R Z4777 u72 72),Z714,Z714⟩,⟨(R u93 Z1489 93),Z5649,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6849,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3368,(R Z7758 u64 64),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1020 88),(R (R (R Z5009 u60 60) u76 76) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1765,Z6092,Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4134,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1240 88),(R (R Z5244 u60 60) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u103 Z2021 103),Z6364,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2808 u39 39),(R (R Z7418 u16 16) u80 80),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z513,Z4658,Z513,Z513⟩,⟨Z1393,(R (R Z5496 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2214,Z6726,Z2214,Z2214⟩,⟨(R Z3048 u124 124),Z7525,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4810 u60 60) u72 72) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),Z5704,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),Z6907,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3456⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,⟨(R u29 Z1044 29),Z5073,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z6212,Z1821,Z1821⟩,⟨Z2626,Z7278,Z2626,Z2626⟩⟩,⟨⟨Z302,(R (R Z4242 u60 60) u124 124),Z302,Z302⟩,⟨Z1304,(R (R Z5311 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z6428,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2843 40),(R (R Z7447 u16 16) u80 80),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4727 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1415,Z5536,Z1415,Z1415⟩,⟨Z2246,(R (R Z6782 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3242,Z7554,Z3242,Z3242⟩⟩,⟨⟨Z906,(R Z4852 u72 72),Z906,Z906⟩,⟨(R u29 Z1566 29),Z5785,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6946,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1125 88),Z5122,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u40 Z1837 40),Z6284,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2677,Z7311,Z2677,Z2677⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4359 u60 60) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1346,Z5368,Z1346,Z1346⟩,⟨Z2165,Z6544,Z2165,Z2165⟩,⟨(R u113 Z2927 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4753 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5593,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6807,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7690,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z944,(R Z4911 u76 76),Z944,Z944⟩,⟨(R (R Z1628 u24 24) u64 64),Z5960,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,(R Z4979 u76 76),Z998,Z998⟩,⟨Z1712,(R Z6028 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z7182,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z183,(R (R (R Z4038 u60 60) u72 72) u124 124),Z183,Z183⟩,⟨(R u88 Z1180 88),Z5211,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R (R Z6336 u16 16) u80 80),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u62 (R u38 Z2754 38) 62),(R (R Z7404 u16 16) u80 80),(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨Z492,Z4511,Z492,Z492⟩,⟨Z1378,Z5438,Z1378,Z1378⟩,⟨Z2189,(R Z6672 u64 64),Z2189,Z2189⟩,⟨Z3016,Z7496,Z3016,Z3016⟩⟩,⟨⟨(R Z720 u80 80),(R Z4783 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6864,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3394,(R Z7795 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,(R (R (R Z5039 u60 60) u76 76) u124 124),Z1024,Z1024⟩,⟨Z1789,(R (R Z6112 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z7205,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z261,Z4162,Z261,Z261⟩,⟨(R u88 Z1249 88),Z5263,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6378,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2815,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z522,Z4670,Z522,Z522⟩,⟨Z1402,Z5502,Z1402,Z1402⟩,⟨Z2224,(R (R Z6749 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7529,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4821 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5733,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1825 40),Z6228,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2650 u60 60),(R (R Z7294 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z322 u39 39),Z4258,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1322,(R (R Z5337 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6444,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2871,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z564,(R (R Z4737 u72 72) u76 76),Z564,Z564⟩,⟨Z1421,(R (R Z5548 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2253,(R (R Z6787 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3260,(R Z7560 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z923,(R Z4858 u72 72),Z923,Z923⟩,⟨(R u93 Z1580 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6952,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1134 88),(R (R Z5135 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1848,(R (R Z6300 u16 16) u80 80),Z1848,Z1848⟩,⟨Z2681,Z7318,Z2681,Z2681⟩⟩,⟨⟨Z406,Z4407,Z406,Z406⟩,⟨Z1350,Z5378,Z1350,Z1350⟩,⟨Z2173,Z6573,Z2173,Z2173⟩,⟨Z2946,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4758 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),Z5601,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6813,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3321,Z7702,Z3321,Z3321⟩⟩,⟨⟨Z958,(R Z4932 u76 76),Z958,Z958⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5972 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z979,(R Z4942 u76 76),Z979,Z979⟩,⟨(R u88 Z1647 88),Z5986,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2524 49),Z7082,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z158,Z3880,Z158,Z158⟩,⟨Z1148,(R (R Z5154 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1859,(R (R Z6312 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2719 113),Z7350,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4430,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5402,Z1356,Z1356⟩,⟨Z2178,Z6592,Z2178,Z2178⟩,⟨Z2982,(R (R Z7483 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4768 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6832,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,Z7724,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,(R Z4991 u76 76),Z1009,Z1009⟩,⟨Z1754,Z6046,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4070 u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u88 Z1228 88),Z5229,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R (R Z6344 u16 16) u80 80),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7409 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z505,(R (R Z4543 u60 60) u124 124),Z505,Z505⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨Z2205,Z6704,Z2205,Z2205⟩,⟨Z3041,Z7516,Z3041,Z3041⟩⟩,⟨⟨(R Z746 u16 16),(R Z4792 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6874,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3433,Z7833,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,(R (R (R Z5055 u60 60) u76 76) u124 124),Z1030,Z1030⟩,⟨Z1800,(R (R Z6174 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R Z7247 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z290,Z4190,Z290,Z290⟩,⟨Z1254,Z5299,Z1254,Z1254⟩,⟨(R u40 (R u38 Z2042 38) 40),Z6396,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u103 Z2823 103),(R (R Z7439 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z551,(R (R Z4697 u60 60) u124 124),Z551,Z551⟩,⟨Z1408,(R (R Z5518 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2237,Z6766,Z2237,Z2237⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7535,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4831 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z5746,Z1553,Z1553⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6939 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,Z5109,Z1114,Z1114⟩,⟨(R u40 Z1830 40),Z6244,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2660,(R (R Z7302 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z342 103),Z4310,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1330,Z5347,Z1330,Z1330⟩,⟨Z2150,Z6510,Z2150,Z2150⟩,⟨(R u88 Z2881 88),(R (R Z7458 u16 16) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z574,(R (R Z4744 u72 72) u76 76),Z574,Z574⟩,⟨(R Z1437 u60 60),Z5577,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2269,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2269,Z2269⟩,⟨Z3300,(R Z7604 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z930,(R (R (R Z4886 u60 60) u72 72) u124 124),Z930,Z930⟩,⟨(R u93 Z1591 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6957,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R Z4955 u76 76),Z986,Z986⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6004,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z7088,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z162,Z3884,Z162,Z162⟩,⟨(R Z1169 u24 24),(R (R Z5184 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1866 u104 104),(R (R Z6324 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 (R u38 Z2742 38) 62),Z7383,(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨Z471,Z4467,Z471,Z471⟩,⟨Z1360,(R (R Z5409 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2182,Z6640,Z2182,Z2182⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4772 u72 72),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1486 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6842,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R Z7740 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1017,(R (R (R Z4999 u60 60) u76 76) u124 124),Z1017,Z1017⟩,⟨(R Z1761 u102 102),Z6068,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2577 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4118 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1234 88),Z5234,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u103 Z2016 103),Z6352,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2791,(R (R Z7414 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4579 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1390,Z5489,Z1390,Z1390⟩,⟨Z2211,Z6721,Z2211,Z2211⟩,⟨Z3045,Z7520,Z3045,Z3045⟩⟩,⟨⟨Z768,(R Z4803 u72 72),Z768,Z768⟩,⟨(R u29 Z1505 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3452,(R Z7851 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1035,Z5068,Z1035,Z1035⟩,⟨Z1818,Z6192,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z7259,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4210,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u93 Z1287 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6416,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2835,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z557,(R (R Z4710 u60 60) u124 124),Z557,Z557⟩,⟨Z1412,Z5528,Z1412,Z1412⟩,⟨Z2241,(R Z6778 u64 64),Z2241,Z2241⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7551 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z894,(R Z4838 u72 72),Z894,Z894⟩,⟨(R u29 Z1557 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6943 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3855,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1120,Z5114,Z1120,Z1120⟩,⟨Z1834,Z6268,Z1834,Z1834⟩,⟨Z2673,Z7307,Z2673,Z2673⟩⟩,⟨⟨(R u103 Z346 103),Z4345,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1341,Z5359,Z1341,Z1341⟩,⟨(R Z2158 u46 46),Z6524,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u49 Z2895 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z581,(R (R Z4750 u72 72) u76 76),Z581,Z581⟩,⟨Z1444,(R (R Z5585 u60 60) u124 124),Z1444,Z1444⟩,⟨(R Z2289 u124 124),Z6800,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7622 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z934,(R (R (R Z4898 u60 60) u72 72) u124 124),Z934,Z934⟩,⟨(R u93 Z1595 93),Z5874,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,(R Z4968 u76 76),Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6016,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7162 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z166,(R Z3980 u72 72),Z166,Z166⟩,⟨(R u88 Z1175 88),Z5193,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1871,(R (R Z6330 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u62 Z2749 62),(R (R Z7400 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z478,(R (R Z4503 u60 60) u124 124),Z478,Z478⟩,⟨Z1370,Z5425,Z1370,Z1370⟩,⟨Z2186,Z6660,Z2186,Z2186⟩,⟨Z2999,Z7492,Z2999,Z2999⟩⟩,⟨⟨Z715,(R Z4778 u72 72),Z715,Z715⟩,⟨(R u93 Z1490 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6850,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,Z7776,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1021 88),(R Z5014 u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1786 u39 39),Z6096,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2587 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1242 88),Z5253,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2022 103),Z6366,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2809,(R (R Z7419 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z516,(R (R Z4661 u60 60) u124 124),Z516,Z516⟩,⟨Z1394,Z5498,Z1394,Z1394⟩,⟨Z2217,(R (R Z6733 u16 16) u80 80),Z2217,Z2217⟩,⟨(R Z3049 u124 124),Z7526,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4812 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5706 u60 60) u124 124),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2412 109),Z6911,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1057 29),Z5075,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1822,Z6216,Z1822,Z1822⟩,⟨Z2628,Z7280,Z2628,Z2628⟩⟩,⟨⟨Z305,(R (R Z4243 u60 60) u124 124),Z305,Z305⟩,⟨Z1307,Z5322,Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z6432,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u40 Z2846 40),(R (R Z7448 u16 16) u80 80),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4733 u72 72) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1416,Z5537,Z1416,Z1416⟩,⟨Z2247,(R (R Z6783 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3244,Z7555,Z3244,Z3244⟩⟩,⟨⟨Z907,(R Z4853 u72 72),Z907,Z907⟩,⟨(R u29 Z1567 29),(R (R Z5787 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6948,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R (R Z5124 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1838,Z6288,Z1838,Z1838⟩,⟨(R Z2678 u124 124),Z7313,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u40 Z360 40),Z4367,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1347,(R (R Z5370 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2166,Z6548,Z2166,Z2166⟩,⟨(R u113 Z2933 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4754 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5594,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6809,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3318,Z7691,Z3318,Z3318⟩⟩,⟨⟨Z945,(R Z4916 u76 76),Z945,Z945⟩,⟨(R (R Z1629 u16 16) u64 64),Z5964,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,(R Z4980 u76 76),Z999,Z999⟩,⟨(R u38 Z1723 38),Z6036,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2554 113),(R Z7187 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R (R Z4039 u60 60) u72 72) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u88 Z1181 88),Z5216,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R (R Z6338 u16 16) u80 80),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2764,(R (R Z7405 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z495,Z4527,Z495,Z495⟩,⟨Z1380,(R (R Z5440 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2192,Z6676,Z2192,Z2192⟩,⟨Z3018,Z7498,Z3018,Z3018⟩⟩,⟨⟨(R Z721 u80 80),(R Z4784 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),Z5665,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R Z6868 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3395,(R Z7796 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1026 88),(R (R (R Z5044 u60 60) u76 76) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1791 u39 39),Z6120,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2591 49),Z7209,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4176,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z5265 u60 60) u124 124),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6380,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z7434 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z531,Z4677,Z531,Z531⟩,⟨Z1404,(R (R Z5503 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2225,Z6751,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7530 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4822 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z5088,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,(R (R Z6234 u16 16) u80 80),Z1826,Z1826⟩,⟨Z2651,(R (R Z7296 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z323 u39 39),Z4266,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1323,Z5340,Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R Z6448 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2873 88),(R (R Z7454 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z567,(R (R Z4738 u72 72) u76 76),Z567,Z567⟩,⟨Z1424,Z5550,Z1424,Z1424⟩,⟨Z2255,(R (R Z6788 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3261,(R Z7565 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z924,(R Z4864 u72 72),Z924,Z924⟩,⟨(R u93 Z1581 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z6953,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3531⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,⟨(R u88 Z1135 88),Z5141,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1852,(R (R Z6305 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R Z7319 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4410 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,(R (R Z5379 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2174,Z6576,Z2174,Z2174⟩,⟨(R u62 Z2953 62),(R (R Z7479 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4761 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),Z5603,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6815,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3325,(R Z7704 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z959,(R (R (R Z4934 u60 60) u76 76) u124 124),Z959,Z959⟩,⟨(R u88 Z1637 88),Z5974,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2519 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z983,(R Z4946 u76 76),Z983,Z983⟩,⟨(R u88 Z1650 88),Z5988,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2525 49),Z7084,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z159,Z3881,Z159,Z159⟩,⟨Z1160,(R (R Z5175 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1860,(R (R Z6313 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2726 113),(R Z7352 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4442,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z5403,Z1357,Z1357⟩,⟨Z2179,Z6596,Z2179,Z2179⟩,⟨Z2992,(R (R Z7484 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4769 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5616,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2317 109),Z6833,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,Z7727,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1010 u24 24),(R Z4992 u76 76),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1758,Z6048,Z1758,Z1758⟩,⟨Z2574,(R (R Z7193 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4094 u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u88 Z1229 88),Z5230,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z506 u76 76),Z4551,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1385,(R (R Z5461 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2207,(R Z6712 u64 64),Z2207,Z2207⟩,⟨Z3042,Z7517,Z3042,Z3042⟩⟩,⟨⟨(R Z747 u16 16),(R Z4794 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z5694,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6875,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3434,Z7834,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1032 88),Z5058,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u103 Z1808 103),(R (R Z6176 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2612 113),Z7248,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4194,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z6406,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u103 Z2827 103),(R (R Z7440 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z554,(R (R Z4698 u60 60) u124 124),Z554,Z554⟩,⟨Z1409,Z5521,Z1409,Z1409⟩,⟨Z2238,Z6768,Z2238,Z2238⟩,⟨Z3211,Z7537,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4834 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2467,(R (R Z6940 u16 16) u80 80),Z2467,Z2467⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1116 u24 24),Z5110,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u40 Z1831 40),Z6252,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2666,(R (R Z7304 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z343,Z4314,Z343,Z343⟩,⟨Z1335,(R (R Z5349 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2151,Z6512,Z2151,Z2151⟩,⟨(R u88 Z2884 88),(R (R Z7459 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z575,(R (R Z4745 u72 72) u76 76),Z575,Z575⟩,⟨(R Z1439 u60 60),(R (R Z5578 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2270,Z6793,Z2270,Z2270⟩,⟨Z3310,Z7612,Z3310,Z3310⟩⟩,⟨⟨Z931,(R Z4888 u72 72),Z931,Z931⟩,⟨(R u93 Z1592 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),(R Z6958 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,(R Z4956 u76 76),Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6006,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z7092,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z163,Z3885,Z163,Z163⟩,⟨(R Z1171 u24 24),Z5186,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1867 u104 104),(R (R Z6326 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 Z2743 62),(R Z7387 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z472,Z4474,Z472,Z472⟩,⟨Z1362,Z5411,Z1362,Z1362⟩,⟨Z2183,Z6644,Z2183,Z2183⟩,⟨(R Z2996 u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4773 u72 72),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1487 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6843,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,Z7748,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,(R Z5005 u76 76),Z1018,Z1018⟩,⟨Z1762,Z6080,Z1762,Z1762⟩,⟨(R u49 Z2578 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4122,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1236 88),Z5242,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 Z2019 103),Z6358,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2796,(R (R Z7416 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4580 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1391,(R (R Z5491 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2212,Z6724,Z2212,Z2212⟩,⟨(R Z3046 u124 124),Z7522,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4806 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1506 29),Z5701,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1039,Z5069,Z1039,Z1039⟩,⟨(R u40 Z1819 40),Z6200,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2616 113),(R Z7264 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4226,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u93 Z1292 93),Z5306,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2050 40),Z6424,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2840,(R (R Z7444 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z558,(R (R Z4711 u60 60) u124 124),Z558,Z558⟩,⟨Z1413,(R (R Z5529 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2242,(R (R Z6779 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R Z3235 u61 61) u64 64),Z7552,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z904,(R Z4844 u72 72),Z904,Z904⟩,⟨(R u29 Z1564 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2484 u80 80),(R (R Z6944 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3856,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1122 88),Z5116,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u40 Z1835 40),Z6272,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2675 u124 124),Z7309,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z347 u72 72),Z4355,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1344,(R (R Z5360 u60 60) u124 124),Z1344,Z1344⟩,⟨(R Z2159 u46 46),Z6528,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u49 Z2908 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z585,(R Z4751 u72 72),Z585,Z585⟩,⟨Z1450,Z5587,Z1450,Z1450⟩,⟨(R (R Z2291 u76 76) u124 124),Z6801,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3314 u126 126),(R Z7631 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z936,(R (R (R Z4902 u60 60) u72 72) u124 124),Z936,Z936⟩,⟨Z1606,Z5938,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,(R Z4974 u76 76),Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6020,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z167,(R Z3982 u72 72),Z167,Z167⟩,⟨(R u88 Z1177 88),Z5203,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6332 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u38 Z2750 38),(R (R Z7401 u16 16) u80 80),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z483,(R (R Z4504 u60 60) u124 124),Z483,Z483⟩,⟨Z1374,(R (R Z5428 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2187,Z6664,Z2187,Z2187⟩,⟨Z3011,Z7494,Z3011,Z3011⟩⟩,⟨⟨(R Z718 u80 80),(R Z4780 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),Z5653,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R Z6855 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3392,(R Z7781 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1022 88),(R Z5016 u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1787 u39 39),(R Z6100 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2588 49),Z7202,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z4142,Z244,Z244⟩,⟨(R u88 Z1245 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6368,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z7420 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z518,(R (R Z4662 u60 60) u124 124),Z518,Z518⟩,⟨Z1396,Z5499,Z1396,Z1396⟩,⟨Z2220,Z6743,Z2220,Z2220⟩,⟨(R Z3050 u124 124),Z7527,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z776,(R Z4815 u72 72),Z776,Z776⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5714 u60 60) u124 124),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6917 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z5081,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1823 40),Z6220,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2647,(R Z7282 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z308,Z4250,Z308,Z308⟩,⟨Z1316,Z5330,Z1316,Z1316⟩,⟨(R u109 Z2115 109),Z6436,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u40 Z2852 40),(R (R Z7450 u16 16) u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4734 u72 72) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1418,(R (R Z5539 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2249,(R (R Z6784 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3255,Z7557,Z3255,Z3255⟩⟩,⟨⟨Z908,(R Z4854 u72 72),Z908,Z908⟩,⟨(R u29 Z1568 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),Z6949,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1132 88),Z5128,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1846,(R (R Z6296 u16 16) u80 80),Z1846,Z1846⟩,⟨(R Z2679 u124 124),Z7314,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u40 Z366 40),Z4378,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1348,Z5375,Z1348,Z1348⟩,⟨Z2170,Z6552,Z2170,Z2170⟩,⟨(R u113 Z2934 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4755 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5595 u60 60) u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2302 45),Z6811,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3319,(R Z7696 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z953,(R (R (R Z4918 u60 60) u76 76) u124 124),Z953,Z953⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5968,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R Z4981 u76 76),Z1003,Z1003⟩,⟨Z1736,(R (R Z6041 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4040 u60 60) u72 72) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1184 88),Z5217,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R (R Z6340 u16 16) u80 80),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2773,(R (R Z7406 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z502,Z4531,Z502,Z502⟩,⟨Z1381,Z5443,Z1381,Z1381⟩,⟨Z2197,Z6680,Z2197,Z2197⟩,⟨(R Z3023 u60 60),Z7512,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z722,(R Z4787 u72 72),Z722,Z722⟩,⟨(R u93 Z1498 93),Z5666,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z6869,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3417,Z7818,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1027 88),(R (R (R Z5048 u60 60) u76 76) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u103 Z1796 103),Z6136,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2602 113),Z7221,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4178 u60 60) u124 124),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5274 u60 60) u124 124),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6384,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2819 103),(R (R Z7435 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z533,Z4679,Z533,Z533⟩,⟨Z1405,(R (R Z5507 u60 60) u124 124),Z1405,Z1405⟩,⟨Z2229,Z6759,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7532,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4823 u60 60) u72 72) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z5096,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,(R (R Z6236 u16 16) u80 80),Z1827,Z1827⟩,⟨(R Z2652 u60 60),(R (R Z7298 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z325 u39 39),Z4275,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1325,Z5341,Z1325,Z1325⟩,⟨(R u109 Z2128 109),Z6496,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2875 88),(R (R Z7455 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z568,(R (R Z4739 u72 72) u76 76),Z568,Z568⟩,⟨Z1425,(R (R Z5569 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2257,(R (R Z6789 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3263,Z7581,Z3263,Z3263⟩⟩,⟨⟨Z926,(R (R (R Z4865 u60 60) u72 72) u124 124),Z926,Z926⟩,⟨(R u93 Z1582 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),Z6954,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3533⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R u88 Z1137 88),Z5143,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1853,(R (R Z6308 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u49 Z2694 49),Z7323,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4411 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5381,Z1353,Z1353⟩,⟨Z2175,Z6580,Z2175,Z2175⟩,⟨(R u62 Z2964 62),(R (R Z7480 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4764 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1470 29),Z5604,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z6817 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,Z7712,Z3327,Z3327⟩⟩,⟨⟨Z960,(R Z4939 u76 76),Z960,Z960⟩,⟨(R u88 Z1641 88),Z5976,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2521 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30925 ok30925)
