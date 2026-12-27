import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s40057 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 8707908114877520871436) (lf 57349)) (node (lf 1360147563759878158) (lf 1135007169977540662) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 44535388905489) (lf 1135039055815114792) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114734831) (lf 9371909876321398472788) (lf 17114734831) (lf 17114734831))) (node (node (lf 40133315338245) (lf 3211631) (lf 7231862349700968775702) (lf 40133315338245)) (node (lf 31339772796951) (lf 1135019264605519939) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549287205854937160) (lf 9372080991117006307372) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13724936101522781798484) (lf 138001863180308) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691175955) (lf 116561319460880) (lf 1062939679261392932) (lf 3691175955)) (node (lf 16980091053) (lf 954857684640038928) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 918833285130879028) (lf 1876163) (lf 1876163)) (node (lf 2056427) (lf 1130534360702631992) (lf 2056427) (lf 2056427))) (node (node (lf 127005875364007) (lf 1144008874291871788) (lf 7674728341350577111096) (lf 127005875364007)) (node (lf 57729259970569) (lf 1135024762163740688) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 918844280247222336) (lf 16175145189) (lf 16175145189)) (node (lf 3375377) (lf 8560036922513145774088) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335431) (lf 3342667) (lf 6789149494732342476814) (lf 1335431)) (node (lf 8781442908838841073806) (lf 6442975267) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 7527082324569524437036) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992464) (lf 9372081028500401651824) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624254603) (lf 3211639) (lf 9076861016248450646038) (lf 13624254603)) (node (lf 135802102669479) (lf 1144030866671910996) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 8855256906177794457646) (lf 2056415) (lf 2056415)) (node (lf 139104664330421) (lf 137998776336406) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12349259912) (lf 139646432993296) (lf 140749300875302) (lf 12349259912)) (node (lf 1614019) (lf 1144009971319816208) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 8855355988668131672116) (lf 7047258149) (lf 7047258149)) (node (lf 1720444884832141406) (lf 16845045830) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 57727112224777) (lf 95668451147822) (lf 1044942872669372484) (lf 57727112224777)) (node (lf 7181279307) (lf 95663954444328) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 1135023662652096576) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490079) (lf 1153022668803866632) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 9076861011850404134926) (lf 2483200005)) (node (lf 12148170899) (lf 918844288233209928) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 900814488306450476) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 1130534357481406472) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1171471) (lf 3383707) (lf 1062946280089419812) (lf 1171471)) (node (lf 1405154423445291048) (lf 131948912312387) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1810637) (lf 9371846805035894243374) (lf 1810637) (lf 1810637)) (node (lf 17114783975) (lf 1130537657895387172) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 116561319460904) (lf 1071957878195994680) (lf 1368227)) (node (lf 125907840344261) (lf 100062001020944) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 9372026952319524274228) (lf 15369543845) (lf 15369543845)) (node (lf 17249067261) (lf 138004682096728) (lf 17249067261) (lf 17249067261))) (node (node (lf 11745452171) (lf 918833290969448500) (lf 1044949469739221062) (lf 11745452171)) (node (lf 59928551661581) (lf 1135007169977434152) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 9371864833728054919240) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309867) (lf 1098953083654438920) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 101159767834644) (lf 1543626759)) (node (lf 93089501971846011145191444) (lf 954875276826345507) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 9298077842039919706156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679219) (lf 1130537656284774412) (lf 7852679219) (lf 7852679219))) (node (node (lf 1225023080250851340) (lf 95668450738192) (lf 1153029267752779812) (lf 1225023080250851340)) (node (lf 2056383) (lf 1144052852273938499) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 1080959575597514798) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17248985321) (lf 138001864065092) (lf 17248985321) (lf 17248985321))) (node (node (lf 125906229502117) (lf 94568939257900) (lf 1107999869354557520) (lf 125906229502117)) (node (lf 1646665) (lf 1080973869248479248) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 918834385984782390) (lf 16577847527) (lf 16577847527)) (node (lf 3416479) (lf 140754334629998) (lf 3416479) (lf 3416479))) (node (node (lf 97318390243469) (lf 1144021519816441908) (lf 140753461166168) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 963882476215304232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 8855392030659290234956) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3424567) (lf 8560027917512914272268) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 6051207674188580175886) (lf 155655)) (node (lf 105015240155303) (lf 109955995164736) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192777) (lf 783720897457799212) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 9298239993616737894484) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9740205152082650513412) (lf 3342703) (lf 8560027923010472411158) (lf 9740205152082650513412)) (node (lf 30239992635415) (lf 1144026468625399884) (lf 30239992635415) (lf 30239992635415)) (node (lf 761931) (lf 7822230230848925761582) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 138004279394324) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838921751) (lf 117660831105040) (lf 140748494929956) (lf 5838921751)) (node (lf 17114325167) (lf 1135001672419213328) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 1080962874132135988) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675216444) (lf 107760394485828) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1035927981531652258) (lf 95661806960675) (lf 1098979471933358136) (lf 1035927981531652258)) (node (lf 57730333745161) (lf 139646433230864) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 1080973869248479296) (lf 1925227) (lf 1925227)) (node (lf 3490065) (lf 96766150623240) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3490125) (lf 96766553276430) (lf 1597579)) (node (lf 132503030849709) (lf 131948912050211) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 8855247897879028072492) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921232) (lf 1130485978969063432) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 24740152582155) (lf 3342711) (lf 747687702794911780) (lf 24740152582155)) (node (lf 135801968320663) (lf 117660831187030) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967398977738) (lf 918829986595995694) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975260759) (lf 1130537656955863062) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14765490316) (lf 98966985670696) (lf 936839987327451174) (lf 14765490316)) (node (lf 46734412161093) (lf 918833285130780688) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 954862083492184116) (lf 7852564549) (lf 7852564549)) (node (lf 141304358953183) (lf 138005084799046) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10920940888539839889416) (lf 1135002771930857507) (lf 8707800059272789360708) (lf 10920940888539839889416)) (node (lf 15772262603) (lf 918833285130780712) (lf 15772262603) (lf 15772262603)) (node (lf 62129722662957) (lf 1135024762163740736) (lf 62129722662957) (lf 62129722662957)) (node (lf 3260709) (lf 8560172030501967134728) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 828752495148040212) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 963880282359513160) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364932) (lf 94564442964012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057660081) (lf 1130481581190922252) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3154255887) (lf 3539327) (lf 7231952429390097743908) (lf 3154255887)) (node (lf 1515701) (lf 138551552344160) (lf 1515701) (lf 1515701)) (node (lf 8523620447) (lf 8855355985369596788782) (lf 8523620447) (lf 8523620447)) (node (lf 16577781943) (lf 1130504672680280102) (lf 16577781943) (lf 16577781943))) (node (node (lf 29140078370853) (lf 10939531304) (lf 936856486444400708) (lf 29140078370853)) (node (lf 125908377247941) (lf 109955995140112) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986815079) (lf 954863182198341686) (lf 7986815079) (lf 7986815079)) (node (lf 141304291885296) (lf 17181925464) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 24741897609229) (lf 954870335466537012) (lf 134148203937862) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 6442975272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 9371900862525073948744) (lf 132507057823949) (lf 132507057823949)) (node (lf 3457325) (lf 1153051256106614792) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 936856480001851412) (lf 4764917767)) (node (lf 134702322573477) (lf 963882481382768716) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 8855392013067104190508) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 738668412469018638) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422740499) (lf 100060054863888) (lf 1062939679261245476) (lf 3422740499)) (node (lf 1126004373065187498) (lf 112155286634512) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 843877) (lf 9372026949020989390894) (lf 843877) (lf 843877)) (node (lf 140753999134952) (lf 138004279984232) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1026915284114751620) (lf 954857684640227372) (lf 130853695766616) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 963882476215304208) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227497) (lf 954863183003811894) (lf 62129454227497) (lf 62129454227497)) (node (lf 3514795) (lf 792710509358055432) (lf 3514795) (lf 3514795))) (node (node (lf 103915460010125) (lf 900827140072210486) (lf 9076897092324469669996) (lf 103915460010125)) (node (lf 14966988943) (lf 1144026463994478632) (lf 14966988943) (lf 14966988943)) (node (lf 69826572574827) (lf 8855401037858544992332) (lf 69826572574827) (lf 69826572574827)) (node (lf 3277113) (lf 828759097855115276) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 792723703900438542) (lf 77978150488493595035746308)) (node (lf 131404458762415) (lf 112155286855744) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716465226405969936) (lf 7895990184446622285868) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040911023) (lf 1135024762163822678) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960357789828) (lf 3482023) (lf 1153011674626949142) (lf 109960357789828)) (node (lf 11437233557518980268054) (lf 116561319559252) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 680011) (lf 9297969756748374245422) (lf 680011) (lf 680011)) (node (lf 16980549861) (lf 138005219033108) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 131948911812624) (lf 882802295128490022) (lf 12282159239)) (node (lf 175926223011896) (lf 95661806960656) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925283) (lf 7822320306140008218676) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345131228) (lf 1130531062973005892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31338833174565) (lf 900815587817930787) (lf 1098979471933505592) (lf 31338833174565)) (node (lf 128107132035209) (lf 900814488306286632) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 963882476215304256) (lf 7449960491) (lf 7449960491)) (node (lf 3277077) (lf 1062946278210371592) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1107982274886811662) (lf 1089541)) (node (lf 16107577518) (lf 138546787123235) (lf 16107577518) (lf 16107577518)) (node (lf 48933972369429) (lf 7379517379178834346028) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192107185) (lf 1130504670667014152) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 42334217674757) (lf 3375485) (lf 8707610890496253411364) (lf 42334217674757)) (node (lf 9076626847213796245654) (lf 1135024764781297750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 1080959575597252654) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162423) (lf 138000521789476) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 19193905166) (lf 10939269160) (lf 1153049059096592422) (lf 19193905166)) (node (lf 55530505150469) (lf 1080962874132037648) (lf 55530505150469) (lf 55530505150469)) (node (lf 16443580645) (lf 963869282746941492) (lf 16443580645) (lf 16443580645)) (node (lf 140204310388959) (lf 1130531063778312272) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3020251147) (lf 1144021519413788718) (lf 1062957271447437380) (lf 3020251147)) (node (lf 1679437) (lf 1080962874132037672) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 139646433230912) (lf 68726792429645) (lf 68726792429645)) (node (lf 3211559) (lf 1044909887320539144) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 90165859352596) (lf 13221601413)) (node (lf 29140480991253) (lf 109964249792584) (lf 29140480991253) (lf 29140480991253)) (node (lf 134155184283844) (lf 7527172396562072010796) (lf 134155184283844) (lf 134155184283844)) (node (lf 141303419117745) (lf 138000521592844) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11745222795) (lf 13087014947) (lf 8560118002699601379364) (lf 11745222795)) (node (lf 417835) (lf 139651063988320) (lf 417835) (lf 417835)) (node (lf 1040479) (lf 954858784957300782) (lf 1040479) (lf 1040479)) (node (lf 140204310192311) (lf 137999850078246) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 55528894308389) (lf 131954482479144) (lf 114361021104198) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 6442975248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1135007169977516086) (lf 7449927751) (lf 7449927751)) (node (lf 3219847) (lf 1130538761970434152) (lf 3219847) (lf 3219847))) (node (node (lf 11068316684945203691532) (lf 98962489499700) (lf 140753863868486) (lf 11068316684945203691532)) (node (lf 112713566560397) (lf 918844280247222312) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 1080973869248675912) (lf 132507057627309) (lf 132507057627309)) (node (lf 3440943) (lf 738667307118788620) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 1098992666072973332) (lf 11208302727)) (node (lf 846777897163571364) (lf 112161125564492) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135254360342678) (lf 8855401020266358947884) (lf 135254360342678) (lf 135254360342678)) (node (lf 16309182643) (lf 137998239318030) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801122323) (lf 13086752784) (lf 936838888352776228) (lf 46732801122323)) (node (lf 8389140541) (lf 131948911853584) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 7527091336166825705524) (lf 843843) (lf 843843)) (node (lf 140753864818872) (lf 138005219508342) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 30239724216359) (lf 94564442800163) (lf 140753059053672) (lf 30239724216359)) (node (lf 57730333745223) (lf 1144026463994478608) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040680) (lf 8855401025763917086774) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211529) (lf 792723703497785352) (lf 3211529) (lf 3211529))) (node (node (lf 8707709976289488486540) (lf 963870386754863158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122059750981774) (lf 1135023662652096552) (lf 122059750981774) (lf 122059750981774)) (node (lf 13503584177088541573222) (lf 1135019264605683788) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3506491) (lf 140749300662284) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 7674584203072756809742) (lf 1335429)) (node (lf 131404458746023) (lf 117653516058659) (lf 131404458746023) (lf 131404458746023)) (node (lf 132505178579145) (lf 9371729710346070769708) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 9372081014206750490710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885804043) (lf 3228021) (lf 1153022669743390742) (lf 2885804043)) (node (lf 11437512780695877238806) (lf 1135023662652096579) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810635) (lf 7527091332868290822190) (lf 1810635) (lf 1810635)) (node (lf 16443547829) (lf 138000521674774) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237129) (lf 138549404860432) (lf 1044931881714122790) (lf 1237129)) (node (lf 565315) (lf 963865983540641808) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 9298059832039456702516) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 1130538759554515012) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57728185999399) (lf 954858784151683107) (lf 1153052358839484472) (lf 57728185999399)) (node (lf 127556839309448) (lf 1135001672419213352) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943787) (lf 1144026463994478656) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 828737102924939272) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 9002839848374808018958) (lf 4630585349)) (node (lf 3557187603) (lf 139646432968739) (lf 3557187603) (lf 3557187603)) (node (lf 51133264076821) (lf 819749696624312364) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303419363537) (lf 74775045799944) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11610988677) (lf 3473789) (lf 96768029671460) (lf 11610988677)) (node (lf 35737953558581) (lf 1144031961552699459) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804045) (lf 7822320302841473335342) (lf 14832804045) (lf 14832804045)) (node (lf 13798732086115580952630) (lf 936838890701586468) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 319523) (lf 112155286634531) (lf 936849889374634040) (lf 319523)) (node (lf 97926681079912863791333380) (lf 900819985864507408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1080962874132398132) (lf 15906676933) (lf 15906676933)) (node (lf 9445881521099734106302) (lf 1130538760359821392) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 90068884478223274941366282) (lf 98960543318068) (lf 1153051260133146692) (lf 90068884478223274941366282)) (node (lf 59928551710789) (lf 954863182198259752) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824868412175078228012) (lf 7822338331533634011208) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3424553) (lf 8560226073697495678984) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 96768163627028) (lf 1006706695)) (node (lf 64325255864357) (lf 1135017070347386952) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 7822338316140471222316) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464106941382832) (lf 1130517865075179532) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 44531361898509) (lf 94568939094032) (lf 1153022670682914852) (lf 44531361898509)) (node (lf 1548459) (lf 1144046257687216240) (lf 1548459) (lf 1548459)) (node (lf 53332690018385) (lf 963865984212058158) (lf 53332690018385) (lf 53332690018385)) (node (lf 16577896633) (lf 1130537658029604902) (lf 16577896633) (lf 16577896633))) (node (node (lf 88255274378863047984037892) (lf 139651063988264) (lf 17181311046) (lf 88255274378863047984037892)) (node (lf 12027664485213765386246) (lf 918844280247222288) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6912794663) (lf 8855337975369133785142) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 1130538762238869612) (lf 3293443) (lf 3293443))) (node (node (lf 11068532865973856010252) (lf 1135006073083625524) (lf 1153055658985029712) (lf 11068532865973856010252)) (node (lf 130305886822541) (lf 1080973869248479272) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 9372026963314640552008) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391797) (lf 6789140486433576091660) (lf 3391797) (lf 3391797)))) (node (node (node (lf 747680011046158471) (lf 3342697) (lf 140753461166100) (lf 747680011046158471)) (node (lf 1098981675319574692) (lf 1080976071694614604) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106603593) (lf 1135001672419639340) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329415221) (lf 137999715434516) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1243039680132456466) (lf 112155286855696) (lf 9002947946860493013028) (lf 1243039680132456466)) (node (lf 12685058221) (lf 819749693805658128) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 8855256909476329340980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007731) (lf 1130517868027969592) (lf 1007731) (lf 1007731))) (node (node (lf 88859811084653856798556166) (lf 1080958476085461027) (lf 140753461706862) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 1135023662652096528) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960214593576) (lf 1144014369366736950) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3326221) (lf 8560027915313891016712) (lf 3326221) (lf 3326221))) (node (node (lf 61026049810447) (lf 107214598307894) (lf 61026049810447) (lf 61026049810447)) (node (lf 130856783528078) (lf 1135024762163740712) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192090799) (lf 9372081008709192351820) (lf 132507192090799) (lf 132507192090799)) (node (lf 3408193) (lf 1153022669072302092) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 9076861010750892507148) (lf 90117)) (node (lf 1360147563759845390) (lf 1135014320695902262) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 62128917192781) (lf 1144052852273938472) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 1080980466318442580) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 40134926016521) (lf 3244399) (lf 738672806958759958) (lf 40134926016521)) (node (lf 31339772698647) (lf 1135019269370642508) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054346977352) (lf 810743594733699118) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 13724936101522781667380) (lf 16844898324) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5838659603) (lf 117653515821072) (lf 1071946878650351652) (lf 5838659603)) (node (lf 2072765) (lf 963864884028997648) (lf 2072765) (lf 2072765)) (node (lf 1876131) (lf 954862082686713908) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 1130537659237564472) (lf 2072701) (lf 2072701))) (node (node (lf 127005338427527) (lf 1144021519279570988) (lf 882806687940509752) (lf 127005338427527)) (node (lf 57730333810761) (lf 1144031961552699408) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241481) (lf 954873077803057216) (lf 15638241481) (lf 15638241481)) (node (lf 3408145) (lf 1153012773199069192) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597575) (lf 3375437) (lf 7674593210272011567118) (lf 1597575)) (node (lf 8781505959783715651726) (lf 10939531328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309199059) (lf 7822230229749414133804) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662171752) (lf 1130480481410842632) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476787339) (lf 3252619) (lf 792724804888477732) (lf 11476787339)) (node (lf 135801968418983) (lf 117654187327523) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 9297978763947629002798) (lf 1728715) (lf 1728715)) (node (lf 134705544077493) (lf 1130531059885998102) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1548429) (lf 139651063988240) (lf 8560118003799113007142) (lf 1548429)) (node (lf 1663171) (lf 819754091852234768) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 9298077846437966217268) (lf 7852630117) (lf 7852630117)) (node (lf 1720444884832075870) (lf 138004279394374) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 57728185999369) (lf 95663954616366) (lf 140750642266180) (lf 57728185999369)) (node (lf 5167996939) (lf 1135002771930857512) (lf 5167996939) (lf 5167996939)) (node (lf 68726792478765) (lf 1144030862041055296) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522847) (lf 882780298453483528) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 738672804676943892) (lf 4630683653)) (node (lf 16308936883) (lf 954873077803057187) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 918828887084367916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 1130537656016338952) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1140973579) (lf 3408255) (lf 1098975077108449316) (lf 1140973579)) (node (lf 12416639157) (lf 131954482479200) (lf 12416639157) (lf 12416639157)) (node (lf 2072797) (lf 7822338317239982850094) (lf 2072797) (lf 2072797)) (node (lf 17114783959) (lf 1130538757407031332) (lf 17114783959) (lf 17114783959))) (node (node (lf 1400995) (lf 117653515862051) (lf 1098979475960266808) (lf 1400995)) (node (lf 112713432342661) (lf 1080963973643681808) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 9372080995515052818484) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304359002353) (lf 138005084799064) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15772016811) (lf 918833285130903604) (lf 140751447654470) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 109955995140136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 7896161336625625464904) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326251) (lf 1107960283043397640) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 936849882931986452) (lf 2617368583)) (node (lf 93091568025198314593337380) (lf 954875282128011340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 9371864818334892130348) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896947) (lf 1130538755796418572) (lf 7986896947) (lf 7986896947))) (node (node (lf 1225023080250851336) (lf 98966985670672) (lf 936838887815823396) (lf 1225023080250851336)) (node (lf 1466539) (lf 1144052856904466556) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 1135002771931267118) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17248985273) (lf 16845766726) (lf 17248985273) (lf 17248985273))) (node (node (lf 125905692565637) (lf 107213926957100) (lf 140751448440912) (lf 125905692565637)) (node (lf 44535120453701) (lf 1135017065582231568) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 8855355989767643299894) (lf 16040911015) (lf 16040911015)) (node (lf 3424517) (lf 1130538762775740532) (lf 3424517) (lf 3424517))) (node (node (lf 130304007577765) (lf 100059853537315) (lf 140753863868504) (lf 130304007577765)) (node (lf 16040730827) (lf 112156629106728) (lf 16040730827) (lf 16040730827)) (node (lf 9298226494919463764140) (lf 9298113888429124780108) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3473719) (lf 8707601870102859120652) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548871) (lf 3260741) (lf 6789077437138304417806) (lf 548871)) (node (lf 97318524477583) (lf 109964249595968) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750363153) (lf 7379481350381815316524) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943791) (lf 9372026969911710318676) (lf 16040943791) (lf 16040943791))) (node (node (lf 9740205152083120300038) (lf 3375473) (lf 8707601875600417259542) (lf 9740205152083120300038)) (node (lf 65424633258023) (lf 963886874261880899) (lf 65424633258023) (lf 65424633258023)) (node (lf 778323) (lf 7896017207143898185774) (lf 778323) (lf 778323)) (node (lf 16443662549) (lf 138004547862548) (lf 16443662549) (lf 16443662549))) (node (node (lf 10256777044238822162438) (lf 10939531280) (lf 9076861023945032040484) (lf 10256777044238822162438)) (node (lf 139650796011694) (lf 1144008871808172048) (lf 139650796011694) (lf 139650796011694)) (node (lf 1892515) (lf 1135006070465888308) (lf 1892515) (lf 1892515)) (node (lf 14020088513050138345532) (lf 138001863196740) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1035923583015338118) (lf 95668450885678) (lf 140749836959800) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 1135039055815114768) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 1135017065582231616) (lf 7449976939) (lf 7449976939)) (node (lf 3522833) (lf 936845488643768328) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3539277) (lf 936845489046421518) (lf 1335443)) (node (lf 11879694508) (lf 131952334995520) (lf 11879694508) (lf 11879694508)) (node (lf 8929188018558074372242) (lf 9297969755648862617644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 1130493675550572552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 24740152582149) (lf 3449251) (lf 7674593222366639472676) (lf 24740152582149)) (node (lf 7010591510958326464662) (lf 1080981565829988387) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 954858784151830574) (lf 1810525) (lf 1810525)) (node (lf 69826975260727) (lf 1130538756467507222) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 19193315342) (lf 107214463729704) (lf 140748629000230) (lf 19193315342)) (node (lf 46734143692805) (lf 954862082686615568) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564517) (lf 8855392017465150701620) (lf 7852564517) (lf 7852564517)) (node (lf 141304358953151) (lf 138005219033158) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10920940896786378440712) (lf 1135002774548742190) (lf 9002947964452679057476) (lf 10920940896786378440712)) (node (lf 13758980235) (lf 954862082686615592) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 1144031961552699456) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309861) (lf 1153029265873731592) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 882795691481792532) (lf 11074084997)) (node (lf 1482805) (lf 963880277192015939) (lf 1482805) (lf 1482805)) (node (lf 120960574963908) (lf 1080958476085624876) (lf 120960574963908) (lf 120960574963908)) (node (lf 141303419314385) (lf 137998104690700) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3154239499) (lf 10939293712) (lf 828752496087728164) (lf 3154239499)) (node (lf 499763) (lf 139646433230883) (lf 499763) (lf 499763)) (node (lf 794719) (lf 9298077843139431333934) (lf 794719) (lf 794719)) (node (lf 16577650871) (lf 1130511269750145062) (lf 16577650871) (lf 16577650871))) (node (node (lf 24741763391493) (lf 6442999848) (lf 107763951403076) (lf 24741763391493)) (node (lf 117111747289221) (lf 112155286831120) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 963870381587300406) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 1130533264412213352) (lf 3162371) (lf 3162371))) (node (node (lf 59926403964965) (lf 963877534721294388) (lf 17180590150) (lf 59926403964965)) (node (lf 100344827939107644646129676) (lf 131948912050216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 8855401035659521736776) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506477) (lf 1153055654153191432) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 107758045659156) (lf 4765048839)) (node (lf 103916265447589) (lf 963882476215304259) (lf 103916265447589) (lf 103916265447589)) (node (lf 135254830145746) (lf 9298113870836938735660) (lf 135254830145746) (lf 135254830145746)) (node (lf 16443662515) (lf 1130494775464869902) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 4295254032) (lf 1098968476817080356) (lf 14161207443)) (node (lf 1548349) (lf 116553870016528) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 9372080992216517935150) (lf 942181) (lf 942181)) (node (lf 140753999134904) (lf 138004548419692) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1026919682161262724) (lf 954870334929666092) (lf 134152230699096) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 112156629106704) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731139051561) (lf 8855392018564662329398) (lf 57731139051561) (lf 57731139051561)) (node (lf 3547567) (lf 5534662808028219293704) (lf 3547567) (lf 3547567))) (node (node (lf 130303739076749) (lf 918834390481076278) (lf 1153055660864077932) (lf 130303739076749)) (node (lf 16040730767) (lf 963886874261880872) (lf 16040730767) (lf 16040730767)) (node (lf 69826572574823) (lf 9298122895628379537484) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359035) (lf 882802293383659532) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 6789140487533087719438) (lf 1106053)) (node (lf 131403519221903) (lf 112163272884288) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 783720899605282860) (lf 14027432137) (lf 14027432137)) (node (lf 17114718383) (lf 1144031961552781398) (lf 17114718383) (lf 17114718383))) (node (node (lf 1138699) (lf 3424627) (lf 792724803948953622) (lf 1138699)) (node (lf 11437512781245968695334) (lf 1080980466318344259) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765696389844770111562) (lf 9371756733043346669614) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16980549845) (lf 17181925396) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 131952334995472) (lf 96768163889190) (lf 14429642887)) (node (lf 21475369020) (lf 900815587817930768) (lf 21475369020) (lf 21475369020)) (node (lf 1990851) (lf 7896107282434980642868) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131196) (lf 1130533261996294212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 22542605918217) (lf 900827139535339566) (lf 140749837107256) (lf 22542605918217)) (node (lf 127557309112516) (lf 918828887084204072) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040960235) (lf 112156629106752) (lf 16040960235) (lf 16040960235)) (node (lf 3162391) (lf 1098975075229401096) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3424597) (lf 140749300678670) (lf 872488965)) (node (lf 16107577516) (lf 138549404860480) (lf 16107577516) (lf 16107577516)) (node (lf 64327135158341) (lf 7527091331768779194412) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419363561) (lf 1130511267736879112) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 1153012775078117412) (lf 81000834017446539126980612)) (node (lf 9076653869361651826838) (lf 1135024762163740739) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 1135002771931004974) (lf 6241820749) (lf 6241820749)) (node (lf 69826975031351) (lf 1130504672546062372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 157236471185422) (lf 109962102112296) (lf 9076861025044543668262) (lf 157236471185422)) (node (lf 55531042021381) (lf 1135006070465789968) (lf 55531042021381) (lf 55531042021381)) (node (lf 15638241477) (lf 8855401024664405458996) (lf 15638241477) (lf 15638241477)) (node (lf 140204310388927) (lf 1130533262801600592) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7181017131) (lf 819754091852234787) (lf 1098986069003272260) (lf 7181017131)) (node (lf 44535388921925) (lf 100059853537320) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792429613) (lf 1135039055815114816) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260711) (lf 1062924286098456584) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 1044925280483049492) (lf 13221798021)) (node (lf 64324987412517) (lf 1080973874818842696) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 7822320301741961707564) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014928) (lf 1130504670935449612) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11745222791) (lf 131952334995523) (lf 8707691955289546227748) (lf 11745222791)) (node (lf 1414197357230571562) (lf 1135039058432458864) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 1827031) (lf 8855392014166615818286) (lf 1827031) (lf 1827031)) (node (lf 9372058511608756486326) (lf 1130531060959739942) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29140078338053) (lf 138549404860456) (lf 11811881030) (lf 29140078338053)) (node (lf 8412670170696942895236) (lf 131948912050192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1144014369366474806) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 140754334580840) (lf 3227907) (lf 3227907))) (node (node (lf 11068532865973856059428) (lf 107214464090164) (lf 140751447720016) (lf 11068532865973856059428)) (node (lf 130306155323589) (lf 954873077803057192) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 1135017065582428232) (lf 139104127590605) (lf 139104127590605)) (node (lf 3457327) (lf 6051207673089068548108) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 129749620555796) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 112156629106755) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135254830145686) (lf 9298122878036193493036) (lf 135254830145686) (lf 135254830145686)) (node (lf 9224480056519836713138) (lf 1130533258372415502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801122309) (lf 109962102112272) (lf 8560226089090658467876) (lf 46732801122309)) (node (lf 4094074925) (lf 138546786926608) (lf 4094074925) (lf 4094074925)) (node (lf 843811) (lf 7822239241346715402292) (lf 843811) (lf 843811)) (node (lf 2056315) (lf 17181925552) (lf 2056315) (lf 2056315))) (node (node (lf 56628540153895) (lf 94568939520044) (lf 1099008063262589036) (lf 56628540153895)) (node (lf 48933166964745) (lf 963886874261880848) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807456308923179341512744) (lf 9298122883533751631926) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293449) (lf 6789140484234552836104) (lf 3293449) (lf 3293449))) (node (node (lf 8707709974640019669132) (lf 100062001020963) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855844003982) (lf 1144030862041055272) (lf 130855844003982) (lf 130855844003982)) (node (lf 13503521126143666995246) (lf 1144026463994642508) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3522875) (lf 7231952416195958210572) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 738668410120208398) (lf 1597573)) (node (lf 131403384938639) (lf 117658683621440) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422757064) (lf 6715425585324827770924) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946257) (lf 1135039055815114848) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5033287691) (lf 3277173) (lf 1153029266813255702) (lf 5033287691)) (node (lf 101717107957927) (lf 1135023667417153620) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 7822239238048180518958) (lf 2056413) (lf 2056413)) (node (lf 16443416757) (lf 1130504671606538262) (lf 16443416757) (lf 16443416757))) (node (node (lf 1515671) (lf 138546787147792) (lf 1071953479478394918) (lf 1515671)) (node (lf 581699) (lf 95663954444304) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 9371846808334429126708) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 140750642700356) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241161) (lf 954858784151855150) (lf 1153055657374416952) (lf 57727112241161)) (node (lf 127557309112456) (lf 1144008871808172072) (lf 127557309112456) (lf 127557309112456)) (node (lf 9224444023324234301610) (lf 963886874261880896) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408159) (lf 828737104132898824) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1153022669206519822) (lf 1409392645)) (node (lf 7717953587) (lf 139648916504640) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610181) (lf 8855256905078282829868) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363505) (lf 137997836812296) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13758472325) (lf 3506557) (lf 936845490522816548) (lf 13758472325)) (node (lf 31339772813353) (lf 1144031966183538774) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353237) (lf 7896107279136445759534) (lf 16980353237) (lf 16980353237)) (node (lf 17114783987) (lf 137999715860516) (lf 17114783987) (lf 17114783987))) (node (node (lf 352291) (lf 112161125400616) (lf 101166881636408) (lf 352291)) (node (lf 97926681115941660810297348) (lf 918834384642424848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1135006070466150452) (lf 15906676901) (lf 15906676901)) (node (lf 9445881521099733975230) (lf 140754334384208) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745468587) (lf 107214463828020) (lf 1153052359644790852) (lf 11745468587)) (node (lf 59928820162629) (lf 963870381587218472) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 7896125307828606435400) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457321) (lf 1153035862943596552) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 882796790993436692) (lf 1543577607)) (node (lf 64325255864341) (lf 1144024264971190307) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 7896125292435443646508) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445818463007429755056) (lf 137998105247756) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 44531361898505) (lf 94562496643088) (lf 882795691616272420) (lf 44531361898505)) (node (lf 2056381) (lf 1144046255204073539) (lf 2056381) (lf 2056381)) (node (lf 53332555800657) (lf 8855401021365870575662) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249001705) (lf 1130538757541249062) (lf 17249001705) (lf 17249001705))) (node (node (lf 88255274414891845003001860) (lf 878297596391964716) (lf 114361021169744) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 954873077803057168) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 9298059833138968330294) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 140754334613612) (lf 3318163) (lf 3318163))) (node (node (lf 97318390292645) (lf 1135006070465912884) (lf 140753058463832) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1135017065582231592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 9372081006510169096264) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522869) (lf 738667309400621068) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3178861) (lf 6125057705276382412822) (lf 1122313)) (node (lf 1098981675520925860) (lf 1080976068271767619) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 53332287348809) (lf 1144008871808598060) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329300533) (lf 137999849668628) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182981059645083369476) (lf 112163272884240) (lf 9076734923155465437220) (lf 10182981059645083369476)) (node (lf 1548469) (lf 94562295316496) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 9297978767246163886132) (lf 1892581) (lf 1892581)) (node (lf 2072827) (lf 138001058037816) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 1135001675037114412) (lf 140753864360052) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 1144030862041055248) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145191) (lf 9298239977124063477814) (lf 16175145191) (lf 16175145191)) (node (lf 3162383) (lf 1153011673687425032) (lf 3162383) (lf 3162383))) (node (node (lf 61026049777679) (lf 1080963977066709046) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 131948912312360) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 963886874932985940) (lf 140203907735783) (lf 140203907735783)) (node (lf 3440961) (lf 1153029266142167052) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 1153051256375050252) (lf 155653)) (node (lf 97318524510375) (lf 1144014371850010678) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395921) (lf 6641611587432091074604) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194287) (lf 1135023662652194900) (lf 16175194287) (lf 16175194287))) (node (node (lf 9740205138888510980100) (lf 3285391) (lf 7674584207470803320854) (lf 9740205138888510980100)) (node (lf 65424767508519) (lf 1144026466477916236) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054346960968) (lf 7379508373079091216430) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 13724904574675183108148) (lf 138002668584980) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3691175943) (lf 117658683621392) (lf 1098968476817227812) (lf 3691175943)) (node (lf 12819292335) (lf 94564442800144) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 963869282075672628) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347548) (lf 1130538758749208632) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 127005875298439) (lf 810743593928343587) (lf 1153029269094957112) (lf 127005875298439)) (node (lf 48933703852041) (lf 131948912312336) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145161) (lf 963880277192015936) (lf 16175145161) (lf 16175145161)) (node (lf 3440913) (lf 828759097586679816) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1204363) (lf 3391821) (lf 1153012773601722382) (lf 1204363)) (node (lf 8781505959783715618958) (lf 6442999872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 7896017206044386557996) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171728) (lf 1130481580922486792) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 909820592747806859) (lf 3277175) (lf 6789149506826970382372) (lf 909820592747806859)) (node (lf 105015642742935) (lf 117658683703382) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 9371765740242601426990) (lf 2056403) (lf 2056403)) (node (lf 9298262528114529304756) (lf 1130533258909286422) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1810573) (lf 94568939094056) (lf 1153022670817132582) (lf 1810573)) (node (lf 1728707) (lf 98960341893136) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 9371864822732938641460) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902529118) (lf 138004547862598) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10920724715757726105608) (lf 107214061436974) (lf 936856480538820676) (lf 10920724715757726105608)) (node (lf 12175328511995280900106) (lf 819754091852234792) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930661) (lf 117654187327552) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178789) (lf 7674728314962298044424) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 747687700647411732) (lf 4630814725)) (node (lf 12282388627) (lf 954873085252239432) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 954857684640202796) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347153) (lf 1130538755527983112) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1140973575) (lf 3441023) (lf 1107982276363206692) (lf 1140973575)) (node (lf 12416639157) (lf 138549404860512) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 7896125293534955274286) (lf 1826911) (lf 1826911)) (node (lf 17114783927) (lf 140754334023716) (lf 17114783927) (lf 17114783927))) (node (node (lf 1466531) (lf 117658683621416) (lf 1107986675215024184) (lf 1466531)) (node (lf 117111478853765) (lf 1135007169977434128) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 900819985864589366) (lf 1892455) (lf 1892455)) (node (lf 17249067249) (lf 138005219033176) (lf 17249067249) (lf 17249067249))) (node (node (lf 8633859947400709554314) (lf 918841538447507508) (lf 127550328864838) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 112155286831144) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 8855392028460266979400) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375405) (lf 140746615881736) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 101160975794196) (lf 4764852231)) (node (lf 93091568025198314593337364) (lf 954875276826345539) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 7896161321232462676012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395719213236274) (lf 140754333827084) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1225023080250834952) (lf 107214463729680) (lf 90165859631140) (lf 1225023080250834952)) (node (lf 2056371) (lf 100059182333968) (lf 2056371) (lf 2056371)) (node (lf 1585320401457315920) (lf 1144009971320225838) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16443580601) (lf 138002669371472) (lf 16443580601) (lf 16443580601))) (node (node (lf 810742502000967812) (lf 900827139401121836) (lf 127555160834136) (lf 810742502000967812)) (node (lf 48933166964805) (lf 1144024264971190288) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 9298077847537477845046) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 140754334679156) (lf 3449251) (lf 3449251))) (node (node (lf 103915728511117) (lf 100066497396790) (lf 9076861061328427384936) (lf 103915728511117)) (node (lf 14027415695) (lf 1080976068271767592) (lf 14027415695) (lf 14027415695)) (node (lf 9298240007367613317292) (lf 9371900864724097204300) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3178809) (lf 7231871351402665394188) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286739) (lf 3293509) (lf 8559964868217642598414) (lf 286739)) (node (lf 131403519221927) (lf 112155286831139) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843385361) (lf 7527055302971760164908) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 9372081013107238862932) (lf 17114718439) (lf 17114718439))) (node (node (lf 13490004103) (lf 3408241) (lf 9002749780780306956310) (lf 13490004103)) (node (lf 65424633258007) (lf 963886881576763476) (lf 65424633258007) (lf 65424633258007)) (node (lf 778315) (lf 810743596881182766) (lf 778315) (lf 778315)) (node (lf 16443662517) (lf 138004682096660) (lf 16443662517) (lf 16443662517))) (node (node (lf 12282159251) (lf 6442999824) (lf 1153052357497307172) (lf 12282159251)) (node (lf 175926223011896) (lf 810743593928343568) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990891) (lf 1144013269854847028) (lf 1990891) (lf 1990891)) (node (lf 114852565098911132447113276) (lf 1130517868833275972) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1035927981061849222) (lf 95662008434734) (lf 8560226100085774745656) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 1144046255204073488) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742795) (lf 1144024264971190336) (lf 7315742795) (lf 7315742795)) (node (lf 3195157) (lf 96766150770696) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3178833) (lf 96766553423886) (lf 1597587)) (node (lf 131953275027628) (lf 131948912074816) (lf 131953275027628) (lf 131953275027628)) (node (lf 1744981) (lf 9371756731943835041836) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 1130494775062216712) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 42332338626565) (lf 3187075) (lf 747687704002871332) (lf 42332338626565)) (node (lf 9076653869361651925158) (lf 1080981565829988419) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 963865983540789294) (lf 6510321749) (lf 6510321749)) (node (lf 65428660084791) (lf 140754333909014) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 157236471185422) (lf 100066497314856) (lf 1153035864956862502) (lf 157236471185422)) (node (lf 55531042086981) (lf 963869282075574288) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 9298113875234985246772) (lf 6778560549) (lf 6778560549)) (node (lf 141304358887615) (lf 17181925446) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1400875) (lf 1135002771931029550) (lf 1153035866970128452) (lf 1400875)) (node (lf 1925323) (lf 963869282075574312) (lf 1925323) (lf 1925323)) (node (lf 68727060930605) (lf 131948912312384) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326245) (lf 936823494653034504) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 90164651393044) (lf 13221568645)) (node (lf 31339638579237) (lf 963880284506996808) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184283858) (lf 1135001672419377196) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419314353) (lf 1130493675819008012) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3154239495) (lf 112161125400643) (lf 7674674287159932289060) (lf 3154239495)) (node (lf 499755) (lf 139648916504672) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 9371864819434403758126) (lf 8523604055) (lf 8523604055)) (node (lf 140204310421687) (lf 137999849930790) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 55528357437477) (lf 13087014952) (lf 1062957276011003972) (lf 55528357437477)) (node (lf 8412670172896167502018) (lf 116553870213136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 100062001102902) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 1130534363923857512) (lf 3187075) (lf 3187075))) (node (node (lf 59926403964941) (lf 98962489376803) (lf 1108015258624950342) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 138546787123240) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091597) (lf 9298122893429356281928) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359023) (lf 6051171644292049518604) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 1062957271447273492) (lf 9597689991)) (node (lf 134702591025317) (lf 963882483530252364) (lf 134702591025317) (lf 134702591025317)) (node (lf 122060220809366) (lf 9371900847131911159852) (lf 122060220809366) (lf 122060220809366)) (node (lf 16577880275) (lf 1130504671069667342) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 10939269136) (lf 1107975676206039076) (lf 14161436819)) (node (lf 4362575925) (lf 117653515862032) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 819754092523339828) (lf 827459) (lf 827459)) (node (lf 135256306679992) (lf 138004682637422) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 8412526040113556504708) (lf 963864889196724268) (lf 17181311064) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 1080976068271767568) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 9298113876334496874550) (lf 62129453998121) (lf 62129453998121)) (node (lf 3383707) (lf 792711608869699592) (lf 3383707) (lf 3383707))) (node (node (lf 6936768500368374268044) (lf 918834384642531382) (lf 1153056760375722092) (lf 6936768500368374268044)) (node (lf 16040681615) (lf 116554675683368) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574767) (lf 9371909871923351961676) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391803) (lf 936845488912203788) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 7231862345302922264590) (lf 1138821)) (node (lf 131403384971431) (lf 116553870237760) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948557) (lf 8855220876281263800364) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017710) (lf 9298239994716249522262) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1006739467) (lf 3178869) (lf 828759098526203926) (lf 1006739467)) (node (lf 11437512781245968695318) (lf 1080980471888609364) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1827037) (lf 819750793988456494) (lf 1827037) (lf 1827037)) (node (lf 16980549813) (lf 1130493676490096662) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429905047) (lf 131948912074768) (lf 936845490657034278) (lf 14429905047)) (node (lf 21475369016) (lf 918829986595848208) (lf 21475369016) (lf 21475369016)) (node (lf 1990819) (lf 900818887963639860) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345000124) (lf 1130534361507938372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112241189) (lf 918829992434565166) (lf 9076861034940148318264) (lf 57727112241189)) (node (lf 114362699776136) (lf 954857684640038952) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726091) (lf 1080976068271767616) (lf 15906726091) (lf 15906726091)) (node (lf 3277079) (lf 140749300629512) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 7231952417295469838350) (lf 1409359877)) (node (lf 1466419) (lf 138546787147840) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 7822239236948668891180) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192074449) (lf 137997836664840) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11610988683) (lf 3416479) (lf 828759099465728036) (lf 11610988683)) (node (lf 9076653868811560468630) (lf 1135024766928781398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 1144009971319963694) (lf 8389369941) (lf 8389369941)) (node (lf 13798732086116386258998) (lf 1130511269615927332) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1335331) (lf 109955995164712) (lf 882806693846089784) (lf 1335331)) (node (lf 97926681115943860034904130) (lf 1144013269854748688) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 9298122882434240004148) (lf 15638241445) (lf 15638241445)) (node (lf 140203773386943) (lf 1130534362313244752) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3154468875) (lf 819754099167117364) (lf 140750642413636) (lf 3154468875)) (node (lf 59928820162635) (lf 900819985864507432) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 1144046255204073536) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309863) (lf 140746615734280) (lf 3309863) (lf 3309863)))) (node (node (node (lf 882795696314450053) (lf 3539291) (lf 1098968476816801812) (lf 882795696314450053)) (node (lf 64324987412501) (lf 1135017068199903304) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 900814489917128748) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445818464107210014896) (lf 1130511268005314572) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 95667109314694) (lf 10939072528) (lf 9002839860469435924516) (lf 95667109314694)) (node (lf 1564861) (lf 1135039055815114819) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 9298113871936450363438) (lf 17114587351) (lf 17114587351)) (node (lf 17249001717) (lf 1130533259983028262) (lf 17249001717) (lf 17249001717))) (node (node (lf 55528894341157) (lf 138551552344104) (lf 129754184122438) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 138546787123216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 7896107283534492270646) (lf 7986798663) (lf 7986798663)) (node (lf 3260675) (lf 1130534364192292972) (lf 3260675) (lf 3260675))) (node (node (lf 11068532857727317475340) (lf 1080962877555081268) (lf 9076861048134287851600) (lf 11068532857727317475340)) (node (lf 114912724033677) (lf 963880277192015912) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 1144024264971386952) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506479) (lf 6125057699778824273932) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 17180590100) (lf 11208351879)) (node (lf 1098981675520925874) (lf 112163273048140) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108007568553951382) (lf 9371909854331165917228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 140754333843470) (lf 2007157) (lf 2007157))) (node (node (lf 1243022085866012676) (lf 109964249595920) (lf 8707800041680603316260) (lf 1243022085866012676)) (node (lf 8389107765) (lf 783720896249823248) (lf 8389107765) (lf 8389107765)) (node (lf 942187) (lf 7896026217641687826484) (lf 942187) (lf 942187)) (node (lf 1024123) (lf 1130511270958104632) (lf 1024123) (lf 1024123))) (node (node (lf 30239724199943) (lf 94564442988588) (lf 1108015262517346412) (lf 30239724199943)) (node (lf 57729259986953) (lf 116554675683344) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 1080963973644025910) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326217) (lf 7674584199774221926408) (lf 3326217) (lf 3326217))) (node (node (lf 1433647) (lf 100066497658934) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159822) (lf 117654187327528) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203907735787) (lf 9298239989218691383372) (lf 140203907735787) (lf 140203907735787)) (node (lf 3350935) (lf 828739303156154380) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 8560027918612425900046) (lf 1138823)) (node (lf 7010555477762724118670) (lf 117653516083264) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 810742495222071340) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 1144046255204073568) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9814001136676590682123) (lf 3309941) (lf 140747555258390) (lf 9814001136676590682123)) (node (lf 105015777091751) (lf 1144030864524427348) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 7896026214343152943150) (lf 1827027) (lf 1827027)) (node (lf 139104664461525) (lf 1130511268676403222) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416376969) (lf 138551552344080) (lf 1098975077242667046) (lf 12416376969)) (node (lf 614467) (lf 1080959575597105168) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 7822338320538517733428) (lf 7852597349) (lf 7852597349)) (node (lf 69826975227999) (lf 140754334285892) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 31338833158153) (lf 963865983540641827) (lf 936856480001867844) (lf 31338833158153)) (node (lf 1044949476249731208) (lf 900815587817930792) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 116554675683392) (lf 1941613) (lf 1941613)) (node (lf 3440927) (lf 8560117987306438590472) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 1153029266276384782) (lf 2483134469)) (node (lf 92487031301390908245950482) (lf 139646432993344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 9297978762848117375020) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507191877809) (lf 1130531058946473992) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13758734477) (lf 3539325) (lf 96768029818916) (lf 13758734477)) (node (lf 35737953558569) (lf 131948912312355) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810645) (lf 900815589428756526) (lf 1810645) (lf 1810645)) (node (lf 16577880279) (lf 1130531060825522212) (lf 16577880279) (lf 16577880279))) (node (node (lf 417827) (lf 112163272884264) (lf 1044936280431722552) (lf 417827)) (node (lf 97926681115943859833552900) (lf 954863182198259728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1144013269855109172) (lf 16443547845) (lf 16443547845)) (node (lf 9445881521099197104318) (lf 138004279394392) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11611234443) (lf 900818892459933748) (lf 1153055658179723332) (lf 11611234443)) (node (lf 44535388872717) (lf 100062001020968) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 918844281589432392) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195179) (lf 1044909887320686600) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 101166881374228) (lf 2617319431)) (node (lf 64325524299797) (lf 1144024264971190339) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003799) (lf 918828888426643500) (lf 65426781003799) (lf 65426781003799)) (node (lf 1990771) (lf 1130531059214909452) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 107213926793232) (lf 7674728330355460833316) (lf 44531361882121)) (node (lf 1564851) (lf 1144046259834699888) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 9298122879135705120814) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249001657) (lf 140754334040102) (lf 17249001657) (lf 17249001657))) (node (node (lf 88255274414894044026257412) (lf 878300894926897196) (lf 1044949474571255888) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 963880277192015888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 9371846809433940754486) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 1130537662861443182) (lf 3326211) (lf 3326211))) (node (node (lf 95119232770189) (lf 1135014320561684532) (lf 1108015258624950360) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1144024264971190312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167084) (lf 7896161338824648720460) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359031) (lf 7674584201973245181964) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541129293831) (lf 3195245) (lf 792723704437309462) (lf 22541129293831)) (node (lf 1499191) (lf 1080976073842098252) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 9298239971626505338924) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329169461) (lf 16845766676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039680132456452) (lf 116559171977232) (lf 1153035864822644772) (lf 1243039680132456452)) (node (lf 16980091061) (lf 900814488306286608) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 9371765743541136310324) (lf 1925349) (lf 1925349)) (node (lf 2089211) (lf 1130531062167699512) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952352403462) (lf 1135001672419401772) (lf 140753998577782) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 117654187327504) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 9372026953419035902006) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211535) (lf 792724803009429512) (lf 3211535) (lf 3211535))) (node (node (lf 1360112928808026126) (lf 1135007169977434147) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 53331750395977) (lf 138546787385384) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 8855401042256591503444) (lf 16175194343) (lf 16175194343)) (node (lf 3473729) (lf 140746884169740) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 738668406630416398) (lf 90119)) (node (lf 97318524510351) (lf 1144021519950659638) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 6715398563727063498796) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718443) (lf 1144030862041153620) (lf 17114718443) (lf 17114718443))) (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 738672808166719510) (lf 79791760605864921497911300)) (node (lf 65424767508503) (lf 1144026463994478659) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 7527082325669036064814) (lf 778333) (lf 778333)) (node (lf 13724936101521842143284) (lf 16845045780) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5838659591) (lf 117653516083216) (lf 1107975676206186532) (lf 5838659591)) (node (lf 17114325175) (lf 1080958476085461008) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 98962489475124) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347516) (lf 140754334187576) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 819750800901554310) (lf 810743601377476654) (lf 101160975908920) (lf 819750800901554310)) (node (lf 57729796874249) (lf 138546787385360) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 109957605818432) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457297) (lf 882802293115224072) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3457357) (lf 828759097989333006) (lf 1335435)) (node (lf 8781505959233624260750) (lf 13087014976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 810742497369554988) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662138960) (lf 137997836255240) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1155085) (lf 3309943) (lf 7231871364596804927524) (lf 1155085)) (node (lf 135802505322663) (lf 117654187327555) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 900815587818078254) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 1130534358420930582) (lf 2023543) (lf 2023543))) (node (node (lf 1810621) (lf 95668450738216) (lf 1153029267886997542) (lf 1810621)) (node (lf 1613893) (lf 900818886352863248) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 7896161325630509187124) (lf 7315693605) (lf 7315693605)) (node (lf 141304358953199) (lf 138004682096710) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10920940896786378440740) (lf 1080959579020197934) (lf 8560226106682844512324) (lf 10920940896786378440740)) (node (lf 1679563) (lf 900818886352863272) (lf 1679563) (lf 1679563)) (node (lf 62129722662989) (lf 1080981565829988416) (lf 62129722662989) (lf 62129722662989)) (node (lf 3195173) (lf 882780299661443080) (lf 3195173) (lf 3195173)))) (node (node (node (lf 78582687194285503361908741) (lf 3293529) (lf 96768029392916) (lf 78582687194285503361908741)) (node (lf 16308953267) (lf 963880277192015907) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 963864884029161516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347121) (lf 140754333794312) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 25839664226311) (lf 3506559) (lf 140749300858916) (lf 25839664226311)) (node (lf 1515703) (lf 138546787385411) (lf 1515703) (lf 1515703)) (node (lf 6510338135) (lf 918829987938271278) (lf 6510338135) (lf 6510338135)) (node (lf 16577781975) (lf 138000521805862) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351717) (lf 117660831105064) (lf 140749837828152) (lf 1351717)) (node (lf 125907571875973) (lf 1144014369366392848) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 918834384642506806) (lf 7449944167) (lf 7449944167)) (node (lf 17249050865) (lf 17180876888) (lf 17249050865) (lf 17249050865))) (node (node (lf 1417261) (lf 954862082686738484) (lf 129749620555846) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 116553870213160) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091621) (lf 9298113886230101524552) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391789) (lf 9076861008551869251592) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 140749836845076) (lf 2617434119)) (node (lf 101716973740197) (lf 954875284275494988) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 954857685445673004) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896691) (lf 1130485979371716622) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 100066497314832) (lf 1044925280483328036) (lf 1543675923)) (node (lf 2056363) (lf 109955994943504) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 9298239972726016966702) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17248886969) (lf 16845766744) (lf 17248886969) (lf 17248886969))) (node (node (lf 1026919682631049378) (lf 918828887084204067) (lf 129754184122456) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 954875276826345488) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 9371864823832450269238) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 140754334695542) (lf 3482023) (lf 3482023))) (node (node (lf 130304007577741) (lf 107214598045750) (lf 9076870070726705397868) (lf 130304007577741)) (node (lf 16040845521) (lf 1135019264605519912) (lf 16040845521) (lf 16040845521)) (node (lf 1957999) (lf 963882476886474828) (lf 1957999) (lf 1957999)) (node (lf 3211577) (lf 8707610877302113878028) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 6125057700878335901710) (lf 548883)) (node (lf 105015240155279) (lf 112161125400640) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192721) (lf 7822203208151649861676) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452463) (lf 1080981565830070358) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13490004101) (lf 3457393) (lf 9076536757075279380502) (lf 13490004101)) (node (lf 65424633159703) (lf 116554675683395) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007711) (lf 8855247898978539700270) (lf 1007711) (lf 1007711)) (node (lf 139104664576181) (lf 138005084798996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429642899) (lf 13087014928) (lf 828759099599945766) (lf 14429642899)) (node (lf 175926223011896) (lf 819750793317302288) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925315) (lf 7527172400960118521908) (lf 1925315) (lf 1925315)) (node (lf 141304224719085) (lf 138001863344196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486322024707295297670) (lf 107214061174830) (lf 1153035866164822072) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 1144052852273938448) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960523) (lf 954875276826345536) (lf 7449960523) (lf 7449960523)) (node (lf 3227925) (lf 1044931879700856840) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 1044931880103510030) (lf 7158066364012550996100)) (node (lf 131953275027628) (lf 131954482479168) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327403610195) (lf 819749694476828716) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192107217) (lf 138000521560072) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 42334217707533) (lf 3219847) (lf 8560036937906308562980) (lf 42334217707533)) (node (lf 9076653869361651925142) (lf 1080981571400237142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 95663954591790) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162455) (lf 1130494776941264932) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 19193905174) (lf 100060054863912) (lf 140748629147686) (lf 19193905174)) (node (lf 46734412128261) (lf 98962489376784) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 9371900851529957670964) (lf 15906709733) (lf 15906709733)) (node (lf 141304358756543) (lf 138002668650576) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3154485291) (lf 1135014320159031342) (lf 1044942872669519940) (lf 3154485291)) (node (lf 1663115) (lf 98962489376808) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 138546787385408) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162407) (lf 74772696842248) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 936838887815544852) (lf 11074117765)) (node (lf 64325255864371) (lf 109957605818435) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364932) (lf 1144008871808335916) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132506789224625) (lf 1130494775330652172) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961448974183116652550) (lf 117660831105059) (lf 828752497295687716) (lf 9961448974183116652550)) (node (lf 1007677) (lf 139646433230915) (lf 1007677) (lf 1007677)) (node (lf 778327) (lf 7896161322331974303790) (lf 778327) (lf 778327)) (node (lf 140204310323383) (lf 1130517866820010022) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29139809902597) (lf 131952334995496) (lf 140750643134532) (lf 29139809902597)) (node (lf 7822338331541218279556) (lf 117653516058640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986864231) (lf 1080963973643763766) (lf 7986864231) (lf 7986864231)) (node (lf 3195139) (lf 1130537662458789992) (lf 3195139) (lf 3195139))) (node (node (lf 59926403915789) (lf 98966986031156) (lf 140753326932038) (lf 59926403915789)) (node (lf 114912724082885) (lf 139646432968744) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091565) (lf 9371909869724328706120) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408175) (lf 792711609138135052) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 17180442644) (lf 10134560903)) (node (lf 134702859460773) (lf 112156629106723) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951382) (lf 963864884700430380) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880243) (lf 1130511268139532302) (lf 16577880243) (lf 16577880243))) (node (node (lf 115460667523219) (lf 4496818192) (lf 140748494782500) (lf 115460667523219)) (node (lf 4362575917) (lf 6442778640) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 7379517383576880857140) (lf 942183) (lf 942183)) (node (lf 140753999036600) (lf 138005085290612) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1368103) (lf 963864884029186092) (lf 1062977067220303976) (lf 1368103)) (node (lf 44535120453641) (lf 1135019264605519888) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 963870382258569270) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178761) (lf 6125057697579801018376) (lf 3178761) (lf 3178761))) (node (node (lf 8707709976289488486564) (lf 954863182198366262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130856783577290) (lf 1080980466318344232) (lf 130856783577290) (lf 130856783577290)) (node (lf 69826438324271) (lf 1080976068271931468) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473723) (lf 1062946278478807052) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 738668408912248846) (lf 1204357)) (node (lf 105015105872015) (lf 116561319460928) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948553) (lf 9297942734051098345516) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 9372026971011221946454) (lf 1974385) (lf 1974385))) (node (node (lf 5033271307) (lf 3195253) (lf 140749300744214) (lf 5033271307)) (node (lf 11437512781245968597014) (lf 1135023665269669972) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1810643) (lf 7379517380278345973806) (lf 1810643) (lf 1810643)) (node (lf 16443547861) (lf 1130494776001740822) (lf 16443547861) (lf 16443547861))) (node (node (lf 963870385950048390) (lf 138546786885648) (lf 96768164036646) (lf 963870385950048390)) (node (lf 1597507) (lf 954858784151683088) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 8855337974269622157364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513899808129212) (lf 1130537660042870852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31338833174537) (lf 918829986596020270) (lf 1153051259327840312) (lf 31338833174537)) (node (lf 1044949476249731208) (lf 94564442800168) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 1135019264605519936) (lf 16040943819) (lf 16040943819)) (node (lf 3326231) (lf 7231952413996934955016) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 828740402667782158) (lf 2483101701)) (node (lf 3691421747) (lf 138551552344128) (lf 3691421747) (lf 3691421747)) (node (lf 64327672078421) (lf 7896026213243641315372) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507192074417) (lf 1130517864806744072) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13758472331) (lf 3441021) (lf 882802294994272292) (lf 13758472331)) (node (lf 1515577) (lf 1144031964036055126) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 7527172397661583638574) (lf 8389369933) (lf 8389369933)) (node (lf 13798700558169410289718) (lf 137999715713060) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 303139) (lf 109964249595944) (lf 101166881488952) (lf 303139)) (node (lf 97926090784102505085681668) (lf 100059853537296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 9371909858729212428340) (lf 16443613413) (lf 16443613413)) (node (lf 9445881521099734106334) (lf 1130537660848177232) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7181033515) (lf 98966985769012) (lf 9076861041537218084932) (lf 7181033515)) (node (lf 44535388921869) (lf 918834384642424872) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016382146554406048989228) (lf 1144052852273938496) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326247) (lf 936823495189987336) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3318163) (lf 140748494503956) (lf 1105927)) (node (lf 31339638464533) (lf 1135017065582231619) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 9298059827641410191404) (lf 65426915254343) (lf 65426915254343)) (node (lf 8892402629997261095088) (lf 137998105100300) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9346855575561) (lf 13086556176) (lf 9076626836764408348708) (lf 9346855575561)) (node (lf 1548467) (lf 1135039060579942512) (lf 1548467) (lf 1548467)) (node (lf 2089183) (lf 9371900848231422787630) (lf 2089183) (lf 2089183)) (node (lf 16577896681) (lf 1130534359494672422) (lf 16577896681) (lf 16577896681))) (node (node (lf 88255274414894044227608610) (lf 139648916504616) (lf 134152230699078) (lf 88255274414894044227608610)) (node (lf 12027736550504451858498) (lf 139646432968720) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798631) (lf 900819987475267638) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 1130537662727225452) (lf 3285391) (lf 3285391))) (node (node (lf 11068532865973856059404) (lf 1080971125033140276) (lf 1153051260938453072) (lf 11068532865973856059404)) (node (lf 130306155323533) (lf 109957605818408) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 9298239987019668127816) (lf 130307497500845) (lf 130307497500845)) (node (lf 3195187) (lf 792723703766220812) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 1108015258624950292) (lf 11208417415)) (node (lf 1098979476296319140) (lf 1080976068271767587) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287348821) (lf 1080958476085887020) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415253) (lf 137998775795732) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1243039678052057092) (lf 112161125400592) (lf 8781587017975575740452) (lf 1243039678052057092)) (node (lf 8389107757) (lf 810742494416699408) (lf 8389107757) (lf 8389107757)) (node (lf 942147) (lf 819754094670823476) (lf 942147) (lf 942147)) (node (lf 1040507) (lf 138001057890360) (lf 1040507) (lf 1040507))) (node (node (lf 56628540203047) (lf 107213927219244) (lf 140753327489132) (lf 56628540203047)) (node (lf 48933703852101) (lf 1080980466318344208) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282160193960348811304) (lf 1135007169977778230) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3391755) (lf 738665111585325064) (lf 3391755) (lf 3391755))) (node (node (lf 61026049810471) (lf 100062001127478) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783577230) (lf 1080981565829988392) (lf 130856783577230) (lf 130856783577230)) (node (lf 16175194347) (lf 9372026965513663807564) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 9002839847275296391180) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 792724803412082702) (lf 1204359)) (node (lf 8781505959783715651750) (lf 117660831105088) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 7379508371979579588652) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 1144052852273938528) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597722763) (lf 3342709) (lf 1153035863883120662) (lf 9597722763)) (node (lf 101717107859607) (lf 1144030862041055299) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 819750796135940142) (lf 1827019) (lf 1827019)) (node (lf 139104664461493) (lf 137998776188950) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1515657) (lf 139648916504592) (lf 1107982276497424422) (lf 1515657)) (node (lf 680003) (lf 1135002771930857488) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 918833286473154612) (lf 7047258181) (lf 7047258181)) (node (lf 1720444884832141422) (lf 138002668585030) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 57728185999397) (lf 95663954444323) (lf 107758045675588) (lf 57728185999397)) (node (lf 1663051) (lf 954858784151683112) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 1080980466318344256) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473695) (lf 9002839845076273135624) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3539287) (lf 140747018387470) (lf 4630618117)) (node (lf 12282405043) (lf 139651063988288) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 9371765739143089799212) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 1130533257969762312) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 918828891447050372) (lf 3359103) (lf 1044931881579905060) (lf 918828891447050372)) (node (lf 35737953542185) (lf 131952334995552) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353229) (lf 9298059828740921819182) (lf 16980353229) (lf 16980353229)) (node (lf 16577880247) (lf 1130534359360454692) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 116559171977256) (lf 1062950678941237304) (lf 1351843)) (node (lf 117111747322053) (lf 963870381587218448) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 9298239976024551850036) (lf 16443547813) (lf 16443547813)) (node (lf 9408965512754617893054) (lf 138004547862616) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15772000427) (lf 900827139937992756) (lf 114355115524166) (lf 15772000427)) (node (lf 59928820162573) (lf 1080963973643681832) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 8855355999663247949896) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244331) (lf 1062924286098604040) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 17181310996) (lf 4764803079)) (node (lf 64324987297813) (lf 1144024269602144328) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 8855355984270085161004) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 1130533258238197772) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224988445433233416) (lf 95660598910992) (lf 882795692824231972) (lf 1224988445433233416)) (node (lf 1564843) (lf 1144052854756982908) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 9371909855430677545006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16577798329) (lf 138001058758712) (lf 16577798329) (lf 16577798329))) (node (node (lf 99517413499013) (lf 819749701120606252) (lf 1062963873080770640) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 109957605818384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 7822338321638029361206) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 1130538762373087342) (lf 3350935) (lf 3350935))) (node (node (lf 103915728511141) (lf 1144013272338382900) (lf 140753326932056) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 954875276826345512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 954875277631717452) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3408183) (lf 738667310608580620) (lf 3408183) (lf 3408183)))) (node (node (node (lf 22541129293829) (lf 3244397) (lf 6789140491931134230550) (lf 22541129293829)) (node (lf 31339772796967) (lf 1135019267223158860) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210438565960) (lf 9372026947921477763116) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 64328208916533) (lf 138001057775636) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1237015) (lf 116553870237712) (lf 1044925280483475492) (lf 1237015)) (node (lf 1548461) (lf 918828887084204048) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 900818886352961588) (lf 1990885) (lf 1990885)) (node (lf 2056435) (lf 1130533261190987832) (lf 2056435) (lf 2056435))) (node (node (lf 100617059360903) (lf 1135014320024813612) (lf 882806686732550200) (lf 100617059360903)) (node (lf 48933166948361) (lf 1080981565829988368) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 9372080996614564446262) (lf 15638257865) (lf 15638257865)) (node (lf 3244303) (lf 6789149491433807593480) (lf 3244303) (lf 3244303))) (node (node (lf 1360147563759878182) (lf 1135007172595253302) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 62127843418185) (lf 139646433230888) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 9298122900026426048596) (lf 132507192058031) (lf 132507192058031)) (node (lf 3506497) (lf 1153035863212032012) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p40057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd66871805f21e2022c3ba87f510364d5c87d855f02820d6484282a903194d5e18d855508ae0d729a7c6db21f90d6618d845906b144a6106927ea1eb015c87a8f7500de01c48719085215644a49a7837121e14d3e9a790f1063611649a3835ca1eb43d49ab819b010642ec855935b21c6152c18d8077210a015c878845906ba206442b88770add4d6e30b86190462083487b5357a6ae4d661c490f0a64f1534141932725a64d229abd34121c6152c02b9355a67a02229a9c8ad0ede02229a8d23d10254d3e0cc811f21994d3642b87b4a5f34be4402433983ce02fc1d883d921ba00e419c534b8026007428d90f50a3e079c86e83d9017d4d2628d8574a68f4d0c2ba53458aea4b949a1d2bf10e54d0601a904ea67f0c64294843b06754cf63ba87f510364b92239c31b06b111c6238849d08e54cee210846ea673013404853378cce14f428b5335887a0cea999d32d265e042a998c03901114cbe13d8816a65b155422f835ca6574c1c02f877390ee0224159c8570ee50ac615882dd05654ca602492f4a56b04dc95a532782724c82992c8a30efd4c8e09c819702f24b5c04453218a9a019c0bd531f8272039c141817b02164c763d9827b910a1e5213bc27b05ae09da98dc6f709921c8498cd1f7025d4c5e269846aa62b135c3008736a4870c24921531385e20bb41778c2aa623126c24a83070e754a0e3629282a61f04fc0278164a61b132c95445e5874e0fc22f0c5e509fa1782985c6f5096e02bc95185b503ae4c2645c87c991221f22983c54b0ae94c160d78200a60715040b653018b26185297fc4fb09fa185297ec53907b2179297dc78b078e200c41552f9915a204497251298a9615348944159826e00f40e78158a5ef027c06a52f5813e02fa979d22305d219bc124418f828215940c747f385a6200c3f948c5852a23143f0c8ab0fc14bc625e844ca5df108c33952ed9026225e4578896837b050c0de802ea5a3017c96852eb850a05ea974c0210a2d4b9e2ac92e586360d6a971c21125c31cb430a52df842608c296ec31b00d60d7296dc7a91137221444d52d98282158c28b52d7a4161dba96ac06d255d4b4e9058872a5a30c6c1ad8087259f2044456876ea59b0e1c1b68e34a5973c0c12b8e8e916f110c45b8833915620ca964c2d30fee23043f548b3826e48dc0ae476191661d8442d84e0a58f0bc438352c589621c12961c31906714b0618d8356a57f22b440852bd850a2ed295dc13702b11c1e37a87068e0b1bd438252b98dea0bd438346698dfe19a295bc3190a3e0de419c46698cd212a295ac2570a4201040ad52b38a3e0df42ba52b18272019c14181790f5f0b043d788ad0fc94abe0dd80a301a94ab63508714a557101407052a989121382953c4b9067e0f72952c6fd09aa1b4439d52a385ee16d438552a185e212c4263929f89c6122618983cd90c2218c3ff43c7878e12241e6529d895a11f426e529b8df612ec3498718a40712dc2d5920288cb11943b2879c8e2f12fc38b5299875a1c0426b86070e7a0b7c2cd52978df61c5438b86670a6e145a94ac13f009614fc136816a8ea31dc43a7c0110ea21d3a949c6fd0d761cec24e8672a523138c391928fa3ea2162946c3090e7d4a2e299834ca51314d42c352878a42056214fc141053e0632942c2c70ddd4a0e1838738a50301ec090527f8282157c0c5527d8d6e13ac2ba525b8016000492d527b848e0ba293cc69b0dd949de11f82aca4eb0bc418952738416062a422c7a70fcd1d5e3ab8845090149c60a0818c8e7f1bf439f47e9910a1fa2937c20b0fb549ae190926aa4db0c8409f8053005d09be134826f05d149ae1aa841306a549a62168480a4cf12e4254489da4ca15d23d6c00900021eb23c6c8af0f191d6e3ad889ca4cb1e9c43a52638a82014c1a8526190ae203292fc64f04611f6e0a081868f5b03ec3ed84808f4f22bc3d3475f8ebe1eb292ec209040a0ba292dc51f0aea48b419d5259910a211292bc00b000248cc19d5255895220f616d81288f3320f43cc524ba4961e62929c5e704454946094849b05d11db63cc876d10b2138a927c565031949360a0818ea497230442c52498376088a923c4b90895491691c84e2a4871bf426b86130e7949063a18daea45f147c292862888a312f42284791910a1e4243fc8a310fd1f6e917878c8ed71dac3ed523f8df61c5a91ec8af100d48ee43f88a3101120e646088388f8f22d43e35239a3fe216a41ec8c111611d963b2883ca46f203442b87aaa46b12fc1f05233890248c6403922f915e210a39cc6fd0e7148b640388af10e948ae2c985dc911f223c31248bf8376087a447c8bf1182222a3b3c767111d48a68fa88b0a44f0ad4912c2e3044d488e0a1814505d148860dd81f0a43f1bec18085d90e3148763b3878701c11e26907830e8ed31da43c4521b85e20bbc62b52198ff21f6645a87d8a42f0c8c19284a8a403480431452158cea1132909c23f242306ec17c82e8a41f47fc3fc520d85f208c40f8520b915a1eba904c0a701c1481e4648867861e20063b588008e9b1d3443384f88fa722443e947cd91821f32902c4210899480e312870b240322348ffc8b5116547f6189813123f71fdc8fcc8c10f3147de46387a190c61e828fac8c1117d47ce18991f1917e23043fb44e7899604ba272c4e7090e13928f7c3ad07dd) (ReplayFast.packedGroup 6 0x4cfc9188484a63f18642b7531d80ce04e49bf931d2641484e1be9334a3df010c99a471d8a721c7287dc305242543c603893588f6f1fd43db477f83321dfa866c497270d42ae14d82e8a09f035411592f70462028c32381f29fbb0e9c1ef47958b2647ba001c003023e061a0c6c4d52519000e827800321c6152c86690f1031a42ac0cc932d263d06368718003219a43c41b8904f0a960c6c0c3814100e24cb484280e708b23f741ae90fb102e1594442879526fe09f40c6532d8232061a98fd08508b24c7a975c3210cce4cdc30486d2a5a7010c959922d26691e5e08586b726da1e5a927c19925d642ee9698574a0330504154924e9fbb0c6c9994f75a68615ca403c4a308e9061e7ba818700be438a0c3c0031eea4d040d190cd0236061a150c141054215940c44187a10a061c8274339828206340c5829b24b9061e0018f7521c64d040cd90ab0282068c86690bb030e01d419c90fb054215949a581888673000c7ba9341033642ac03a901900260dd418d932d08be204c9b288af01ae201c19c8fdc830f3dd4073800321c60dd418d9341033642ac0a081a3219a42ec9ac90fb265a117c40b88850f2a042c13e818703194d660a09366a6833dd4001935926814e96221939790b620c645a8830a66b0c6428f93348cd30c6c9cb40eb8cd212a4075842aa5fb079c97e53a389ae12a29cfc1e704654d067ba90e300be4e7c9a0433b86320cea9d0c13902f51dfe09c854d0efd4d2e10683f2830f061c2b1820b07e543d606b8086867342ec7ba8003003a4d2c19c90f4a73f1dd43fa881b000649f62a592e490f3153409c817b0f6e1fd443c88a924f94e7628e9306a73700d4044539981a200ba9cbc45906b94d9e2b29366a72b48b498353918c264a329aec54f2523162c434c5f309f222044578868a1f3019c98f50f789721132879c4c9252100362a7800c800743cc871831b272a015c9cb8f7500de01c484290ab0ab2000c86686df0dca43c487d90f908b20a3c9c850dd8c6e161a001d0e3272a4e5c7ba80712156156409c806d203201bc8428057063643cc14180030ab6157487b90fb03f6117c9ae4003a72a4e5c7ba8071215601bc842828321c6156409c806d2032015c18d800306c243cc878836508b2437485d85330b0e18dc87b81fb26b94e4632f86b7272222929cbd0e300060dcc878487d915e21f29cad0e300060d84878837306ca3dd499c90dca6bb4d740be43f7874e12a21f9c3f3093e0fda9c9c197050a1ebc9755391910a205c1af538f819e1dee456877a8be313e443585f11107228c441535d8f6e1fd440d835e9023024c06747eb91821fac169400d8b161adc45088a9115e1fd4434879709f20034085400380064d7408f8810a70b039c9bbc43d008603ea408d0f31022000a9a7c2f904f120468718811215615647ba935d0dbe1b9487890fb21f20a9c22b865f1032215c45386b7051e4e12408d35d00ee42147ba90e30dbe1b9487890fb21f211641538811115a21049a75365806a4dda9aed0e326ba01c48558559219a01bc84282830636015c9b2479388b21e4a9c6c7f50f2d4dde9bb8084a71714bc2c9862b0bbd4dee27492e4a6ef1dd43fa881b08e54d767ba90e300ae048403b90ab219a065c9ae479386361e4a999c45f050e4cca9b9c2fd04e11e4e0cb855926e60d6614187768007000c7ba90f3023e046486690e30f2642141ac90f108b201a41c7937b21b90d6613e828306b11e4e3c980690122006402690dd209e4ddc87890ab08b2157c0c6827d10914e2636582b086b30d6485546b980d61ae29c3c49508d54d6e9ad92eaa6f7413c424c0e7087a042c24087970fea21229bbd0cd05061564034831b26cb43c422c835d102e22143ca936486a70c841a95373a69a0d729b1c4a3093e11aa1adc807115e01ac1ad47938232421203ec8ad0f25000e879807d000543f614386b68eff0a0c0bd471d864201449bb46b9a6ae4d34975407da1fa01f235ac3a707e901f63bf90cd2176065c855807d21c6157c0a0818d04fa44a487b93731032204442b88ad114e2104878936321f6115c24084830d6a12b438e86b8a6c71b5c15490f9210a11649a7d36309011dfe3bf934f21c54bae09c92eaa69f4d3c87d938726f642aa9c3d0bb00be4dcc40888ad0ede017c9a0537b80ba0a149bd8776a70b046c8425383900e10f4457884309094e062c585b6a6f71edc3fa881b26f54dfe073810aa6fb082c93f537b80be4b9a9a6d34d10314de602e8088a6ef0f641a8535da6ba01749a0537589a612a29a0d34101114d6e9ad87b6a6a74b9c9a98810a6e744a487b93718aa24b929b7c6bb0a2d0a9e02f93568547135c39f408b85460a9c1744003a1e6022c001877ea6db1fd4454480d915e21a427c475b8eb620323bfd0fd21990d6e40992e68007438c02f831b032e42ac85d81410abe062c894820b03ea43dc80c855106b6204440a88ad11461dbc3bf80cf000602129b5c13900ba4bae2ab92eaa6d3164c2ef5367854206329b2c10b01ce413a87ec6e721f94d8e21f904e9d73070c17446b99d7243f235ac6b909de1ad275cceb90dc243e432f86b70d6a153c948536180724cfa9afc54f0be5022e04590f28eef04e42ac817a853f157c14f409d8eee02721acc55f24e1022e87183592156017c045935d8eea4d6e3fa881b25cd)) (q (ReplayFast.packedGroup 6 0x114413b92a321d521c643880711b7532ee207848290e3047c4578097023221c4804900720264074807901b211e405a45ac45921f121c600183f310e241fc865904921a2433c85292e708b2204c5ae923d0192200c65d90c90c0a1c746e5861f21a521c67e8806110e242a482290ad08b211cc5ae881704f649649bf848304fa103c6e580c90c0a22d2438c061050621c49b6819921ce414c97384591fbf205c13d937e90e30a0c97190e721ca4134438932726953f4684390832086422483d81990a9a4b9c84292bf210221cc38e934921153f3614192e29b77025c64bc049012122d664b8109197522be00188b5000622bc29983f310c64dc2523c1410ac649c4017824501dd13b68f790b4812f025c08c8003116a13b47e690152012406c1de901708b236ec803843d1b8612e42cbc44b09460f72276c4ed0006025c45a811907e622b4927844b0b2e291c86f8fdf01b20ef45ac4a479fa2291c22c8dbb16ba03642038fd70c6e372a523d0db1fb6291c8264fd19fa642048218a47877a10f46dc4597874e0f72276c0030232025c45a84ed00c2047c1f988ad249e112c523859721ca437c87f8fdf007e4ab4734c54b25f1291e06c8fd71fb63f443d8c07121b9165e45a84ed0b2e11645ae4597a1b6413421e8b5a89db3f4c84490832102152c032803f25f24ab226cc45908b643b204bc11909da3f342cb804d0006406c04b87b12039025e8048e69202e0c6c03484590a96291c1ae8813102e496424184d909b6401c073803b0e9e120404b813108621e8c24944ed809a13b43d8c53306a20d4c25c83f3074e156c1ef862b0b0d15e61a8834f0a7a11322bbc57909d215da276c597009a046400183f309da4ccc3d84fd988b211cc40b827b26fe411a3d8c11f1fa203643d84fd19fa63f847ea8fd11fb23f7c847c1990506116498e47b196ba2d7c3d8907b08b242b23d8c06525ce206c3db87b108b2433c3bf90fe8f63421c22b9091211e4c6c3938b6489db047c84190e71fb6432c8268061012a039c01d84ed266642a2276c13905061dfc0cc817b0f6213b43a7537b8a723f729b6d0cf21fe06648564597a6720084026936d0a660d4c1a884b906420fcc2ad85870c560f7c25185970a2e1a2c2265371a1720dac85e536d915e000a1d5c3ab01494d9e75b84a8a44f0c14913535ba6f64b0a9a0c0d91fad4cde91692eaa6574bac28f804310ea48f419d53278e3a43a2991d1f9025d4c2e1d783f4a5d7147c2b952e3a5ce4d343bb52ad877a4ada951c43d04b63442883d0ad26b6441a901d20325cd4a1e29c8350a49f127425183f0915f22bc872836d21fd480e40d87b702f147be85f81992145437610688c18ac6062a45ac8b521ca0d8c86f48b586ee0dac86d48ad892a22b207ac0f500231e4400848af87060dac87348ad89320fc2075d21701d522ae2b092ea914b017499148a386ea4caa449c6f5240522462a6924e910b01749c9479380d61e4a438c199264d21be17b930a90db0c849a0486b86e24e72431c55b21b92186190933686b301ac1ac48578c764b8a42ac137250d214e37a92a290a31bec956470d8dea1c320abc13702ad057609b815c82b704dc0ad433586320cd219bc319066d0cf618c833c82fb04e40be435d86360d720bcc13902f11c7e37b871e8e4b1bdc39247218dee1c82384c6f50e110d7e18d835e8e171bd438547238dee1c8a401c37d23dd1e8e40187a28f17200c3c547ef90c61fba414c86310c11fd643188288eab1fd43aa475d8fea1d723bcc7f50ef11dd63fa87748f87215c3e1475990ae1d62423c857108d206642b8818904f224441347bb91221eea3c3c8910f0d19964558664808f22ac02347b991561ee23f6c8b50fd91efe45a87be813b22d404e4825916a20923f8c8c10fe11f7646087dc909f221445247d791461f5a3dec8a30f7908f6457823c8ec722bc3b1474b915a1d2a332c8930cc913e643884f8909b21bc27c484b90da13e2410c86b09f1124e42a8492903f213c249481d90a2124a3f8c84b09251fbe42984928fdb213424943a590420e923ebc81d07491f0e40f83a485a71fc416947c18fde0b4a3dfc7ed05a508f63eb823c83731f040dc47bd8f7e06e23b1c7bd03711d563e181b8808f1d8c02340118eaa00423a9c75300211d2e3a580108eb31d64008475d8eba0042981c06526e11dde0358776854f0dcc15352ef827e4c0a293c6ff25dd05662938158a62b1bf498a52e780d64b9a38bc6fb0e2d4ad60cf92b4a5170c8494552898abe4a22339c6ff0ce507160a181c48e6f1bf439b473b8dfa1cea39ec6fd0e79062e0a0818a831305040c4416d827e05b20b5c13f02d5059e09f816682d304fc0b4434f86420d3a1aac32106a9166e380859a8e2b1bec38a47138df61c4a388c6fb0e2109260a2824888570c942154165827e059238cc6fb0e310d461908350869b0c841a6501980ee40629b2c4d727210a7e03b829ea6b301d49be52a5860e4a92931c32124c5487e25f921ea69742a486d854d21094d1e032806b201d4d061ea8350a5a70b8c16f82aca1c700bc284818a86af152c18d934706ad42ee210846a8ef71dec402508586fa4b4a0c3c6930e91000e0c38119000505ee2a68139217605ea001d085000601a4871527380e20504939533589320fd2999c07101214cb63028656a643) (q (ReplayFast.packedGroup 6 0x3f32460d0091fbe4754523809f009201b404883611182442c29091cd0a9615cc439908b2266404e10580d4918301b4024809106c240247ef91d5013e078405f816909f60d0493991b7118244ca804cfdf013e012403690090122442c0f080bf02d20d0426088709fbf027c024806d1fbe0244804910b03c2104c05f5009833e21227efc06d009202441f591e70a8e0d841c691cd236e47747e6cfcd1fb74afc26c8fd9823242827e6c51f10e64c1a523d17500da18748f3821325ed23062a68a4711824baa523c875247a477440190769183185c30e91e725be45d2424c11f232920be2a6819b02f11f7e3ef8294902301740cd939a866f010c19b477f8a3e4e547f0421b843623023bdd3371fc119a67e692c089b301a433442058d12145a04bc85909c1022e045877f07e61ec4808408b8efe3f7c038855f24e209f404b83610006046426c80d9011601941f985e7225240247ec907c811701c42af927103160e3c1b090e521b6413484190b900c2081404544d9812e0d847ef877f00e2157c08c84d9011e062c0fa83f30bce44a483e877b08b240223bdc06508e6242440a924f264a204452344d98232025c3bf8fdf00e20e3c8729083209a436c2af818b24e207d41b0800307e6085421e804300c21dec045cfdb1d6e09f4424808b09b11dee04a83bd0ef5104601f83bd082120b627087ed10b51046208882f105a48f495f935a9fbf404c80e80650006025c1b08393009a3f7c9a090bf217a152c9728817257e496443988ab218214e41ec8355085a0464240845920f93f7e82490ff203a025c032877f07e6158c0388361023249c4829908904fa11647ef8472a093025c1c983f3203a1dfc2b18065012e0d842a592e5102a4c94026832100e204640c581f5019e024c9278a46a08f08fc13850458aca062a821c2470a4d407680990b8a037070c28b5017893a128c1fa501588b61ada809c77f201f01c486e83f2a01342f486e9102a00f152c28f93448117048c0454dbba45a15ba3bfc77f20221dfc851809706c20464804811f0efe41f418d8dbb071e156497390b71026205c40d92590f6e401c22c9013208d40263bf90b89b770d8427690b920fa36ec851500780c604e408f8119219e421c828828301ce010c0be80cb0e9d21ae1dd92b68eff025c1b0877f071e21ac807901b202e40549a385590232402422c835d102e49648035013887a1202803c481087a401a435c0970efe0e3c1b0886b215242b48538065023241ec22c8473102e4964240843d208921ae04b877f06c221ac80992e710361edc2ac831b00c604e408f8119203a433c84390510506010c073817d01961d7280ed2e7102e4964409923d203a1164240843b087a41543709056a03b410c021933f21221b848464337887a0cda809c09706c24b9c40b827b00c60e3c86f811f02324324840904b1fab11649bf486b812e1dfc1c790db21ca0d844354871874e0f6a435c1192106018c08f90cb209a0a0c42484d90db643ba3bfc77f20361dfc04b8361215a4394438811f10d53f4e31d823090d742b497392bf10e6018c87f936d219e15d4883851d22121b54882477f812e0d84435900f203a405c43893470232402422c835d10361edc3bf90129f9b496440b4dcba6ae115c8f7486b812e0e4c0268361000621ac85790a900ca152c9728817257e496443988ab216214e408c907b08b2372c06c8fd507b249a41aa4dcba152116404b83610a964b9440b827b00f62bb46e581a50f721fec18a8b4e9b9741149bf82bd169d21ae08f809706c221ac86890e725ce205c13d80630232422482984591b9522ae28d861f0add21ae04b83930232018c4388361000622ac06c886b2196412483f92e708b2205c13d925926fe1204147843f21ae435436a90d890d70d840cc90ed10e621ac7e6828321a63f6a435d08310d63f4a876c06324164afc3bf92e7210522ae04b83930232018c1b0800324620664865904921da41fc9738459102e241413d925907e64dfc240827d02e210fc58c88ab21a948c61c98aed07e622b49278aef11aa11dc575833f089a2ba42018af10c7617f42fb88610ddd47be40b92590905404e08f9012a1db41fc86b82b1051e116c59f50eba706200a864d081050643223a5c1030e9543a6081874e9eeb4b9430e8f74a1174afc973486b86c2421c43585772692423430b908b21221c3c97e50d380c605ec9d090d30a3a1ed4905881910e64b9c2bb90eb0c2e4bf438790eea1a7018c0bd93a10a361ed4874881925cd43169188334a11f4d447f0477b819e1dec19b40b181621d3a7f0c03f25593f46294833a9b773f3485a4cbba17a116c86248af809a14cc1a848718a9a15648734097915e025c024811910e2402480d901708b201a408f90072666404c80782830ab24dfc997835c90e321c445780970092046408f93331b7632ec83e90bd00ca1164239881704f642d485190471b970a0c9bf4cbb915e21c404b811f00924ccc6dd80650636000c7e88cbb20a2433c85680e702720a0c973855910361edc0be81fb0196440c3ae8863008614cc86f4cbb80ca11642398b5d07e6205c31b92591976372a7e8c871023222bc04b811f00924ccc6dd9087208641ec9738813247a3f44299853121024234021933e9b7742e46dd8fd190c60fca6ddd0cb209a4394299853121b6) (ReplayFast.packedGroup 6 0x6240318fc71eb202148f281a303424654885829d053642c2042d1cd063642840318fc700b20ce48569195033a442c85490030066025406b80850ee21dbc95f92e508e613cc87448b58062158c82090d523ca44a431b8077239a428419c91ed0ede4afc8e680631f8e410402c88b508e50ce60318fc706c20da419c8586a1ab41040318fc723ce43548f6c0631f8e016487a900323da442c8f7c037011147b60318fc703c2013c0b48541266246da8f3c0631f8e410402c80631f8e1dbc95f91cd06ea49f2116c20b045943d6019805921e9441e0318fc72207017c8e650ff84da05aa876c05306a5079691692c2806300c48f280631f8e43548e680631f8e0794873c03520ed3dd62a38f7483cb00c48f280631f8e017c8f3854703c900c6018917483cb07949aa50dd8a660e2c436c05110d9435e12c90d6a1b714b496150d78a56056a853c36925c900c686980631f8e00c48018033214e07948f391cd0aa24d52846c55121194246327838b0b0d423601980dd25a10ea61d4859a9fb708fc157403180c63f1c7ed8031006e42448854fdba14e07940318fc7211a44cc7ed876f21ae02227edd1e70aa6429c95f91cd1fb64b92846d0a703ca479c0318fc726b2410486b908d0111435e7ed91cc908b211416050a780c63f1c02e805922664d64820508fa1161dba7edc0631f8e3f6c1b48051236d42363b792bf26064732809c1f511490ce629991b683d3154c02e80db03f6021c96b817883cb479c0318fc71eb207a4009803120264794869908d2006014402791b7221641dc0c9819d0a5a44cc8ba91950abe4d6419c904103ca016485391d501b602143b8923d20124772846d175202647940188013211a44cc2a991cd00c63f1c0c9910b00a646dc0cb919500621b948ee91e9267e201495f84d902364282846c0631f8e4d6493f904103ea016404a80d7010a4e3c3b75013802600540318fc70336068489991752216014c02791b720060e048e680631f8e423c809904083d3479c0f4900321a6423286ac3752399434e8e680631f8e0dcc8ee508da11a4732864c1df04d60592856c6e723d942360318fc71eb242348ea908f208242b48f2819b03460684899919522ea442c03a820b0fb6062c14d829d09f642c60b5816904d6076c17450ad80c63f1c7ac917526b244cc0c981972216465429a816b02d2077c0ed826705d2083c92f508f8066035c847508d8aa2017c01980dd211a4b920f4d1e700c63f1c0f4910b0342064c0ce803723ca44cc8ba919526b20a7c82090a1239a3f6c9818813102e48f492c908f01b647547ed86e523ba47a422c933f090246dc21683d507160d3a7edc0631f8e0d841b783691fb5423e02c908ea14f193c11941e980c63f1c854919503d244cc0cd90a6a153018c7e381a3214f45d48f2909183c2415a0f4cf5922ea07a40f08169261e13ec27e82670672497400e8189038a0a74174508fa6064236967808483d309ac0f4406780ce0a0c9d050898a7e05aa843c04506ce056c9329306a10708fc18282aea1031254237507f85f2488283dc10f01dd230602580711181415e29a8168a0ab10849ba505389723f72826c0450a5a402412b900f901e1d7c0ad5009887a0cea031c06322e907a60f481649fb747548db853310d923062af8535102b49c40c5816b21f605a219bc54102d5018e031913300e20cdc804901d236e23048ee433780c644cc3d891e700e20cdc82091cd00ca4c0c40a9325201e400c04a904d23aa036406781f50fb609f408c8fdb214141368ee8063226601c480e91b720ee403c801803b066e41043d891e7239a4c0c409923d087a484c19d91e50a32157c825c3912093193c2c3501d809a0e34048500f866e410403191330f62479c8e69303102648f40389077009202448048391071a47948ee8803236d40260319133066e403a7efc54102d13f6e19b904100c644cc3d891e7239a4c0c40b827b20ee039c032810b116b11648ee484983c205a2031c1192142473483b91dd116a0cdc82080630ab2136422c881704f64dfc14188489fb3136422c87578eae205a7e6c6170461291e0258164916b477445a91e506e2473245ad1dd116a46dc460c365239922d645a91d50c9e0d8419b904100c604e483b804d0a66250c436858700de400c2a291cd2142025401d831b01ce11643ae881b06bd22d68ee836b23990cde83b806d116a0cdc8db894323ca013404891cd23ba3f341b08119214201a422c84d9102e09ec9bf827d023e46540cc926f22650cde4248fd906c222d40368f59148e442c025833723ca23047e68199200644cc939820b09f61f6c0b4816b239a08fc0ef81db05d20a94850823100d2105c972908f23a90cde0258fd906c24d641c88535226647748e691d502d215640f09003077a41dc19b8fdb10093f6645a806d0122012c885811f232a291e0cf819123ca4d6489948b580da477483b88b523ca250c8db8043148e012c885852d023e465412b815b0f521e449c28fd8948f01b40488361148d250e026838f012122d608c8fcd23ba41dc84291b700da013404891cd06360d8446090030076428423880e709b201a422c88b51026250c899874f0416024c06a4a47948e47949ac9133239a477445ac559023e04648ca90a1116a41da523ca4723b93f362a2854d24e644ca523d1cd0a96)))) (q (q (ReplayFast.packedGroup 6 0x1e1c07080a723f2216416a84e3287712ac09454398eda04c2a1bc4151fb950ce1848ca7169203246c384cb02621e7c3c3943316920fec20784051b1236043009435874e0fbaa19c0a701c22d22a18c3090c061ce29b7c6c126dd09fe0d7830d05a609fc0fe542f809e07ac0b6542d8a6e4fba451c0390a3e228aa15c0370a42228a417c05d105d50a628f8dbb26c14c7e28d931ea84f15949385425808a14b419d534d89720e9c82a406789b24d3403354239eda40bc0cd901ea843097c0ad4f7580d63dd2a0fc4130bc950763498714a83701cc08b54178a5a505a807c52d008a403aa0cc06d07e1480e0359202a82f0114a0b500f84de097c80752bb808a14b495d52e980464ba2a0bd2c3246e4aea901c559240550563338516a48b49143855411809e50429b4c05326d1504e0288396a7f7190c2af93faa82314ec0f58168a81f218c1fc540d811a00baa05c39301214da60f19368a81314d4824540780be201495f90a6a80b03041f854038326021a87fd0ff089950062688130a7ff15bc9168fe0a7fb47ec188508d8f921ff207dc36f2119004600880faa7f714bc2c353f98d8611aa3c9c3730f254fde2ac90f8a7d3140c017438d8a7201341c693e8a7eb1d0438a50e789a2439a484c2c504e92406484847712014fce21d8940a7e3017c1ae53ef8b264b629f6c32107314fae2a48574a7d30f4c1a853e7832e02229f2c5050bc52e961428ba49f8f115c7e353e391664b0a9e3c4cb278d214625d82fd10a11d5e22b875726ad059e1368166a7c316f42e48516a7bf12c4934532f8e8e4cba9eec7470606130c9dd923f0d121a7a3fdc7e10ff54f6e34d8450a7b3108422553d78382088a9eac32106460f6a34fc5c70b76145a347c68f0d3e145a9e9c4c7099236aa9e8c3a727960f6a3c5c78b10c94f3e04180e4a79b15f41c953cb8a7a0d4c9e4c0bb0251127e251849f08dd4f1e09881d9a49613820eac1d9059a07529e2d1f523f24dd409885e7278703041fc480789a6201c1fc53c188424706269931708da1a9c07f931aa34f105435a4fb9a34e3ee41b491c0a77f44d489d837f1f094ef61b1837b1f314a8e37a92a2a7770c0c38a53b989864cba9dbc2ef26794ed626983f8844b1b0c26a873a8443089416f8220a767134c087846ea7631d143619314a75f1b0c9b253ad8b9a0f6a9d5c603274d4a8e951870aa6fb1b449be52d3a5a6087a9d4c80109254e9e184873ca73b0c3c9cad1f10e414e4e3e681fca72314fc0b4538f8aca06229c3c1af10dd03be21480eea6a713443599352a70b01d43ed53838bda4dd29bec115055d4dd62688722875f0ebc0525371814e07429b6c403111d4da629d8168a6b712dc385483b835e20ea9aac66d08554d4e084872523ee04ca929c0c124a54d463f587c503a54d2e8639177269314ec0b353478d8a1cea9a2c14903a60b4413153418a7e14ec38c533d835e075a99bc5b5096e1c32997c303247d214e25b8852a64f200441553258e8a180c941531d896a1c2297ec53726d14be6259862507920f1c2f485eb07460cbc19692d78eb22132967c5cb0b7e145a874c2f50cfa1c22446c88f0c4a1234874888ca56f0afc18752ad8bda1c8a1d9c3b308854aae9078708a5471fbc45d527f8f121c22937c6a701fe0ac2934c30f24cb483c385525f889a128c1ef52338fea0f0a918c7e10f39484e29e8350a3db062430683f2a3d3158c0c451e7896e1c228f2d1f50e454776122842501dd47560c99118a39b47fc38450ed880e43b28dbc42108d946560b88292a2eb01d401751338bda223a894c5ab0e09442e08984709127101c44947e38fa61f8a883c5cf247d440e45d882909b943b62d5888f911e1c8a874c8250791439e39091f70261435617181eea1a712341e450c98fde231a419c833088542c63598720a15b08dc3f547f58fea22ea855c53f02cd42a607f86a7055d428629a8166a0ef02bc0648131255641063c3879ea0070c1485582269f8f01741b9855901124b3c1ae4485887a121492c8043101640227acc43d008648cc19d48458a6a012c0b44085a1ae09644224063808a435c91b933e8063018c7e390e7006202148e680631f8e0fac8ea836f1eb13f4e2ac81789eb345d47e9808526b244cc8838f5900c63f1c9a991cc9fa7018c7e39103239a018c7e390e700c63f1c8f283750a964cf47ac806301123f1a7e8c54d00ba20bc9d082370f8308043e987c09f9b18d42c3426f88823f42051c015014609bc0b54f59810a00c410d8f592265086e03a821a9eb3018c7e381970336465485691e4916b1534959483b8fd61f140eb4811809e05a22ccc7f70625021683b80631f8e20448ca80852266065c2cc481180c63f1c83b8035010a44cc8208059215a47940cd854d22ea47741c488110ee21dbc159923d241621dc909882f236e07d441d8fcd0ae520ee28c85210a3a442c8f4805321fd19ae2a090ec8b3300d482080590b32434c0444599a1a61dbc95f808522664b9c8e644f38cd60922239c18b21f649c219cc83b08c102160429174853b150402983548537107c24940858062158c82080631f8e3d6410688b50316062400e8013010a18dc8f281a303424654885829d0536432417481db0b320712042c031041a158c0c4808509fa185426b83071fa61cea042c031041a158c0c580770026) (q (ReplayFast.packedGroup 6 0x160c34c949eaa0f27e415e894caa0b0af48a3550385f2484491182430a2d52ae25c833f29561122a80c1fd051204aa367c0a7025116f636785bca9ff0b2414b54fda99253ee3008417045653aaa7cc4a307dd53de26083daa9eb087ca7882228d9b0c2437e86cf0d9a406e911901b05d153ce0279056a413482409454f180ea49c2a77c7f70ff247e48ff94eda9ba1c2aa75c5850e8a1962924c309249153a612182e8a9cf0c841c954e5896e29c2a71c0c902615386084812aa87750ec38454df8b1209e2a6ec4870261536e0f0829d29b312f409454d786460fbaa6ac05106a9534e3368516a9a305c489054cf814e0392a66c0710fb552fe19f83da84cf099c17454a997da2e5c25a85ad0e15503617c8d29898250322e4c60f0a2d0a5e0b994a9052d16f63668516852f34ec68382f1139e274c14b94cd191a34a469c85850e8a534461381af297e1f14a658d1f0b7a1724a6754d18e8a16144e789d30b7e172ca67d36f0ddd34a62ce8d0705e234a2a66d4c90b3a34ec1788d391a53530c68f83130ff247fc69454bda6de4d9214bcd0705e20a5ca5e54cb8b6a523aa5fc74523f24c5436194be852f341c2c287452992323437786a70d861b146988cf7175e05c415e830d0fee1f740848296a9931d1492154c7837e0ea2a5ecd071a720bc4a618d1f297a526469c8c270b5a341c1788d28a97b530ca5e8d1ea98b1bc4375858326dd530e178949926b553063629364a95334eca548172a97f032469894b7899e04c2a54cd0705e252dc3a294a8a96f0adc68382f11a720c543fc91ff26b6347ca5b859d1a531c2c38384b50cea527469454b79a0e0bc469c82b7062a1fe48ff935b1a3e1ff43b387c7296e1b8c36e94bf184e16b438584ab096a34a419f8449093a128c1f083db014e0fec99e8625191a179c94654bf9a0e0bc469c82b7062a1fe48ff935b2966347aa5ec4c1297702f4427c4131fb9212e427884aa9671304a5954b985fe02f40f854b7858e33dc9218c8d175e08c40b8916d2242046c150909708e245f422d8d30a96b18241d454b385fe5032a54cd07056e4c543628cf70d8634c4a50c30d29131fdc8fc94ac82e734f470f8173059212ac6d882f12942167438588bd10025224a5454a19c3e05cc1648db1296a528463d94b329470bc4a4c8852a94336c4a44858505e20c4c5ff87f70fba52843768d790d4e0af4a5154b59b62387c70e82f106261fe48ff935b296713046f954b1856e0c52a57c0a7292521260278848a95b0424267812ea40316ac203920126b552ae25183daa94f0be4a06c0bd02514d6e2d5935a82e7387c6d882f102e60b24a06859d2912529c38588bd100252a65ff9453293635e2a53c4b7096a37cca4e8e06a94b1afca3e540d9b620b245ff94890b0a2b4456686ed0d4e52846bc9453057a1fdc3fc87dd23fe528c63d88531be6106417d909104ee09047ef940d02320e72a06c2770252048402580b72819528e5688acd212208d416e82e304860a4c0b7817119ca5204114947d043d5286a44949aa93f0d042a1549d867e11420b9ce1f1b621d24164817329120bec13b94110251526e11f90909597145ca4881810559162617181f282e7526c6d883610de215fc2c18bff0dd61a9c1788ad1159e2b2c56683130fee1f748488235048608fc28b8d790da60af41498453232605cc2418589292a465c8cd88431c0e148c33b880ca93736c4a44c2f12912526645e949790020c4aa4ac42128f1522633a869b29121c22a49c14703a9524635f86c90a2d523e05781d6a91b01ec072548b8f9a1fda2fbc5f70bfa145aa44c4b51c0d521e17d8128a90b105c32c548389a60fd2a40c2f904520584a3fc1bb03dd51f62fc85ff0a2d10461b18410a1e71bdc8795429871250a2033c55900cd3dd61b68f74a7bf0bc49ef53e780ba4f9a843c52d210d1dfe1b6877e8ef70de43bd50eb86fa43aa803c367200d51ee34d8908a79714f49e55479897a51229bdc3a726f54c7e2a3931ea8ef14749f554218a565082853c05f214d4df6183937ca76710a49d9509185f609d245ac1991169402629990908df3010c80446658df2199211ec13d047906e609d81b88eab04ec3aa47bd82761ef23b1c13b0ec51f5e18e87d6874b0c741d247c3863a1f0aa3ac4d10e41511e17e9446a88b135ca2250db808a436a7e9c06b1fa54cbe261932e82cf14fc0b350e9896a43a2a39c37f26c109be021826ea66f0bdc99b54718f124ae2a17c53b285d3f7e0298fdea777130c9dd48af871e22ba977c05325dd51be37d83030e32174c2e084a9084e145aa36d1f923ea51ae26894698e4204bca33c6a701fe11baa32c4af0806138a484c23f1211518e45e9461900249d2858c4cd2161517e35f86c927c15176177830ca7970d3426093caa8b713448fc91f5025e0a1c3905459899213829bdd37b07b9515e12091749cb7396c254446588ca04baa2ad1f50e3e0a2c3f55453857a0c52a28c1312082038a008c09500760042a27c0c102615136270928fa51e1c82a25c495093a512634d844ca88f1a543895175843e088c04f9174a1ab0be486a8272a88b18343608736a8870fec070543d8d861baa869c0e10f021e0c8fc882521a604c2a19cd8716920b5426b943d286610146c09441898204a2a1fc5d90e2d50f61848ca71692032426581310f3e) (ReplayFast.packedGroup 6 0x3364a9381092a560c3288fd4eb17e9446e33a903188424bc2242c2350fd50a8e16881f705250a5e142829723da05cca7f8485054631246d685ad206253046575031847e4df46d281af0e4e1e6ca754485890a184c24293651a9a12141848dad054631242d686a7031a36942678109025e1e6c3ce87270fc206b4168829902de08cc10f4485854631246d685ad195e06bc39387cf090a179c06482008e4f0bdc3e381d72996029c6c982fb2881121665781af10de364c26b841328690a8e37e848521f608fc9be8da5099e0c1c65780c902621e7c3e986c5055a05bc10185e7054512162428613090a4d9437e83090e4e06ec6a68a23144e1a9c9d792431b4a1b5426781092a9a04bc3ce87e12052089c0b78299046a4842814c0d327311c9e1209210890b32bc06484850e4e179c6578d4d179208c48f48171221e447c10182870faa1e8409547279a9a47a4393448589ae0d84aa7873f0e6e0b746a68caf01920be4118909104e21a6c34c86e102be12149c287db205240c481680571b9512166578bc902e208c46d6911b2232416488b861d0ad2121488a926b2221553e6a68caf01921a9c3618da5099e0424098879f0f3a1f4c3f094d102e22f22a68c1fd05a20a62393c727195e2f2411894d0aa9b057c13b554ba25a427c141918ea23732bc5e4823102e2446aaa4c8531b25551e11f82fb212209c429f86cd02d24a340279538a9fb13049c851eda3da53f40b954fb8f361f1c3df81d1046a051c13854eb819252da8f6c2851446289c0b984170c0216143a29315288a194c35d92ce8e574e148f6428582e60a1439594eb29f555160648c9ea9d70a5ca7f828505f205cc300841709ae16143a294eb0ca61cf40f182dd04e1550e06083f2aa83465416881fcaa7f4bdc00992f49fdf16d40578feeaa7b0be40ee8270a72749d40d793930fed48ee91d85b6aa1b08a4a40950caa7312540945537917e54ce2b294f4aa5747ec0955529897252faa88d1fb06254e4617d9091025209c405d9390a97709dca54cfdf08a11cae14294c902e51ca607f81208baf0be413a450d82c209c2142c50d29fe0a5c0b98285297654dc36186d50d821b14a8885d7045e0bc418987f923fe4d6c3e381892a625274a5487290b5a1c2c25584b519a20bec09480a7276d1ca6609952b1871175ea9b872b0e521b5411895370d8a0bc418987f923fe1b0c360951126b60624a9882f905e20c4c3fc91ff0dfa488ca9986fd0b3a175c2e29528aa230bc418987f723f25442a9bc2f12a720c4c3fc91ff26b6135c39f82dd05be54f416a9536aa7b0bc418987f923fe08c4a9dc2f1212219d434d87070e12167425a94b91bbd54e6670927501921fdc8fc812b026203fc26784711c1d52ee178928306261fdc3fc91f923fe135c39e873705ba0b543619511297654dea8d8274a9771b0ca8894bb2a5f1b5c84854bba9761bc2a88cce11aea383c06494e089fb160c34c86ec850b05cc14b94ff0a1a0a1439687270bce0bc427e822f2a220c4c3fe87672a5e54dc2b3862323d216b46098c392a562e5aa9bc2f106261fe48ff951b0dd954bea97816f2a5954d660994a3198d54be63b8ce1035e49d4a4581fe89fb1cb439385e705e21bf427e951106261fe43fe91ff0ece4d6ca5d952f0ace188c11891e90b3a54c4a99d51d297154c66b08cc72a562f8aa97c2f10dfa13f418987f923fe52ec376552797420af464f54bba6b619d434d87070e12167425584b52976377aa88c23f055e0ab498ec56322fb01dc0c54793837e0ba227ec2f90bce338493a87f70f9a13f411891e92a591cc633a869b0e1212d470144fd847e0ab40b781ff035a0ba2142c4fd0bce0bc437a8285045e48ac398914722ee16ac2d682fb182631748b69275098203243fb87fd025247e43e68787014e04ac10180df0f264562398c5e718ee338406481af04021f3c3ea87d30c0e18343df87a10ffa2afc095945d297a0a041838d74850b179c17886fd05f21cc42b3857f04620a1439986bb0d8a1b5c8f4952d0626488c3fe90910ece0b8c311859d2972181ca888516850b08c4178914722fa549c8f4831322421bac3fc82850cea1a6c8ff931d1ad154b66708d7517f654ae0b892ab857a443a398c6f10d1a1bbc39987312555549e183951989ae1cea955c56105f21bf491182f10cea181c28b921724ea12ac955450daa3205cc14b94ff26ca143492186d50466549aa94c70b26de12ac90b55278d8a1b04184951eaa4b0904848552385c60b6480d552186460fe2a8fd4f52a3b0b8c16c8274aa3719d434d951a8ce7090c339551b8e0e1c242d684b518cd54663098172957f2afc5618516aa2b16b462e55099bde528c63b54bd84861a34949450d8c261434a8485c50bae52f2a84d509037652d4a5ec4d708264d94a6b86c106121bf4a81450da97a143429b816104ed143630994bd2486063418486fd0bb614342ca84d726ca1b542ce82f12a2a4844120842b095212aca8bd4990e15545617c84bd025207ac13b54bda97a544e0b0869904ed0636361818ca98b383c9ad8de689fb13f428185010d325312a5ec6130dfa0c2417c90fb24465444a5e81bb2a1d54461788ac313f229d44a6920fa6b6483ca29550f875a166aa86c1bb05f222fc111907f03de050404f807502be205490885092a170904017550982c2))) (q (ReplayFast.packedGroup 6 0x51d4a8d86a70dd5541617883130fee47d48fc95091aea0e9c858940126ea383ca7fc0c10bce4ed2a2bc117024105ce3818285272205cc11993d50e9235e4a828bfea7ab0c24921861326ca1b54360951ea7230a1417d9391047e424413886750a7e4ef617881690626013c3fc812923fe12ac3845391aa6e05cca2b828505e20c4c3fb91f923ea556ca5193911ac21344a3a90b1025e1a9ca9d8de6a72318142608415272253fc16e82e30a12541c9ea94f50c8e4ef2aadcc3921621344a3a8c6f2ab304bcaabc6a72a7703fc23853bd85f604a4302841529fe02ec8c78321004629448c28091277954de20b81730c0a515c17883130fee54368fc94eea9ff4e440a2878ca9df550ca0054ed8d1a4242a6ec401299f0ca41e3545782e60a14a648acd15a231eca518df30c0a10543c6537185ba0b8ca2b478d85f6130409480bb2722090407ed02907e503e63c680fd000a03e292ac60329fd42a6a3a90a9025d494e3fc8312a4930514a854731845206ec18486032a6e50c2142c1730e060a1438d87310e920be4924823f21f609c4252849b0942129c77981e124a94926178831305f234a43fc91ff05e21fdc8fc84d1025e03fc8fa94750d4e4dd42f39401018249249ad8d752162201c7075249a3ea358440390b11bcd479e15e89f4a31b516c5de5181a6ea494ca00473182e60a1417883130ff247fc3fb91f523f208a40dd918105ba0b94398518185e24244a9d867523cd1cc63988dd18bce4dd2398c2290376088ca8680c10b3a53b2142c2f905e21c0c125828524921cc46ea8e1d1a5237cc900856d17fd1cc617883130e0605cc92482f91a521bf487d824b050a106c17887f90ffa47fc3c395130e624d6c6b08be31b7a0af42b6840d24864d9436d918c8e63106c1788dd117f635d46f78731057a020c25b84012a9a0394385835107824602924c70304960a140b981bb045249246ea82f91a5237cc20084b705e20c4c17c87f90ffa47fc3c3870b0b3a2ffc0f88083299d492637e83090c0654342ce82290c06492406082f10a1b53bc189417385e21c0c28681730e925374117914726e233946708c130b5a0c4c3fb87f923fe516c3838c9f0cea526a9b8c50d29ba49d43fb91f928aa0bc437a8c7b26e206bc24254dd82e60bc417c83130ff247fca6e8ce126b634a466354dd85e2553c17c81730a1a0bc470e92750ff247fc9ad8d291be505ce286817329ba08fc178937106261fdc8fc91f52aa2304ca518cc726ea5004aaac5e70182554e20a83f2aaa30bc4aa7c3130fee55068fc9454aa0312ac367537185e2339463d9275294606bc3fc8df30f8e0bec9b854dd82e608fc848867505f234a4178951906261fe48ff8709096e331c06494dc8f271c043c94289a3f21f34a8087ea82e705cc28682f106261fdc8fc91f5051233946098c9f294642c46638cd926ea50042f380c12a63134c8d3428982e6143406482f106261fdc8fc940105e20c4c3fb91f90dea35e41448c7aa8ab1344a714889a8aa07fa0b9c50d05e205cc6728c9f11124d7e45888bd10cf516c433488989a2546409880c305f234a466384b7038e185c17886f50e161c242d0867521220c4c11a87f70fd647d43aa937528ea22249af551985e254420b9c0c905e249d43fc91ff0ffa1eec3fb91f90a1a1c0c12594dd0e1219d413b8147280205ca904c5850dd905ce0b99208a87701b404852099af237545ff82bd02e2020c0d2450da876482428654938d8a5462904c23f060e1bf417883130fee1fe48fc87c723fe0bec84882e904e219d40d681470e1212ac2438129014e074409880c918251436a1d850d05e20c4c3fc87c723fe482417d953d26b603246098cc70b5a130438381290cea029c9c9d49304ed482628682f106261ff43c387f923fe50ec381824b0e360a1417d939326b648242d6870b090e47f2904cc5518ba10342609208a7270bc418987f723f21bd46708d7518ee0a2609581af05124e4aa96c5ad035e074aa1dc6fd2a5a08fc18382f905e20c4c3fc91ff21220ba4138867503ba50eaa96c50d2a6254b2a9ec0c919c154c617c82f106261fe48ff8d29019233849ad8cc6aa5b1434381824b0e360a1417883130fee1fe48fc91ff29ba1c2c384859d0cea424417182312972106c395952d26b654c2286c6010a19522e101948b24e94c46183823f05f21bf417487450d8a54f49888128a04305c4810553585f20ba4138815f037954ae34c85810de11436941850ca883135c39e52838e8a4a0a286c50d2882030426b91a7019254d2a93c6752121510628682f1288230e4a938312a6e309c4260814726e204a2a93cc9f035e1fe43e394cb09ae50d46b0521da43a1e7aa20d44105e20c4c3fb91f90d86549ca708cd8aa4f1b0c3a287f923fe1fdc8fc82fb05e2135c39e82dd212209c433a8699027e04c4a75848715521c349b7859d253153fe26b9435882a50d2144c2890fd5143628694418e8a4c52286c2f10d8614340648c9f19b2549ca505211861a447e8fd812e8baf1a642eb450d8d761b0c36087450d4e1c0c125871b050a0bc490882f905e2447c3c087f7061a541c2868d571ade2ef404184cf28a2037c20080a728823582286c2f1061a0be415e8949259e135c94c873d0a2e0b74286511fa3f2447c9cc94eb1add4e663ee87cd02e20af4aa05211993e) (q (ReplayFast.packedGroup 6 0x32480f8d2920b240ac039806d0e52424a815cec705f24abc97b82e903da53641348d9d053a447422091109f9f0a5c6c34f6d9eda3f3c06e902aab9b125424c83f8ab9718cc1f955b785f256da817cf6d205e409aae4ce2f1dbe068c7744f83a99a01c411f8f829ed33db47b480d91f15571e1d383f8ab8b129c1fc502f834640baae1d5c31dbd028e05180d4ab873b1c0cb8e2eab83407c7b68197204d56fe95792f703e156f617c827704ea057ca8555bb89a60fbaa7cc4d329f110d61648434ab7305c46ba54a7897a529aadbc1610a6209ca988cf071ea6067c76251ed8aca01d40c551318bce0fca82dc06d0122005406a4f6b899e42c40849318886b05cc21a8f6b201b08fc805c2f904e207840ed92509f07062c2b28119055d3dae65780c9179235340c494cd0fb64e142af80771ed60424abc8da49ed73dac80581a3201910d60b98caf019208c421a8d4d047e0ab435390e702e64c446d8443582e62f241188caf086a05c406495af02e60be41258d291b2612dc82d8db128aa1e6c3cf879d23fe1f4c3f081fd059a1ca4a6886a71f061c2432686750dd9416e38d913123da020c6c3443582e62f24657823100f605c40b980c92b5e1bd417c824b1a52364c25b91311b621344a2a951328a21e6c3cf87a3080247fc3c387d31b0e037c1db81fd011e029c1df83bd09260b34a6c870d1b3a0d5421a905aa2631c6c8f68d870802514426793b11b493e0e8928f830106068c6c38585226142ce8928f83033a42caadac2f902be09c2ad9c23f0d8a0ab2ad8c5e70e79569605c95a4ab5f05cc6d755ad8d4e1c92ad5c073255d47de0dd821d117e03042f391f7280156a6ad08e1aa3d347a49c787388bff01c493845f98b9617e42ff947d2b4f1bfca8155a585f202d4a858270ab4701c40c755a18bda51548fbd1f726e9567e21d9184ab3b1674314559b998e05c46b05481899a4ab22e5c5cb2901566605c81ecab2f18049415595860e5102ac9c0bd09823f72ac8d24f08d955e69c787db00ee11c22ebc23f0bae43ec37f9578aa6f54dc6bb558f85e21c22368c6d10e7d563634a958b8e8e4eeaac4c7c90f3d05ce164817305fa130c09495878d2a09dca088718902320441385585a8aa304aaa3c69505fa551aab3c7f70629550635390e6a91f06bca47551b8d4e51d23e8c5cf0e8e511a14dc5e72a3508567f880d7206505ce10a8173158a2b2417d829b18f20bbc3e882c92ace08fc84882710d321a340a3954119c60c1456587010a0a406aaa0c1af2a821f140e8548da91a048214dc2c92a2605cc17d8d291be22b2456282150496559c11f947b2122381434695790536338a1dbc0df076e038aabcc23f21f60c143808aca8537134425986f728aa03243cf91f90f46439c3c387d30fee1a9c1898315059a07f40b788850562037c0718115076e0a6c708556782e6559c10a55718d4e11c2ab3cd7717fa514c3fb91f923ea55668588e1127271344aac9474a4a71a6c13b46cd8ac21b4a2c4c2f90b1209c210ac2c90d9a085434a82fd27aa559c63d82ef09864eec38c92532725559e10a956385fa1a541649547898609dc09481eb0e314f563a09242842b1b340b9821502e6387c36693d5248554e62c2839aa7ab05cca9c8e1f0d9a0b243a2823327a954e60b98e1f0d9a490c0b986cd158a2b2470f920d8592544c30993650daa4dbc9ea827703c655f2366c2c902e61b3411f920d25571a54848520d9c3e338c183937d0d8a3844156816f019253ac3cf91f90fa61fdc0fe82cd06251b3616482fb0d9a1a5426193bb04ee04a438c8741014e07ac2ce8d7919ca55c463d46cd82e6387c6bb8ce30d9a559c63c47d1814e02bc09484c11be11b360b98ce31aee0bec1648d292a2637c406495630fa2386c906859d0bb614142c986cd0d36381486980a70252125439e82dd04e2078c5fe953703124aaa366c2fb04ee1b340f59538a41b05cc17d8d291be2338c06495630fa2386c2038d7705924834053957901c1483617d8129241a1254aa347d19aee2ff415e87d0aac705cc67180c905f634a46f882c91aee1d1470d84072af2038c03d812101fe04ac8fc87f728a62ff2366cd77212209dc16e81e30e7e2ff49c786ccaa8f544c5648ac51aee0b8c16f81bf04e24dbc0ed873f17fa47a4366d5372555085611f82fb2ac60c1417490fb058609c4848853f1c3e2b2436682ad042a551aac1d3b705de494e3e3925281fb184407e558184660882abfc4071bcd55f60e1950eaaf710049e754f9a9f211b2869c4070966434aab3c2ef035e559c18955798f021e1c8fc87cd0ffa04ac18a8313050655de16681fca7270bec2618129014e16743879392aaeb03fc9405573875a181c2cd557185de06bc9db956f0f89559eab787f68fa3338ca9b8bfd2ace1fdc18682cd059607f43e887e12aca0a4aab7d1f901920a242478130a52f485c94b556da6ca53d42b2821eaad71a9c9b255698462451aab3d3992acb1a9c98a55638dfa1bec70f54418c025102ab0c3130fee47e4a75555f8e86490aaaec4d7234d556e2e68716aa6f2ff40b88ce282e70b240b9546b89a61084a35551b8182469aa82c4d7277b18041f753918d9e0392142c0c9174105ce0b9823f21220bec138853f0cea0a149de4173850a4e44178870302e61c6c3a483130fee1fe48fa91ff2a0a) (ReplayFast.packedGroup 6 0x10c4a7d8173144e288c6ce8dad09ae06a486954fb8986521a869ccaf0192167405390d31b260e9c1eb83eea8871e0c9dc84c30862510416e82fb288604a23c1c1730f054d1e1839346a70f09c429f8274a5f702bc2da840106524bec0724783a70e36b4657843101c703240518c491b5e16b40d7871b04960a5c3938d870f061e6c206812b2aea038a9c3cdaf014631246578431270e50d66c9920d89ae47ee3009434886347ec1698173195e10c465780a318924ee42ce82fb2ab6364c05781af019251543cd879f0f8e1e1c3e981d501be07f40c98bc8a3f705cc6d84491904a20c41e2849108850b4e05193c323f648340d78173212236bc6d882350dea0bdc1699454a41b19d490651fb989231e463d82f1062647ecac2520d85f6028c0b98daf195e31246d886f505ee06bc9068d93098204a405394fb28a9536e29b922a85a71e841695485890e1c32a28c0c921cd510ea088270a083410406f505382de0ab2444c7cd111105de20a905282eb05dc0ba92d6a85b06bc0e854278d8a0abaa0ac5850de14f0e0b98caea70b028c0b98c48a63312e41ed525d8d321a342fb520d85ee4cdc98494caa3ab47e43e6813104021314ad847518ea202228a0d5a91c3d3e060cf91189eff105ca9c4f6f9efe3dbc0cf8f80a2531a6428b936f0bf61ce2876c4a50936112a85fc6c90ddd07961e081e4a1274b9c8c5507f885211b2836c8250f0e0f24070839f2785119620f84cf08c9223620385ed111906a630381a88ccf199c85f91d51f1d199e333819b0342428a051c2c9014540ae03680710439407e171826903dd028eaa380a29f0732bc2188db08f73035c7c2478585f21e060f581288d1f3e548908193218d199e7b881951ef919961aa829d00a207b22b5c2f902be5662245c5630c290ede88781fb2281082626b873d0e76181c2de41a98c1a1a3a051c2c9014606a41db8217060a086410481731a9a0c246d882df05ba56bc17c940d2b6a42446c982710cea12dc2b58dad0e9216ac24591468be304842388071284d15ae0b08d9317920fcc20b8d8724c6020c6c38a23144e1a3434d85f91b3a060c19480911f0d0ede0b980a303520c146a683091b620b74ad782f9281a42446c982710cea15ac1db94010f42231c6e88221225206a40b995af01460c241828d4d281a364c17c82dd04e2424433a856b1b620edca0087a1118e3744110869b053a1e7c3c3879b23fe12dc2f886e10e0a167483f8657014e510a2f8c2dd21221a6c6ce8bc90be2407c6c3808306523e1a2f8c2dd2b6a01b4048858529090ede6d884d101820edc110456b896e36c411481e31b5a1d242d5919709171c14a2d88b0876f36c42f3860521da36b20d4c2c902e62f240b980a3076e56bc38d824b052e361c65783071a9a05c47e780c9144a288416e82f9281a42446c982710cea10040a3945101c6122c3c0878523f21f343dc812b040607f40d281a9050e0a042a381b70ada15ac33285f0876f0b241db816f02e636c465780a305ba56bc0b980c928aa5034848879b0f3e364c33a91ff0fa612dcabb8708876f028c1db82c3061510c6ad08dac876f05cc5e48667046236c465780a305ba56bc37a82f9061603242689455281a1e7c3d18d9304e21e1c25b81e103c6536ca6c8d9d08623e0c08a8da5083e124c1db80831b0e407e20b8585073910c603d945101be0edc1de83bf092646c4218906c8ccf05cc6d88caf1446289c05182df05ba56bc17c830b01925684a2a82c3212250346d6879b0f3e19d46c991ff0f0e12dc5e486672b823e0c03995bf0b3a1c12806c57b0ddd3e0eaa082b08ccf0b0c17c807b0232037c15880a70cce07c436492ce8ce7109c35e868d0ce517e69678435aa1e145a14cc3a72b75028e16480a30bf21bf487d8299014606ec21a901f0bf310d40b98a23144e028c2fc823f030243ec8158bc902c2172cadb8749262117e60b98a23144e028c7c185f9086a028c14c81731a9a36c40dd95af29ea15942af84d10376088c06081310f42231c3cd91ff1446289c8588da5281a403425b8d92a01b06ec238810f0dda19d4382859d20fe02e48ba4f8382e636c42688299086a289c05181bb2b5e0be46d6900d0446158c3058f8309fe05840f7942d04ed40365118a27018201d406881310f3647fca06909285330b240b980a3086a083417c900d0dfa06346d290fb1a9a1bf40b784cf021204bc3ce87e126ca1a9c14c823524b9403680684350146083410583f304521d24a06841b241a0484038839124e21594377520d80ee4064938855f0ddd40be3098226886b0b240b980a3086a22fc30991f71b61402e268931926e910d681781730146182c3088a2720160b9421a502f814606ec1138173205e08a4ad79243225303046d68a23144e0be46d894010f36034406991ff1a52424eade8d930cea12dc894502f82e6028c1148a23144e1d24ad9920c9f9f020c7e7502ba1f61bfc3808516a03f184ca9993649f07569c96c4435aa26540a051c2c90145085610a8f94830b22c48fa90b0814710d40b9901f195e288c51382f917923e0c815823f019242443c9827102c2028c03b8185282a0aba051c18b0abe5724051902ea05732bc5e48189270a157c064902ea03f05cc21a901f1a9a08fc1558a2717920464ae18111021a54d280fc173195e10d417c8bc902e2))))) (q (q (q (ReplayFast.packedGroup 6 0x27469c8ce12a9f0bb4aa755ef85da0c4a063c1af018d57b60f38128abd70bc43855141a282338aaf4c6bd084e11aa7c4cf8d1f1e0dc47c455e78d7a1b1c96755e58c0a1952af1c1af05e61efaa5cc5d129711c3617a870cab531b1c238552d817204a2a8ac2ff05ea4d6c6948d92a90b19f48cd4879818256a238fd1ff0e0e07fe3e387bf04a6074a063c5ed29021c7c0ff82010c4a188c063840d10f11f062d681af05ee1bd43e082010f9e1f543e391ff0f4254b409882532909414e3cd879f0f7e1f4c11a905303f905ce0b98df118f216bc70d417382e616aca8a417382e631daa1fc301287d1fee11b830d0ff60a4aaf0c3010d121c529fec2b927f9577e18082e8abbb14ec2ed55db804e008406a55d7860e135caeb86070e7d4cee361933aabb31b1439f55d789ae145c2de860d0e7d575633884290491574e15c830caba308dc1315335892a4cd28c0d1f923ea4602ae7cd611aea4d6c6bb55c18cb60fac32a5219846e0ae490c558585ea4d6aa0ec4bb28390b4616882352b0956f612282aeab6f38748588e0e8e2f47e48fa940126ea030438b55b58e224dba452c3730ab22292388c4bf0e2156c610695c6ab5f13448fe831301821fdc8fc91f5025e51d49ba95a981fe1a9c2f392268e2f179c11347118ba61a4438846d1860e1b42102c4bf0e2e1c542e085d30409569e3498710ab3347d4956425184a20742a49c307292556460e58262ab0f43a47035585855a05bc0ff557785a209340e848c58d66231485847f38fe622f438351d5835e4752abac1ef009e55be29a816a9fe33fc498790c6aadb16b49a55549a3f247d421882e32301551e365811508e1550633a86eaaa730454269933aaa6b1a5c37852318aba1b4a19bc053066d0a5608484cf052a48c40975219861a48641315533aa6633dc15f8d4caa670aec15e8d06aa07568469c55018d2e145aa7dc1f103de53a602790888d0f03246714683864a0c8422444eb8d0e13ac3414fe98bce520a3dccfe90f72409a2e4c6090b9152f62ca83f8813b0274a5dd4fb0592130c17e9586a88708fc1618782a86b01b41cb53f585fa09d200ec01d002602fa97dc4d1025d469e17e86a109761c627e7c04926651e362be83968e5312e41f084a3089d0eae1e387f510a50a062699216838318148d341738b6a37ba07ac407015e0392051c1c1016e0eaa04ec0a301ea0a041198173059201ec3948daf014602741258bc901063f3c6c384d1025e1e6c8ff82c91b5e288c5138c490c0a105c3c69548a48f14d4298827681eb028c1408233013a18140b982c9014631246d78a23144e47346ce92470f1a364c057885311721e1c07a5247882a105c6c992fb1b0d473616491298d3652ea83ec4d32b210a061648280a0b3179c06082209fdf01c430282209ed310842f8c33f248d0a06ad78173050202740518c4905f60c1411f8eb9270e09c4a7e92410bc6364c0278fee850356bc14085f127ea0bec04e80a302e631246a6907d04ee051c7b4861328693da66d685ad05ee36c47b49058a0fb028c0b98c491b5a16b417b8d4d04820b8c11a86f5013a092c33a826922521c6c14b8d87081a184c6a6818d0446087c6d280c100ea0424095811720fa1e6c3cf87bf0f0e072407051299b621c1c7b488b08e4f14dc2ee4281813a0bec9fa8eb90dea17c40518173212231246a68dad0cea4e1c13882f70b5a17740a38eeb227e0ba40d6872703a64d443cd87c9050222e4a42812e8be356bc89493f5013a47342f8543585c655b28e6c2e30c0655b22f8c17301463124894824105c605149fa809d1b62181451382fb0be21e6c8ff88531b2613048699175025144a6ad793f5239a0bec37e9223013a3ae43a294bd02e642445139128a40f481c39151cd813a028c0b991cd1b614fd617d809d01460b741848173189236bc6a68db104e2051c9fa8dad0e9216b48a3945b20b14fd60b98daf014636c404e91cd98920bdc17d9387212219d45118a270d361a346ce947d096a17c48e6879a8be313446a69401025e030407f8109044217c46d253c98286050410f53c3875a4152984d3090e0d4e1689f90b5039e3fa2148d23105214906138938702d1416617b87c511620754a80870a9fdb14ec2ee4f83847e1a643468aca9d731c0475c4f6d8c16184428b4f69a3ea374437b91f923ea500414680c10fd606b4111428d89a251d4146812e94431bfca744769809e09da10ec223043a158c938472b85fa1a549fa41059ed23db406b80db1fd903d6aa180de81c71a543a093ba813b3e0c26180a305fa038c1258173058632bc6248a21144a35345e4822b025206bc0b880a7019207f43e787d50f421da4a2a812b0262037c0708db1020a0404246807f07f61cac04e80f520b1434e26082fb27913e0e07180a302e60b0c6578c491b5e35345e481af05ee0324ab7817103fa1f143e787d529961c9c3d08d930b5a51546d6920d1b6121be21484a8835347c416940e381c606a43a0886f02e63e0a437c0e30e8e06a2169c2ef0625038e43793c305a605cc0718dac90df0b4c0d4886f02e64902437d3c305a64e140d7886f02e650d2538ca7114ea00ba408c8bd102220041898d4ca153485c2608a7490a31a6c8484811916222f48fa880121620c4c6d24783a70e2042218c4d123f247d485441a9a8861e0c9dd93b910a2) (ReplayFast.packedGroup 6 0x490c26b91e90e76451c36f87bd261e059400a80130096035410a47f397922ebc5cb8bfd062654243fc47c1822205fc15841c5a32a02a437e922318ee08cc92184d723d21cf439d85e70c0e183494b81c502ca1f04a9987f3228d1f065d78b97050a2e843e08bfc838b005400b81c525e54656a4980a898ef02a46d68bfb1a7231dc15f945d0fee490c670953d23a91f8e670953d17f63e246ba8d39040608dc3f19194a7b30324657529789864a5a9a5c2f123f94d262ce9592a5f312f49ec456dabb615b428b5285a5de05b429d83daa44f0bb48fe518d8cde506a8a0c5ab0a193fc6a998bbd175e0ae45e44f8999c256e45fd4def897a112a55ed0a915922b0caf98a269023364c68f81511bbd1fce36f87bc87d703042f380a924860fac1cd87891ba6355c6c38cbd02e2522a3dec11f0ccd1e3e0b5801f09fe09223c4c0831f1119be012801f01a9199690b94d3095115b6974802901a915a62ea86910e2509960a490b484c719bc124423b846e0a5211cc4bb0891054617882b901ef1e2487440f58d3609d2063c109118902a604e80a91a7a2ffc70e8db105da0afc18687f90ffa20943c380c701ea50fc6f984072772170c2ce93bb0a6e130ca1f8df306022b345688bff2bc2145c36780e5078e01ec04183271baa15fc1cc40f5813a34f415f82ed061a1fe43ec87c718f64eec9dc86750b3a4d12063c0a91b6238745ff809d1a7a0afc176830d0ff247fc70f935b1be652cc1198d3d17fe31ec0a48e1d2ada387a054c09d0152031c69c8baf09a2568464680f5287e347c20393b90b3a341c44785e7277217542e184c3060213444e789d32bc2145c07b8cf71ed6514c69887f709a651b425193c481ef06ec18281812bda087a07ac09d1a760bfc68382f106261fe48ff935b1a52347a063c0a9038e1bdc17f80f5287e130c9dd93b90cea16743f981f5018e0bb418987f70ff21ff48fc91f50fb220943c387670ada1994268812f280251d49ba80c5018617a42f58811057e08e411b921902021aac3f58265026e01040a887550f7a13e43c7831d063e29cc07b84b30fe108e69dc859d277619d426189f313ee358420386290ad2098ca0e8239047635a427c92f9015a1d72408c0a901ea0bfca1f84c3277216743f980c705da0c4c3fb91f90b86175433284d1025e03fc4a68949177a3dacaf08bf52b52145a332c2ed06261fdc0dd82ff060a57b48c0456d815203d417f943f09864ee42ce87f3018e0bb418987f723ea47e40dd85d50b861bec268812f280251d49ba80ff01821a9c2f3856d1aea56dcaf095a9157d15b6182922705d206041238abe818f06ec9dc85d50b3a50fc17f809d179236b46c984d1080e223c2f388111a9a54cc55e888b0c52159c2b6941d018e361c8a386651a2b047c1cc426384c606849c84abd9ed6369426891f923ea04bca00947501fe0304353880690234ee42ce943f1b26101c268888f0bce288c51381bb0baa170c37d82ff060a0ba412385170302031c10f47f384621fcc68a82ed06261fe43fe88250ece56848b6812920be331c0538407078e43ac31440f5815203d40fa8abd10220bb418987f70ff247e48fa91ff1bde52ccae79559216243a49ad94c528d6377a6f7c2ed06261fdc8fa91f9038e52cc6f78bfd1be20afc203940126ea030c2f4830503ea0b1c8fa937523f2500437b8431231e08d420d87eb06c21d5440d9303231537be17683130ff247fc3fb91f905fe43a49ad8ddf09a204bcad784bd029a03fc0bf8129016a4774538481183ea2af46d7951505ea134445891f923ea04bca00947526ea03fc06086a70bce37bc40388109bdf52cc6c992010ace4a1255ec2ff1b5a2af45608e1b05da0c4c3fb87f923ea47fca3a93750a9e34a46f784b70e161c242d885a10cf221a207ad14105ea1fcc68a83130ff247fca59935b01e93456ad08cae8fe757c46d6470781fe073635380c10bce201a0a6c4bd05fe54b207ad5a1198d031e9dc84c3060257b2054c09d0fe608cc0548d39175e309c16987fd0f0e031c69d830327764ee4afe90c70a6e02744e98689029a451c3729171032a06842b6912101ea34549f78d1f082645e430e9162829b02744e789d3033a067c0c880f522e2448468f855f0409031e04e8c2705a61fe48ff87f723ea0bbc5d789d1139a16b49a5870b0e0e053424384b50e421c8c32f85e90bd61d3444a868481531fcc17683130ffa1d9c3fc87c70fee08cc04e81cd06064eec9dc95fd283a431c0548b97057e451c37291710342047c7ca40a99fe204dc2ce91f9046602a40a4815312962fb40638ba1280203148c686e5023e45c48b6905f1f2a03c41c48750a31b451c8c68889860a5522063c7cd23ea1bdc2f681af1112031a7f8cbfb029231da0e6c2ed06261fe48ff87f723ea08cc77986f7013a4d240e68b9718f20afc9ad90e9228e3174633934d18de42c41638c38839b54245fe8149218e4d2c7f890ab039a45ec82f82550f7d54268ff85ad26961c1c12f905ea69308cc04e8bfb18ee386c0a4950921d2431c7018729a1564d2498792ef0e511fce04e8d07013a2f241198dad189205249a5859d0b5a4ee46d741c985e6072412c824d0fe557f685593490e2557ee0fd912083af0bb413240a9836202a40eb55f988b604baafbc2ed05de309aafac1e7045d57ce1788892abe3)) (q (ReplayFast.packedGroup 6 0x452e25784ad17bd429e17c83e921aa09d40b092989f333e5c1b38f98a05b4c7c9a190a69f1b55148b2914b1f1a40b48a98059200d55168b28f8d034644ea0fdcf7d2a1e07eaa9ec67308d61b1c2fc550faa1e2f4c23b8bd4aa1f11f423d8beaa9af2f7423e8bf28bf3145c0df85f8a7a33e9c9e88fbca8af128c24c844ca55f0bf438c528fa51e138a8f2d1e510b1465626487208f131e2423e847b16e5456e7fa919521e52b9e8ad91651f1a40b41c380db15cd4a6612185f6a4db1324177929ea2d31e0c094511789924a7a0fdc22122d23e348a59165205a445c1c081fb03362e728a0d14109c9172e0128017017d162646b8937081643cc4ac43e9827e543a103c4c30e3103ae10382c901d618141f44207859203ac31d83ed0c7218cc31687470736081c7fa80c104363df48ca929684cf199c1338ee91c5e066c76340eb81d60b242e5858901d5463625084a707dd3dce25884af17cd172e06980d10d364bc413b8451084a49b22c4c2c907d31a6c09082fb28f640c48c6434d85f65362140c381234904b647d83fd11e903ae09682f91efe0b24140865107d2191432583e5069a4abc075813f03dd0d36039812081d70b242c482f91a52544c1a692af2b7e07c409280eb0b96485a075c12101a240a43b6907b01d6172eae4929885030b2409682810452172c9528f728b970be40f0953285033dfc09682f91a520b24a89834d0b9654f413892a502420b7417182e5047e09040f68117024a0a040ee45cb859204b42e58029004600b4a6b80d50942134c87d94568b9704b417c85cb0cae5044a9945cb85920be42bd86e10c7e09d495282dd0486172cadf553d81720152a8fc4c909c5407e17c815f2a9a407c1385271a4e246bc1b491c4aa1f050c0f754fda4e23e9c9e8c3671f5d49c61ba8381233d494625784ad1b1d1da625784ad198504b67bf82c924e2191c328812d04d30e9c103d53d05f613049e88276825b3dfc3a392710c9a19447fa82c90182048407f8769025a0bec1159195041e081c1058f6f04d21e0c92852718e8e49c420a8ff527cb0fec0609296a5333b8c7178ee911463b82938d27105f61304094809f05924a9497b82fb098204a486994fd28860b7417192490a1253d2938cf7f2a1e1d1c31f82fb2a3e034c17d93e50592092c3b4868d0d321b542f187010a1e4a649388217047e406a94cd2991efa46523b4c2fb0ed254caa8fd53f2a65543e16486570af61604370909105ba0b8c11f82432a1e547c2b6553d8cd653daa9bcb7107fa2d923b4c76925e954ce7c48128a0f710a483d5515895e12b45b354b186fe018a8cad4b1232a2b9aa85d263069a14f413b55098a6214d41395501896212b46d0501f85f2407aa26c4af095a299a7c4c4951f114466264944c8b1302e40af80550b121b8c88c476d85f6492413a412d89961db409654df86a2006428b54d58a0614442f1507b848241ea9f2c4fb27c9534e58794ad1631531625884af16dd4fa600a801301a9492e2028d80a24720c422150d19aa252b46d450afa7d20d52852c53929a9413e08481d89f3b012c0484f79a49604ba0ecc4cb03b204ba135c04b2875099e13582669ee7413c17c822a9edf3de47ce8f73032a06847b74f9d9ef2068c0cc8f6e9ee73dcc0cd90a49ef33de47ce8191033a3dba7ced12303263e727bcd0d1215e065c7bc54b188160ff4574511985f20144a6f4f7d9f1e443c88c81a31ef93e3ea588f8f03323e12a58c19b032e44f22e5c1bb0b964f242fc549985de0bc44bd548b8962563aa35d4ad166d077605a82fb24464f640ee95a4a84712f417d94d925e2112c351886ca83712c42578d96a7df0c543ff8829099613829ecc2fb2446542c1745399900252c299ec5d1082a564a97ec2dd212219d4979c2f12932563a952c07300da048294cd1611f1644544429138a52f132ca1c5229811e0e6a8f4d1f909cd32de2058405196d4756265929ea32b10145e8514190ca40de40083149feb12c425784ad1bc53e6e26584e29f1312641f74c7782622fee8fc9566972f135c1fc4abd89460fe2449c82909c9204617782f116111fce26384608fc740dc7cd80d71fe91a2e60482f719651a1e345950087eb0fd425484231ed9080e101933c87d712ecad34297a88a135c14b85c125310a5e10295b505aa1cea142d3bb25fa4ee210ac149218d080eacc87c4838b48a438540a9813a02a40e28309060e51140c484d704621bf410184c327761a2490b8691042a1b6437287370c0e145c09f87bd1291080e05484d7040607141848231060e51140c4871b042a0faca5982852242047ca9b959b1f2a101c0cd91632402106c17a8296850b2f245d7828517fa2f8c176914087d7085405481c5061208c41f59121023e3e54347819b214245c21f5cbc9175e0bb43f94203815207141838ff1061236b45fd8d3919c254f47c48d7505da0c343fb87cd2732080c35385e70e6d085605481c5060e3fc41849568838b08548ca953301521bf40e282ff2446490c26b823123d21cf439d85e70c0e183435392970fc6451c55e94b326de1b7c36c87bd023e150422883eb28461a1caa293d905e2224c408421581522f245d782ed042a2ef415c830d0fee47e4a56822517e908565d78bc905da4a945fa84cf24860a148fe41c58466465463b81c505d60c0c3f995330152) (q (ReplayFast.packedGroup 6 0x2ec4299852f0b06146436f86d70296459c8a6836522a9052e0a581490b5e073c2dc93bf033a3e1c7c9833d0eb613aa2dcc681067a16e4405916b113613aa340d1351fd606440249333222116e61b2833d1016226c275915689eb08cc86342958a66160436b86db052a45b48bd843b229d0a560e3823284a7450c21d9134829f14bc36d93b8813314bc2c186db0132053c9dc8d8a829f02645d885330a5e160c36b86db029e2f6c1f585690e222f4c5c8825317a1053e36d86d70dbe160c29a852f0a662ec404c8295057e436436d86d70dbe14642c185350b0214bc2998bb101320a5427a82bf2326053c29986df0dae1b6c8cd9321230913d615f9193233646148cb90d9177e01140a4833b1012202c43f889b0d0213d42dc83b10806106ca5a429584ee34641f585690e22344460f8d0f04a716bc8f54099976214cc29785350b06146436f86d70db609dc14a809904a62e9c6e782bd19dd094e04c86db0dae1b7c2c185350a5e14cc5d88277052a094c5da82b9230a465c86c85ab0b5a505a129c09917621b6c2ae86d70dbe160c29a852f0a6609dc14a8519057e451c8c2919b232e436418c86790b56167c09b90db100a4afc3a6874b04a644923a5d4f1271e40ec8c5820d26064662129c5592315026636286cb17621b6c36b86df0b0614d4297853304ee0a5435380991a36345c68940998b061b14365827d0db61b5c36f85350a5e14cc5d88277052a0bc437a86a7290a2f746aa8a5d14b60afc2678315230a466c8cb90d90fee1fe42d5814f04a647e486d87bf025e04c44028099020e1d2aa42c4511a2e370c9f1c4b5272b19f497942958d4e33fc14a86c51b1a51d446191ff21d211446c14295978633fc3538d45057608dc8c99197177e16ac6c18d810972112421082951b09373e8c2919721b216ac2d6804527c535765df91929aab355436586c51b9d35566aa86c31ab9345e266939524e92f2e2ff912e97631b5c36f853504ee2ec25dfd59f23352ec636b853308a216045df8bb11a121b6c36f85830a6634ac5e58d172b3e464a68bcd2b1a2e0af467c86cb1a6611e48da8c01888241d25e5c5810b062efc68b8bb11a121b6c36b9559057a33e436595691a652efe36d86d70dbe160c2c0852f0a664ee46008bbf17b2362415f8451290a37125dfcbcb177d3e7e8c2825921c12fde2998535284644225e5c5330dae11425dfc6db0dae160429793b918023e7c5e58bef0cfa2fdc5df82b92ab12fde365956917ed3e7e36d86d70dbe160429793b918023e7c6cf867d2ace0aec6a786cb1b4e55a623c91e2aacf464c23e8dac9f3f1b6c36f8535057e3e7caacc6db0dae1b7c8cd4f9fa1b2097c8334c018a6616042c186d718023e7c2288e089f3f55646eb4f979f2e10ec7cf555988fa386a600c6db0dae1b7c2c08db3180214d48c982bf04ee34faaa6c44120c941861b2918920c210ec12f8d2caa8b0f040e78c20aa17542c7d5553d9f560d947da546fa8de2d841fe8b6ca8df102c2028dbea3d751bc8f55521a4c20cf2862d0c509014a3e264928e9167011421d82591165542e870819d230922ce459833ca9af10242078b58a96b000c8ec8259231d4c8621d9320a8e3464c884819d1f8948de91b833ca8df477c21d91b8a8574b6c2755423a1de0d94870542185da16b4a38537184863db49b8526585e216b493282d2a7db1a5495742978e820a5a9e2c3090e714d163a383eaa5fb15fc1c952a38b820ea292ec5d30d3a1c62929c2c52b6549360d0942aa48b1a6ca4e4569860215a28f2c1c3296945d617d947a9fa30104a10460b8c1655f23eac19b1fa109fe3ea827ea2cb130ca37515ba79245d2894c2f12545445626893c4a1c70bcc9a250af89624912853c4c923ca1382852cfa706f23ef280fc2f70e113e3625784ad14c53e2e9f690af07393df69af88529ab71b4c3764d2995ce293423b8a4493d329344f48f6b14bd2fee164925295cf11ec23e8a8c957b0504871478997f65002152cf8b03264452134c4a107e107ee29e835483bb03249e3418b90a62bea075cc95196a3dac656401d84d2192c328801d05920be432283e90c72105c20a80eb0e8a048480f80ff2b9a045c09494232a161d1ca898ff503ba062c11081bb04460a940ec950f0f12356c97e8d8308ee36120c5c121157a062c7c641dd822e134ca90953c831707eca8780772b92062c28481dc957b0c2c08a82a503f51a8e269846c84d303ac134863b07e5172e17c813f0b130514138426984d2007417c80eb0e8a34a416483f30bce18b430285fd073622b492781290d461d1c7fa85cb004616240c58f7c8b970be41f4925d214d09a607595ca822f127455e401d859244a416480eb0e8a459408b85e70c5a18e430285fd0c761d1c090839b04d200740898115249a3df4573915b29ad007617d88ad0039045e8b282c901d61d14aa285cb082a1944a85812101fe045c26981152b9a42947c682dd05c6088cabc83f91efa128ca6b846b0d4e4c6a08bc12105f6573400ec129003a045aa21c4cb1ef2138a2e5c0eb07e5045e2e59443022d55168b2841707354d0e66a847719b94a666d084771b5145a66178f6b188d459631980eb0c960fca852c2fb22d110d60a284348d47113422586a300a20d426adcdcd1bb63dac6ad43d987b2429221ac2e3048610d28a9d01908d5) (ReplayFast.packedGroup 6 0xf47e28369236900f61b283731f55001604c855d0db6001401e8085209645b404ac365229d021604291b506c6474a042c36b0eb500f600280990aba1b6c8d191cb06ee1d6c8259158802325248f38a22800b0d84002814b01320d441a9855d0b0e024c36b86db2666250ca1d912b207e47447fe805700de42741418011108a43bc01e819101090046049828302721b6c7fe84b901321b5c2ae85d10022064487791592ade402404a4011a3a200440b590ef007a0212008c42d04960be4484906f125e039c008414b86c2437404c83530dae50ec92792f081ab24b449882b9125101f60c89120800b0d8404c80930dbe1b5c36d814b21ba0a541b591d901aa001400180b322c5001686e807d2666250c037909f2a96116400242958132437436d916d10c650ec1f9414b86c202641a88353097215742c386db02960a5416086431fb90b0636d814b22d90a56825916c82970d8404c835106a615742c386df0dae1b6c1b581192666250c010814b071a18d41e784b921ee481424e84a5084619941d482e305be0aac39e86d2829712e48b1864324bd01f60c89333225900160348f3b05821f9c3f287a7241601f41ac810b225a001446090d700050356125816b296902561ef84a32891024e04c86df0aba1b6c8c9814b012602547d0918b06d6463c8259146812b15741c280d481271b7c36d80931f42025408c9098812b1b6c36f814b01263e848c5809923261b5c8cd838f012a0c842ae8587066a01c414a43359fb215642a89125233205042ff94a520890a5689285591fb103568c79009228d024e36f92810dbe1b6c8c586df0dae1b6c8cd91930126025621f906681271b6c36f9019224a024c84588948127052c36f86d70db6466c04c855d211e024c40d92e68127017c3bc80932076451c804918f01b602547fc8295006e500a059c1e11fbd025606d803321ea02540c990d91fbe4da40e39197077e02ca049c0730ef20c8419a8193228e4364804813f1fbe014c9b4918f038e07840b591971ff2092c29183bf01ba00cc34280b30cba024c28b860b01a90cd602f8334867b11642404335a736419a14ad0d9029f0784a79414b8db61b7c8c291930dae466c14a8fa128e6202c92c814b177e462c2408fa128e6201495f814e852b052c36d86d70dbe464c5df9185233602642ae9147052a412c8c742958a520a548c58459213240648929093102648f437c9066852b12042948843247a0cd499f83bb077a01148cb8ff9282243620abc55925b9053e22c909920324b9c892414b8dbe1b6c8c29193013215741b08377231e41248a340998dbe1b6c2998099052a053c3408473052a05740a58099176214cc2c085350a321b5c2ae86db284608c411981f5038e055c1b2804525760cf48e84157a34646f412c81570f4a1ea490587e91fa60b043a591268eb746b41b291c28e9709f42ff46818d020a52239c295013214cc29786db08e60a540a58099176214cc29a85190dbe1b5c36d9423229e0d94022918b23a2435c19ec74b08761eac2d59520852b0a5436d91ca852b1b6c36f91930db61b5c8f186db0a6a16040a5815d0aba14cc8da82950f4a482c8b69109008a08c40fa80851fa609f45e542958db61b5c36f85350a66052c8da8295221201148a390d722d50a5636d85350b0214cc0a591b50466071c95d910882bb14cc36d815d236a1b6c0ae8fc50db602640ae8369239505760a58099176214cc29785350a321b7c36b86db02ba0a5419e8fcb1ef63e843a5c04508760964a1590d6867b1b6c2998099052a3eaa0aec15d1f920dfc8dc415d82ba0a561b9837f234505762d685ab1ef63f2c7d5843b2576011491b414b813214cc29a86df0db6052ca85947106fe54f20a5c6db0dae14bc299814b0e9646d418c8295176214d428c910923c6477c09b8191008a09642d5859f0b5a45b4897815d0f621e943d591e124c20cf48e586770aa21d323a5c29502962ec429985350b06146436f86d70db61a042d6874b237a43847cf8191229e449c9ac8fcf0f62406481e8ffb2376426c030803d02ba468c3d284590aa24afc1af474b82962ec434085ad0b560a5404c86d70db60d9428c8bf711664742340c0990a6614bc36d8473a3720d948e7429581321b6c36f91930a66053e8c283652315052e0a780990dbe1b6c0a5829508e63e840418b5488e70a540a5814f013214d436f86db28e21d6c6d74295829e052c3a580990a661b5c2398451052a36846858479057636a43658d5088e716043408233029e052c3a585350dae157436d910923c63d240c88259225e342c03884728eb711f423d8da11b522fec3658d0b057635423a5c0990a661b7c36b874b0eb6226caa6919091370d9421d91888eb7460c23e8dae8d031b7c36d91470296053c04c85330a5e14d436f86d70db645b43408c4d21aa342c15d8d510d9636a423c874b88a23682340c5350a66026436d814f029645b414a8d0b029242dc1b290b88b73097c831414b8db61b5c36f8533029e052c6ae82bf057a026429986df0dae1b6c9238cfb0d9634d423c91b51802478a14ac5350dbe1b5c13b414b8db61b5c36f8099029e052c29985350a320a5429a85332846491c2288d2d057e41848c244f5808a057214ad109236a478c8c9804504b213ac96d815c8297160429a86db038e0a5427a82330132)))) (q (q (ReplayFast.packedGroup 6 0x136474c87b124e63a9c9818e6688ff12942508fd5203211b4353854b07f6021437d86fd102e206492c88770ade37fc7528f87087611fa752c54b0c323f6421d8f150f623b826ffd0191d4a3a6430c87b11d4d11fe22c8e0108fe37fc258928e9d4b3a6452d8ea49ff318f42454feda57e1c0437f89370a2e15949738eca84d7204c91e826a9a37346c2b94feb97b62f4c33e8ba69fab3f5477386511e913f567a48fd38df61bf43a44fcd855a065c95e4fc99d963bd403588909f8b07841f0448b8e021bf4106848a9f6b3ed471f4e63823a391a68dce4703363b72135cf651e3a346c749421f9dfe068c71f40e783363b6203fc21f00fe039c25084a50d4e11ac29a87010dfe04fc2bf8517003655bc9ed8ee11dce115c546843d1cf9039e03f821f04d614d404287010dfe04fc2bf8517003655bc9ed8ee1049601ec77886d70dbe039c80c8ee71dde570c9f940e79dce3bbc74c85290876039a60fc19726d5222ea0394728b4b021478a8f411eaa3d7c29282a7102648f437c8e8c80ff053c3278a5b043e09ac29a856707f6021438086ff027e15fc28b92e9003605a4ab781e127b6169460f807f0c4e222c8fa9374983f1bec37e8a8915c62a842d58f131e7e10f474545a5894e128424d84a514fa16942358aaf183e115c79f8f0f0782396a60fcf1900620f0473145a585920b94a97407f8aa2179c02f85ed25ca204c91e807f0db61b5c78e8f4926c23d9203fc4a1094a11ac32784a709421bec37e83f926b201fc54d8ab5159211dc3a48f4880ff00b400d8029183e3f142d285ab14da23ec5388a6708ee01fc9618f0e9f8b3b547ad81970dce3bfa60fcfc91279087e1358fc5183e087a7e4c5ab24063b5210fc535177e01ec04282e705c21bf47e49289043e2e747e5d5c30dce3bca5cecbdd17b217b45ce4fc98c963bca7e2c535177e3bb460fc64f029e106a135c26b183e3ed652d8e2e983f09ac60f8e3e84d714d425384a107222efc13583f8983f38cc2928fb51f8a307c7224fc59c8638cc29a80850e021bfc250849b094a04fc35384491c7611ac21d84571b862a347ddc57f0a2d3ed671980851c4e38ec36b8e4508ae3d625dfc55b1f99053e75084a70936296c0a783e0810b02141b08bbf0cd6226a750c4a709360f74a0883da9d3f3a7c71a8f1f070a3c8274fce9f1c6e0dac71d4e9f86de0dcc7974bbf810a2efc19b889a977f126c252944892532efc1ba8928977f2efc71a47b3a59a38dc1ba8f1e810b012c042956f066e1ecc3f38f228f67021419b804b2ade1ecc1b38fba8f671f9c78840859f6a01b425084a7010a0fc2141cf9f24c502167da806d0942008c38084a70dfe04fc04282831e4614d47e4851685073ed40378e9f00e23b340368e7104960b8417287a91f8a0adc0cc828305562b9406492b0810b3ed4125806f00e21ecc1b88fc51da23a84141819901093f161b0849b094a1f9c44b866b1f434a5422647b39f6a01b4037807100ae3f147e58ed31d463f4c0fa8fa10ab20a0c0be87b304f63cf47ea8e889fa73f4c31e82309fa71284ae24fcb9f6a01b41b084a7094214d4a074fc59f6a01b425084a71f8a3ba47e4c55b07f13f167da80230e021bfc09f87ab0a2e14d47888fbb86ca3cf27dac04b06c202427d5c38306d63c8a3d2cf211e7a0db43d24fa1823e3bf27cfc4a709364da405983de9f3b162c30c85b69f0f3c4c52d8ee09ef719447234dcf8c723cb26aec03910d5355622b92c085531bfc37e856505521b4a68dc36704dd24be49785749a331b747a94cef8c963cb260fc6db1c8d300602781e125e9296e3248a5a97ef1c0437e861503ea480a497c877056624ba5e5c3c12585296e38086fb14b52efe1b88e3a97631c0437d86170c3238fc52dc1e31fd924be1c093308ae3146c30c857092530e2479048c19e7a0dd471d48b38d663c1476d82831d55226e44d8e3b1e420da4787489b913638cc1b98f0a91370d941bf8e348fd31fa478783791e5d225e77d83711ded218e1c18ee68fd30df41c18f0c8fcf1f9c1b383711e1d1f9e790837d1e151f9608c8ea28f5f3b3c0358f1e8f571c0437f813f0642150428b47a98a96153476647a59e7e0e3479747798a3e147478b475b80e23e723a5c4030b5642ba39ec73d171616d45b6473d8b5e16b45b746818a3e0d9c9834665887614a4342465d8a9a15d231ac55b0c66161a2ffc313059a0802277c5ed21e511ce20780c906690f3e17b85ad215d0cd626584b128710b0626590ae852b0e9c933414b84da53a2073cfd908b213bc2408685112e210a01ec03d05823ed2042c7af0eed001636d8005010a01342ae80e720123e548ac837322d9039e073814b23960dbc8e9414b86e60e148e140e79f8a3eec1b58fb4812b42cc0cb81911ef5021636d8095010a470c8d183772395025604c855d06c2161c32786db22da02548ac4005813215741b085870db6001407382950c9e052c8a7837f22d90b068d1837f2395052e04c855d0b0e193c0a54295852a3eac7e283771f750a5614a838506fe46b214ad1b506f6474a073c6db0aba026400280e723960d8404c86db0aba00140738295070a0b0404c83510aba161c36d841522c50b062ae86db2012470a14ac6db1f69052e36d8f9481cf0d842c3803d06a2039c1b583731f7640247ca40e79f8a0dbc20a91d2807b) (q (ReplayFast.packedGroup 6 0x145c402861b0a8a482c7a6874d25b215847698f510d561dda19ec1e500fe0004750833d0776187c5f2433d80fe14940008085067a212472c803f247a21d4340433d80023b920f2c07f0a4a019c0218001010a185c0f2854b0ae64cac43a843d247a21ac79741e58c2e01fc29280670086000475080850dfe04fc79883bb17a224f496183971012012c43f8169038e4e042fb8f4c80ff019c0008ea1010a1c0437d807f1e6614ec2ed8617067a3cc42a5932b087a3cba03fc06700023a8404287010dfe04fc87681e50a7e1de43bf843d17a6250403f477f8e021bfc37d8f3f1e7a176c2bd8585126e145a3bcc4a70942126c252854b210a1dfc79f94111cb5079603390ed000202140f2856707262f4c21e84411e85079603390ed00023a8404287e50ef211045e989410726079438086ff0df604fca08853b1cba145c2be85da8fcb0b6c24d86ce8f5b4b648c647918a96187c97547799eae504473044e9927a3eea26ccbd308763cba01fc03f17950cf631f8f3a84fb176c315918c83cb14d472f88491dd5039e000839280cf000475080851d0a039c5e890ed00ce2f7c743839508764a5474740e787760ef474594111c95019e7438e7f0002021416d86fb05ca04fc87680670a7e14d49c38e8f07263faa033c7010dfe1284252806708d63a4422b894717aa01fe97e851680cf01fc22c80671cee156480c8e7a80ff43b438086ff0942129403f846d203239ec07381571d12206443b88b481cf1c0437f855d0a2e250436b843b1d1d01fe4a38bd50a2e15741c940678dfe1bf422984591cee406473d806b25ca4b8c40c827d10ee1b4c45a855d1d1100262c294e6800302147ea80010012152c03392b3210a21cc95f84d91cee01fc748901925ce39ea03fc54b1aa9019e073853f0dfe1bec7ea90ed0d4a09b4004854b0002021438084a1094a04fc7408ef500fe11b474e806908b213640338947102e3b2c28b827b0aca4dfc1438f1880ff039c29f8fd5027e021403f80011d0204641cc8e3300be4e6c3b792bf1fda0a9c78c40e78012152c0008fd500fe02143bc81e51e2e15d443992bf09b23a747338f17094a126c224808505b60b945e983991d0204740738ef483cb3f540f2843b087a3a3a0f2c009000202142a5925b200d039e13a825b1755002603f8f1100023f5404290ed1d1210f45e984e9073100067ea807f010a1bfc37d800100123c4471e805f01ce14fc8768e890d4a10f413681210eae3bf47a8819720323b4a073c07f00123c440008e3d00723f540428f4f087651cc402880b101e4afc92c8775054e0cf47a88ea320323b4c9f38d191df900262a580011faa02140048e3303363b2c7708ff914b63c54789931f10e64afc15384d91e32406474e40098012152c03f8fd500020e6437f86fb03ca039c2d2c53f04da43b435240e79faa00042a580e70b3a296c7da86fb0dfa3bbca1486170e923bca073cfd5094a126c224807f00020e642a5800903ca0c6c04280e71dde3bac37d843b1486371c717851f285251cc779859f100a1b743a6865f1de1039e7ea854b0002039c7ab888b1c7d039e7ea84a50936112403f80010732152c00481e50b4a1e440738e428f230214253849b0df610ec6e387910b5a16ac6298fc51b711e4621d94290f2116967ea84a50936112403f8399010a3fe42d28e411c862ec421d87919ef637122d2c54b010a16948168f5c8b4b152ca1486170c32122c7b086dd0b490796ae48e3114b6066c10f8ec903ca3c0ca1486170c32122c78041e5810a129c24d853f109243b473f83e103ca394a004c54b00fe3f540008399010a129c24d82b703460664ae48e331c5a3ed452d80090a7e21248768e2707c2388c0f2c43d078236e2004ce33056e390c21d8fd91c52406437640019faa01fc042804b000214fc94a816909d21e4428f80091cfe066473d8e7d14b61ec40f08e8b1d1a392c98f803f03c91e46042807f1faa000494a84e90a963bd47c381991d963b843d88f15263e21cc95f84d91d3a40646aa8f188013021403f8fd500960004844824b09d2200c40292bf10161e449bb800924f913a67888e89087a046475184591fb213a47ac447f88ae1eb43ab40019faa01fc04280011e223d3c3f2852908b23d6474440019faa02142a5877900023c5c23f84d91d5204740008fd50ef23c5c23f8f0303323b647778a5b0f623d5c43e8f5c88ff0214409923d0df23a3a000c47f0002210442186dd010a152c7ea826b09b1210e7ea80850a96136440c8877094a128407f846d0dfe0b8437e82e505561b4c2b0884303323c0476f931f14b63bfa421cecb08763f62420c47f1082046474b81991d3521067ea80851082047474b806b1cee39a4401400188fe1de47ea80851bfe000421d8f191d3a04747e440019bfe3f5403f86ed1d4e0004420c11d1d39000622b80851d4a210c420923d257e4cfc00093569d4f04747554ea5810a12026ffcfd50ef2152c03f808509b2206443b856f0c2e3f4c374447f9faa152c23f8ea5010a3f6223fcfd5094a126c224877908fe02146ff811d1d563a7421d845724ae1d5a752c43b1ccf10fc7404dff894a126c224877908fe01fc376487d8ef2012c04282db05ca4c7c30c93030b1621d443e827502d6059427d81c703c249cc2db8e49078239ba23fc54b1faa02142b2901908fe) (ReplayFast.packedGroup 6 0x19e38086ff27023c9c2ad863714fa145a025c04307f6000471a804b2816010c1fd84a709425062032c4d91dc5010e000804300ca019c79185351c6a0e445df81611e4d019e032804300023c8c03386e71e59053e2a2855b0aba157c7938f2b1d9a162c32f81390e99019e00082130afe00041098ef70a6a019c38086ff0df604fc28b814f12aa33bc4a885ab082624f20a7c13f0dfe1c0429a851700023c2c0cb8ee31d9a053c9ac88491ce2395c1e080d711f5084e04281e528123b8a0f2cef705c20b942ae855f1e563f3476641678ca23f4a073c6510e9101960008f0b03ca010c03280e70c2e00047e98f2c81cf000404280e71e4e3bdc790821302ce15da109c19906b5039e033851b0002021471a80e7247a21d42b785490f5243c4795406583ca159c0218001010a01ec793806504de084c19e435b9dc63fe4766433d9e52126c2528f210732112421d8dcf1b8909be0008f2700f6159c0428ef703460e646e78bd880cb00e4033851b0002021438086fd0c2e3b8c7fc8ecd0f52066c02e80651dee2244795856120261852032c001010a084c79480651e4107960f2804284d7200c73f42138dfe1bec2d241e580ce00040428f0b1e424c7c0b3c875247a200c74141618096179c25384a128760fe2073c0011e16021494a8f2904de3a0a033c0011e4a296c7714065a67e48b495940439e3e00060008ea100ca010c72c8ee5094e128419e404380023a8402181e500ca019c79880e702ce0584799854b010a147c01f923d10ea0f0479b849b0df61294742844f088231646f185ad0add059e26c8ee482c3071c0f2800100ca019c798851f010a3ccc0b08f350b1618640b38e59078248ec01f416780ca00040f08ee482c3019400080671e62010c25384a108fe3b3c0cd81991c6e047c77c40e78a3e021425384a10a7e3b9426c88491e6639641e0803f101221fc0b081c71f3a3cd423f8ecf0336066407341618a7e05a40b3804b1df2068c71b40e79c6e4a5477c406780024634032800100ce18cc79d40678e02156c25384a10dfa18541f882131dc901960f280011d421c0425386ff09421bf409f84e900ca14d42ad85170036415c03380e70c2a0fc410d82131dd60b8437e83bb23ee2a22073c6370c663bca06cc11f1e0d019e38086fb0c56176a032c1e500ca0eec1de80671e96504472e406780ce13a40f28065077a196a033c4e903ca01941dd83bd01b20004750808509b218ec7a58e5f1092300429f8e7304d6019a06cc0011d42129c250827d1e96397c19e865a80cb13a40f280011d42019406c8ee904fa3d2c292808509163b4c1348c0106b6397206cc06500023a8404280d9072636fa06cc4e900ca036424580011d4209f402184a70942187c76a819b1c7e05841f840d980023a84032827d010a09a4073807b01b1039e77583970c3e36fa032c4e900023a8403284112822136472e868101ce3922208c4e9082218ec77484e9082218ec032865b8002129c25083f101cf086c7288ec7009e010c000819b01ce38ba208c06509d2010c0008ea1094e128432d847f08221a043568c011c9e066c0b08e228d5b39ac0cd81991c4a047c7364681894e1284a024411894e128472e833d809e078497a83f080cb185c27481e50002021425384a1067a104423f80651e963b4c292835b86b600fa032c4a1094e0004274847f03ca01947f0923d10ea079428f854b0002021473a81611a35104630b80850c761044774433d89d218b419e44118a96147c9ff433d80023a8426c8ef281b300040b08e2e80cb019406c841084fb1c0437d95dc83cb000475087010df60cf4788853503ca09f478941e5867a3c440008f0d0e02129c25086fd03ca185c30d8f151dc2167e2ad861504260fc20f2c1e509d300048c641e58b3a0cf4788853500023c34750870105ce1bfc16d813f0ab6145c00d816903ca39540f883bf0c6e29f20f2c33d1e2214d40f24269894e09a219ec0011e1a3a84042854b067a39bc033881910ee3b8426c88ab1e25136638086fb0a76078c2f1433d8ace010c00081611c66066c765821b2319058602580e780da502a033c06524f9010e00080431d421c0437d80671e2614ec2ed918d0c5a3c72033c00100863c3475080850e021bfc37d86fd027e16740338f110a96146c30f857310e6039c49b8bdb17a22f642da83bf172239540f0865702c23fb496c8f19067a3b2a0b0c08509361bec252853f02c2113c7f58f1681cf019c073447f84360fc219ed2bf24160c6c09c877702ae1ab4359874d180616845f440678002021409f853500ce1c0437f89370a2e01fe2ad918c80cf14d400080431e1a021438086ff027e01fc033861b1e2a3b842ad848b17ee3b2a0f2c8491dc101fe78e86332319019e2c289511f75010e0008ea1010a1c0437f813f00fe010c29a8067077613a45e84067808614d403f806700023a84042813f03ca43b437f86fb0d4a1b5c1258f2f1e7210f423f41e58e021bfc24d86fb094a113c79b84d9088213a45f889410b56145c2be8bee808701fc033804300023a84042849b0df612940f2853f089e0cf42a5859f1e6e11045f88bdf0b564caa2cfc86b245a1e4219ecf311e9e0eec2208bde83cb01fc292806700860004750831b010a1c0437f86fb0dfa04fc0f2833d1e620eec5f3893d12722fa49618be50b3e))) (q (ReplayFast.packedGroup 6 0x138a208c35b116222f4400831109b20af44ac91f50992104226cd1f523f2551c1ad8a070917132423fc7210d4e11e623880ff09cd113e18687f723ea104639086a708210cf63539194807b00f42618a36807b289c19083250982113c19e8a1f08ee00f219ec495144e0cf451784c1089e284c2d5850f0a021c0c2ed8321064a0d6c2358749147e1a9c8dc84c90e42230c8ff92c5087612f450b444f889e289c19e8a2f0e0612ac28785010642284c2ed85ab2362477c3a4835b143e131c26e885b23fe4b1425e8a17088241ca227ca27067a28bc20184c114250cf651384c1142623c42028a27000e282c255849506460cf420b83ef147e0ef62f390f28777161420b839286d30c8c19093ac86c72a244298982867702447b74267819226c201ecdef142d001e00d802306c202441b085090a020c8413380070676161c325803c867749c41b9838906fe4682003c267000e0da4325836306750da6190803c86c70c841b4836506e23ea211cc6930471099e133836286770c849e840078642001c23f94fd089e3ef2003c3bb0a1e14242808513000e114c1de836508f611e455f833b047229d42ed8ac90b563eca1dec5010a120d8419094fd0b0e3ef211cc321064a08e2003c3bb0642226c23f8fc1077a122c546832914da001c219c4d70982485a003c3bb08660ca455484ad155e233c19094fd1f7a14a41b183fb1f5e38e418b8abb0992001494e8fc310b2217c2aa865f0fe21d9c003858f0b1a1882003c80d109a204c3e1800706bd122e23f832129fa3ef419284d309150ef6280847f064253f47de850f064a0cec22484950976176c7df83bd09170014235447f8a0214241b083bb06ca0df42c38fb088f32b9c55484791521113e370803c88230c9498b43bd94da2abc2d58ab487770d84280850906423e9c7d183710b0e3ea21adc4d706b50da67d1837d1f610d8e19083691f4e3ebc1b18fb686d30c841b4836f06f6467a1b4c321234a0da48df43978b0a0e4a1c8c6d508d5099e133832107223e8c1b58fa487230ddc1b28fac84cf0dfc133438f90b613921bcc13b027a1efa1adc32527f10cf6191841727790cee25c868285070c843738d1484fb209c1e1426f921e02744e9426d84de09b4557426f88ee2a54136c40f1201099e190838506e6467210fc41929cd084e0249412829f3f841bc8dba829713ec28285de810f016406d8387010d03ee290857281f3050428b92e90036205206ec3d9025102ce3508908810b0bdc2d684b10e15010e1e98645083500ce022833a800300040198043010a10b40594085808600cc79780010f56021406e8f310aba157c07c40dd808600cc79780010f56021406e8f350ac6158407ccf1f0f5e1d5c79c40dd8066010c772803300863a140008337049602149b48f33263e03e443a40b3853a3e7c772404380020cdc021854100a61a6c935407f8d8e11aa025cfd91d35010e000854109361294226805324d500ce00087ab00660fec2b0918c806700cc02580430ace000493c833680db3b1c0cc8ede8067012c019849b094a3e82025c3fb0002150419087010dfe1eb402540679e4e3d7c22b8f4080cb3b8c77884571dcd012e1fd918d07f6000414e8f9f1dce00043d5856107f60a747cf804b00ce39f2025c00100661eac2b083fb053a3e7c021833704960214032804a80cf000401983fb053a3e7c0218085087e3bbc032d2951dc63b7c763807f1de1012e777851d1dc63b1c778806b0cbe4d5c9768684808700cc021800100960e3c7a593691dd1012e00083370cd6052c000866b24c600cc252929521ed00ce000803300863c949b48ee28067010c1fd80010f5600cc14180b326d238fc72f804b1dfe01947aa80fb043e065c7a5855f1da901962ad839a809700041fd8f9f00ca0a72019c3fb0e02000419086ff0a821eb47178067008600043d58545066e021477594111ca200cc036804b25a101b62ad8eed1f9603ea033c04301ba3baca088e508087019c0a78e2f00023f7c2ce82e705b6053c0f883fb008600043d584a709420fc4308806d25ed053e1fd80011f3e0a74032833702970b6c17280f480ff066435c40678b3a0fec00087ab00f6019c03f82830afa0e6a03fc00107f61eac03f800107f6150419086ff027e17dc32b406780f616741fd80010f56052c0a782670426019a133c61b1dd2156c776414f80020fec14187ab029e084e2ad8042829f01ec1cd414b80f616741fd85670c3e019e1cd8001010a129c24d84a524c619ac1418bd907be57240a590f680cb00042a080530936129487f404b80f60b9c17082672b91010e1fd918c8003010c1fd8ea10002012c0328f248097000478580671e46010c1fd804b00f60e5c7508085094e12841dd8d5d17a248f40cd88751d9a11fc98f8f2680cf012c0008f0b007201ec02183fb1d42021438086ff027e14d40338f250a4a0eec961880910fe053c0e381611e4e156c28b83951481058630d9380829f0004785804300ce3c941dd804b0072021429292c3100a482c29a83190e021bfc09f90a120ae006c28b855d0abe053c7958ecd1e52307c1368ef680cf000402183fb1d4209f431f8f2c80970004771804b000238d442281c71e1614d402183fb1d42021438084a709421bf409f84d910923c9472b8525077600fc404887f00ce185c30d859f1e4d) (q (ReplayFast.packedGroup 6 0x8e41de8779043e2a2401186330c761de4190851b06420ff48ae914906ce4542011c2390ef2087c5448023080a248a011c3bd22c6132c11c8779043e2a2425784e310ca200442d91ff077a00b4011801b064200a43188637062a475c1b182b7078208a40f08959157a502c04a43bd84721de41de8417000e297a1b1c36327722b8a1dec21f047218e4317862307f60ef2311d3b90efd187e01e8a36843f087c11c83230642187ca7b862d0c62458a30fc4150471087e191832107f6087ca7b450fa3e249d210fc2390c5617442ce83fb043e1de4190850f1246102c28dc39314bd143e11c8dd1118e1e84287891d28aa18144d7450f9ba2231c3d088c323fe08e4258870b05ee2374a2a860512b507160e2937487cf00040f742398bce05f411c83fb0a1e0f9c30f80070a361dfc01e90f315c5146e30f83fb0826296452f84b121e5143e1ad817c87b70c8c19084c1017a0f7211cc17d000e179c191832106b6132c11c8add14be28fc1c9856712b2143c3fb87fd23f21d9c09886230c4e03042ce88ad07b6100c544450f862a514c18982b7057e281c17889e115c61a54a4d4239a6ea231c46487a1105220040be84cb026203044568325025e03fc35182390cd6202c29a423982fa132ca3282390a36143c280832306420f6ca5985dc847305f4a328323064208e429a84ad142e299c16994f70bb225aa407d21d0261146e0be84c906420c9409780ff0d4629b46f78a67095a146a405c4ad15291ab6178935a8b4b0ae417694a0886712c417891d486b71bf4219803d0ef20d6c3568ad686b719ac01e835b0dfa202c3a08ab5153628dc26385a4901719ac01e835b0ef2143c28083210d5a176c3bf8ab515362a0c2638477083e3d1c8da91df077220b2404c4b105e24c32401d46f0806535a18bc2c7062d1f9626f87af904e217a3d6c14901151de635686fd08661dfc3bc468386121a0a3bcc32309ae18041fc93e50ef10f361e683108f571d14a2047a98e8656523c8c5cd27711dfe25884af15051de619195048eef173c99747138b9a4cba1cbc3010b9e1c4a1b4c301220d087e25f836882fb0e5c0be800714a2161410f801b0052130c181932f0b9e02fc0944397944e0e5c56446b98ff251720bec17d144d09be269861e82fb05f4176826e82fb1ae44bb802d0046006c0148777159205f453894a3144d1dde4878ac30d7225dc054861f0e8213145138ad105a61fdc26991f515524ab485889a513f21c9618282c7046655220bec3b115861ae44bb85010a1e177456485ad121e02a40be8e8b2152135c3a446b984de289c35c82bf12991ae64878ac3144e0bfc05483150fee1fe48fc91f523fe1ae456887490df6187c26284d30e424ab43918aa9134a179c3c4812f216206ec060845b08be27e480191868d731d04564935b296629d2356c4d70c3d1a0e30182228d03173ca3f466b86420c946f7465b860604a22abc4bf0e550c5e11f8307284d06ae7cc8375070245fa0beca27000e294419283211bde2a444688317007a2b2426183030c3e04a426280a7121e09bc17680f101e6253415f830d0fee1ff48fc91f50f0e1eec098812f0182031406180c901fe1d6426b84d30f6a2b44554810913f20b1c090807b01ca0fec1c983f30ace179c0d587250aae05f2310c2f124fd03de17a80f68c3f1bec2619216878346b41e08ffe8b3f274c2cf88e48b4b2b2448e8955095a103c94b84e323aa032443282ed05de26bc40089dd12fe43eca298a028b3f12b4208c40f0642138c42f87870ece18a42b3839900f64e4201ec321064a0e5c2088a27096200f45178def142e43a445d882911e2132c289c40f09c500f61cb803d06420c942258007072e282c19085850732167c208824b0e06140428986a5023e50522cfc397144e12c40038a0b007a10443818321064a37bc50b90e9117620a42cf85850e8a0e4c51f83fb2a3d167e19183250e921bf49d14573916243a2208c007072e282c1cb83210776289c01e89bb145e12c417d812911e2029c20784cb079e138c4b1885f29661e1c3b38a1301ca16ac03d86290ace0e621ddc32107750e5e1cb82f106460c84192857313a612c420889cb1bde131c29a885b23fe1c2c2ce859f13ae1d2c2d689c512ba130405e83e08b3f15cc00389bf13a612c417883210b0a0e4c1fd91d48b1b216c2bbd1ff21d115ce17883970ae615dc258841106420c946f7857d128e250426390e9247214d22bec2bf062915de4e992b7129915ce1cb8321064a1fe48ff857313a637bc8748a908ae71ffc41487f923fe0e5c20883250962563c33a92f10a6a131c54690e9139514d6270826d09c50e5e17884110a6a12c419294790996158c8ea826d9a520c841fd839704d9158e25884e128c221922b0c405253d14d6125826e8a4b12c4979451b88ee138226cc30724a5113e23b930c88230bc420883132a8e27e426c87f68823551c1ad82f10a02006c1908325089e12c42088def12b22a8415e830d0ff21ffc8ff88292b1e43a433a89e1059209dc0b494b309962a242748922889f0bc419083251bde541c548830d0ff247fc874826e8823104422782b9057a24aa227c4c905e2113a208c4c905e2104418685098fee11fe8fc91f508fd104625882f10822563c33a82bd05921324280801b04ee05a4a59945b127a235c42c84e9880a) (ReplayFast.packedGroup 6 0x148402e817a86470ad40f4817900ae00041ae805d06b20c8c36e8ec286bb07a415a817902ae3b3c07d805b02363a5a07dc0011d5e00dc2a3861d0ee603ea1acc547000201749d0920b10e651dc19186e31d810c8e290817a856b047c0f4805700d2055c13480011c6e38b47208e2b0a4206547ba8e3483d301a4137806900ae055c1348f4d00023af47988ed3032605e401b81e9056e1bf45e1878917b905e60348178853f578c3fc426984d23ba4772886304d23ba40008eb10a423b1c0ca854d0dc615d477788750f4e3f4473e42698c764b7c134427b8002148428e8ec082f305e47988f3d070a09be08f8e3c82f3047c3d94157a31a086c13440938f663cc471e836f1e4501be24d84a50af101a6373805780023b1402b8f2d04de3d4c74980691e3a14b47a483650df2201495f806f1dba0c8c0ab406f80ae3cb41378f531e923a4c0008ec500d23c7429683650df2201495f806f1c8e10f4252849b08960a7c1ac90f11d5a0d9c6e1406f856e0a9c0498f6680d3001c796826f1ea601bc02b85330dbe3d9c2aa8e9300023b1438086ff094212947a4846b08ae05e40348a49102e145c13d855f1dba064c0358e47023a3ab4147937e82f33d241378f530a663cb402b849b094a0dcc723804d06a61b94226406f84de3d4c7968057094212940bc86df064611ac7a4806f06e6398a037cead1ece0b84172806f1dba0ad41478bba82f309bc7a98f2d00ae05e4191c6df1ece115c7a4417984de3d4c796805717aa0c8c7b0855100d2206c3db83591dba01ac0bc8ef306b707d425384a10dfa2e7432783ee86b31284252829f08d901a60ab835d1dba01a414f8eac8647001c1378f5300ae000476287010dfe156c49986e50a2e3d942998f1d201e3a4a137cf2d00023b142908f4906e20c8c7b3845706ae000476282db093606540d08edd04de391a191c05700023b14191819503423b748788e4686473cb47a4805706e2152c0008ec50a421b642ba8f6510ea1e9c7e88e928643197c2958665113e16043af8d2b0b5a13d202bc3211ea6015c72380011d8a4934796432186421bac00383211ece015c7238f071e920004762819d006e1c0437f85310646145c2af8f2d1f8e3b72191c3211ece015c7238f0700023b140a08edd110a095c7494321800e3c1c0008ec50e021bfc16d82e50aba026436b80050a2e3d941398259137909b612c8ba680af015c779406f800e050438086ff06e20d947a98f1d0abe14cc28b405785063b741368f070642015c0378f2d1d5a15641ac87b510320d7c22c8f4886430b6c24d8c9702510a0e16d849b04df3f3c094426d84da3c1c0008ec505ce129c16d849b05ca4c440c88e9304e23b7412b8fcf00e24fec732901d1eb607cc1f095451e3909b6783800104de0a0c9888f5304da3d9c2a4832284db001c79d87010dfe0c8476e81411f9e1ec42b285171cca09b47b085390a8e18743bd8f1c8643000476285210a9a0c82191c0011d8a1484190c57510ea1e9c95a8e928507001c1378f0700023b1438086ff05b6126c37d82e5094a0a0c76e819112660c847b3855d0a2e14c4a8485331eca11247f5432185c20b9435382ad25790a0e7e793fb04d909be79d8f4906d63cb2136cf5b1e76000476282e7094e0b6c24d83df1cca07cc1df81cf18a105f6207929e82bb15740ae8586803705240ea400782fa0d6c00340098586420a003c00700361fdc0be8009095a19aca26832112d6104c1ed4009803621640be84cb00120c8c27084e307f619acadd826c800f006c42c800702fa132c3358a45095a138c1b1853484cf116c954401b80360eec00d817d04ce47d48ca86a723f2139c07f84710996001c4f482c70cd62914256853510ca200447a94550642264c4b282291111006e137817d04ce47d48ca86a723f2139c07f847109961c8c003801b149a27a4529845b058e19ac2f68a45132612b484189bf007b0bb4954401b82fa099c8fa91950d4e47e427380ff08e200f400d8749156a116c22f91ca803719ac0be826723ea465435391f909ce03fc23884cb02620304391800907e6104ca26853510ca200400d845b08be0a0a00dc01b04de0c4c18a82ed056e05ac4e54283803619ac8e590e50506461c0b583c10dc21c3c8e291c7033e18644a843c18606130c0be84cb0e3247242ce82591392167c4eb416b8d2a09da00dc3030986140400d816b02d21a543c092ae877304dc296804525ad0c86169826e84cf099c01e8ae284cf09bc0be86fb124619ac55084ad06422aec23b81d9278e0f04084826710ca281c40082d30626260c17690fb13c10c860be80090646134cadd93e507f109be190826f0c3d0c860be866b142e12b41ad8a3f0dee132c47880090642287c29a8f6b08ee107c42c89e7278e076488c882d058e0304064845f07e657344c7830508620b5c0038a0b082e104c8cf8a2f14260ee420844c5881e45021f3c4c90ac50f06004832309c2139426283fb07dd0ef620784e486cf117c7b3436380120c8c1fd95ba864b103c27742a5a06657ec8bc4239899213a210fc4b1203d008e276802303223e02096c0011d763ad421d8ec0812b1d84385402d85ce0f9a014c2a50005008e8878195227900260be8321064a37bc0048023043e179ca2690f280130ef410f8239001204b4202840b1481008e11c8779147e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a402f805d00ae03ec290803f1dea3c2c0cf930710ea1e9c95a8e80807f148437d86fd007e3bdc2a5806303423b7c71887b11e0204b42b7861d01a904b643a923d04d5018e2a590851cfd00fe290819f00c600fc09688a31e52053c02285210dfe1bec91e87a70066436c95d815b085a092c35285371e4a21ac2d785b51dc63c7c0acc6511bad04b629086ff09421bec2528e351c86421c983824b10ea48f43d3803321b64aec21686a50a6e1b5471f846b1c8a16d422b8dcc807f067c01f812c829f21d49f586d51e5504b68268e82807f067c82680630a42421c983824b10ea48f4019842d1f9e1bfc37d8e8f1c961a9401f85371d1503ee00084a70942126c2528eb31d6a4d9c2a580fb0006053c715812d1d61053e0d188a2825b147c0008fcf0f62393475f861d029d01be02f87e700ba017c0348897000201bc75d819f0ace3c842a588c106da1e94797812d0f4e21d42b88f411ff23b9a096cf210ace23040008ebb094e128424d84a502b23f3c72d406f912e00041c4837107063adc71a8f1f033e0e34792806f1e4e151c2b888750f4e05647e78e5680df3fe4771406980be01a4494806e81cf12d4979406f80ae017402f806700021bec5ed82e505b609c45d381670cea0b8436a82ad176a2f5c5e184b100db0ae4310406980d2015c036863b0ca2191c02f82e7094e0b8424d80e70fd20134a1d822700de08ac05e83de81cf015c02e805f00ce000416d82e50232039c13886d502ce2e9a033c001025a019c759412d8002067c0cc8eae80db046402e800100be01b402b82db05c21bec37e82e5055604b45da8bdb17ba039c5eb8bc30d4e1b548ca82f104e623245d388012ba504b602e805f05c20b94155800100da0b6c1388edf1dce3b1c73e8e991fe211ec2a690f881cf1bf45ee82e105ca0aac5da84a1094a11bc4598bd480d33f4c02b4067833e0654764405f80ba015c03486e102ce017a032cefb04b23d0a02fc06900ae017c370849b094a0194299804d00cd024ea1d808a80cb0b94034805700be1b6c170805d0dc20a0c156800105b609cc250849b0dfa12942248065175634bc679846b1a4e340c35982bd1e09019617282e1055a000416d8273025a0194073843b1e063b640498f6281cf0b9417082ad1df63b440498f4480cb0b9417082ad1dea3b2c0498f1880bf01a402b80650c9a017400082db09361bec17284a500be38c47158e3b02ba1b8472282731c860964073855f27f6161c71f8533089238cc21d83211a59039e72280011c5638c417082e51c5a0ab4049c1911749017e034806500ae017402f4067889a0d4a02fc64d02ba1b8403383fb01263a7c02f800105ca0b6c1398efb1e860674136405f894a1284235800105ca0b6c139805f033a2e9c5ea82591ec6115c794405f894a128423580e71e0a3bdc02f875681cf000417282db04e610b40738f03087e39fa073c6fb033a3faca878f6302ae3ca2049c00105ca0b6c13984a70942126c37d84a51d763b04761838508d64d9c02f84570eae344c33e8dcc80cf000437d86fd00ce039c00140678c9a057401b80930a6618d42c3855f02f6019c0ce81931d9105ee37d86fd01ce3a7a033c2e505c2157c15684a5094211ac37e8bdd03ca2f545da86b300ce3d147828edb06b62292049c0930df61bf40ce80d581ce3be2049c6e100020b9416d82730df61bf406a80e71e5e3cdca588f0c80cb01a4049805700ba05ec370849b094a019429984491dce3bbc0bc8e2f1dc210ec1bf8d1081ab129424d84490df63c0c0f48fea80cb1b6c0bd82e105ca01940a082ad02823b7cae180d480cb001c37f87010db605ec37084a1094a145c235855f02f20194ae18bac83d33bec77a837f1c6105ee00082db05ca1b84139417980023b7c75882591ddd024e034805d00ae0464049804926661b6c0bc86e102cd05e625284a108de000417282db04e23b7c77382e105ca0aac74c8ef1050e116c67a41678002059c7598ec104b639e20b3d2cb04b2097c73f40898a5e0222049c49b1079022631f85dc810f000476182571d2101a6774805d00ae01a40008ebd1c7a00dc77e819d1e46017c04380890ee21dbc3d392bf21ae3d3c79e86d526ae3d42043c6fb0dfa039c049406980023af402e8efd00ae0b6c17281671e6204641388e8904ae3cf475184a1094a3eac791846d08b2344a02ec08700d2015c02e81671dd1055e02f83731b95021e02e805702ae021c08f8e2e810f1b7407d808703423bc4773838927d621cc95f82a71dc5055e02b816700b903ee00081671d61017602b81e900ba021e371827a80bb0ad402b815700d209a40bc81e9033603ec02e8001010e197443b82b30dba47bc761408783d2015c0ab806904d205e415a819b01f6021c43a865c810f0a2c0bd81e900ae055c034826902f20ad407d854d02721e9c043880c8517055c0bc81e9056a066c49a417b80ae055c034826902f207a415a819b02f603ec145854d056e1bcc37d86fd0cbe1aac2ba8ddb10e61b8c9058f5d1b1a20bc0fb82f125920c3a043c05702ae01a4134817903d20ad40cd80fb0dfa2f742a680010de615d4439887724160acc41785ef036e3cd475f803702b6215404382f30fa903ee0cd8ecf1dae03ec02f8ecc833700040cd81a11d5d05ee15a81e902f2015c034815704d200041918ebf1dae) (ReplayFast.packedGroup 6 0x161c2098011129224c4492892d12ae132c16982ef1ed647f43fb894501821542008c141027e004428f813f0ae201f420886e12272417485a9143081e097c4ea4011827e02744b989cf056600440a486e7216916f600c802703d602fc09281230a22142c2818141027e576c2de84d70c2a17242b2858708260fca2e4c5f7129116f600c8027017e0e9c1ee85110a1616f49dd871907ae17222ded5db0032009c05f83a707ba16f49dc83d707e117de4988925124e177626585d785de070a2dec3a7014e144428585bd0b934b841f745bd828204fc1fd86e10aca25242a489268b3f12b42714579939e10144e04575899641da208c411136e0af44da4571828a04fc9b9456f929224c4492893b12ae0bbc2579116876f0edc81345658f7a008a2b1c9eb150a3dac53443c18282050c1e0455d931623b451595a114751566265891912260bc4219874b07f61ad447b455585da0eba2a8c4cb06ca11fc542454d87f61ad42a5c405081e29e22a4c36b0a8f032490e453d88ee076229ac2bd06210fe616383f88a5b0b1c156452b828a04fc9a74521910217ca28fc6e7023e1a3a28ed40120b24dd228dc4b109c1146626487228a2f11c421545078dfa4d32282c25f20b9140617b874a80fb050409f90c700fa451a27ac2f70b5a102485744ed883252fa253c7230c36138a240c4811ee11286861911d03263e4a24dc6db055912060cb90a288db42d47c28193221d11664ff895f294627aa22bc2b906291126aad80be886b1444281941d07d60c042ef441185760afc4f243f9822a4e221fac69324090f8626a933a87bf08a434043dd8df60c0c91143db8fee121c99143c1860a089a11dc2b904750efe350920487771cf457f8b070b562c221b2c4d3283d0d769ed926317f509c637a84b50fd9070ea8894e28353070c9514007968606a46bd800703d7130c32d41a99a9e06a46ba40079aea353c5a180071af606a617884b108664bcc18983af261a102c33a87f71ac63564a4e8d6b08ee0d746b84007968635d42658123024a353c4fd81a9187652cc05c8d63095e10141d784e3252e0bb443280c919f220046508315056e4fb42ea81e703d6001c13841a98df62d0c6a78d7505de0b4c3ff8829075e358c0d4934d06ca35c46ac83b388f6102c27243af895e10148ea437f895e16d41b34373a8da128c88a4371a0fa0fcc07f85e720150dbe1d987f086db131c153436b8996538a1b3c2f12a2d0d961d38413067e4c642e092a7016e130c14b86fb060649744fd8365093a37ba1b2c3a708260cfc14a8423084a012c01783ef283e156ca1a41a99ad60d8c0d48c3a86c70e9c18184c30bb2487c05e884f279648d20d4c4ad05de4c341d389fb08ee11f46b88d590436104cadd8d7d0bce13240d4872286bf1324256876121d10d768fc84e701fe132c23f84710d8635f2187c6c30d120ad4187435b837602d406883ae86b3167494d435786520f0a1a9d46d28024dd425180c11fd10d0e07f91e88647108498b43218f5e0f0a187c4d50e6d0ad6306860700950ace054890a811f023c046802e8557493c98b40758a0a0b1411f850709f601d2154c3012bc215a491f85c300950a9e25684e0852f0d0c05d83dc8517132c7bc84de85070684a0890bc84f701441ec83550a7a1c62003c00726e109b600394de84d7001c3b64269800e17e212dc0070869095e0039248845b001c9ec421b800e0a5a104c00707e90816003868683d3001caf341e5800e575a0dec0070409068e0038f82833b001c7b64199800e17220bdc0070bed059e003820882bb001c81440fd800e03f20adc007203505660039522829f001c2eb412d800e16f207dc00722b50356003936e812b001ca2f4087800e4b3a03ac007159501be003916480d3001ca3e4065800e5242031c00727b9017e003869e80bb001c9f04057800e06f2025c0070a2d00be003802e808b135436187368087148444e92b4807f12c426480948067011401f803300de01a402f856700ba015c02186ed094e1284025821b07e23fe4ae480712671012e25384a107f20fbc03a91ed04164074ae44043800e05042b380010e020b9c25386ff05b6128437d82e50a7a4b6428b82710a8a1a94216804b00ee0fe41f7804310da07cc03193392b91018e328822c8097000425384a109361294025819f26ce3f6474a404b80963bda022c03f006601bc034814100be159c02e80010e02129c250849b094a01149b3854b00ca092c031856510c2059a031c4a5094e0004250849b26ce018c37f86fb0dda14f4352842d0cd21202032c069007e011425284a70002128424d936700c6017403782db05ca0194353846b04e2344a032c00700d200fc02284a5094e0004250849b26ce018c02f806f02821c0437f8ec30aca145c28c835680c70004229845708b23b0c1548e94808b0174037800105b60b941388ba7000e017c290805d00d201bc37f8701028200cc022853d0a2e159401f806300ca115c1ab40659dee095c7414063810e3c12022c05d02ce000417282db00ba09cc0378ba6807f01bc02f805d00023aec77d8521033e3c8498388750f4e4ad4743403380de017c02e8057007e3c3c0008ebb008a3bec0cf85210dfe1bec7909087260e092c0328875247a1e9c01990db257610b435285371e7e21ac2d785b51dce0564797403f80de)) (q (ReplayFast.packedGroup 6 0x4be20cdc42109a611ac0cd86d92061066e302825700ce066c26981c1045201fc9d783230d7a07fc33486f10d3642ac1f983fb082e192430592e9040a006419d856e83ff0c8c32886d5266a48120cdc42109a60b82033c257045218149d7820b01a612fc1a883910cb209bc0ff819b00ce047c327426f84de3b4c0d08067023e38b2137c191032606541378efc8cb3255c9e089488723161401943518a0600641c88585269a0d421c8d34d0cb21a1c21084d3072240c2343c65d29aa194a32cc019027e134c1fd84170ade02448db811b1edd12fe03f9031040a1c0425f42e78dda1934375425780fe095a170d153236d01fe21084d300fd095e12b860505ce1b2c17042e784ae1814a9c82e1897e0b8417394f4897f108426984bd2062415422583ad08d601fc43042578c0a05049e4822105c24d3412b84bf08424c5c2c28f890cb21b5490244bf8a0600641a8c35125f1095e21084d304ad0f96102903084af0f9425e84a8833f12fc38c415f82be095a021c19f00851a0643f88988cd71afc12382ae8a4f12ec3498747268a171c2dd87150dd20b5c2bd852700950a5621182948cd30264a9a43ab8b6a0eaa332c6eb000a1bc232ec6932b1518e61149220840f0c0c103405b80b61dcc9f5410b850e042a1edc2d307b6499208ec471023a0e62175c0c104cf0fec83e42258bf2132c1128be905d62edc31c8be701662ea4176865d23f247d427391950d4e54e41338be08cbb18e45f382eb176e02cc5d482ed0b3118e611282f10c722f842cc8be90bf247e48fa84e7232a116c986463985d62edc365953885d708945f485f91ed62f8481886750d361a4c5d48be705da4d7cac742259276132c1128be705e218e45f287450cb62edc1759211056e0ae45d4869b282a0d7232dc74525060b1c36285f50bf608143754639844a2f9c17885f9099605f457442eb81fe04241f08be0844b12ec39587410c562ea416a82eb044a2f841ef9493176d17e6257861115d2184425685f915d513b6176863885bf0bb490c41a3858a068a16dc4b909d90a5e260829681670bf4059415985be0562016c2db005917162e294c68c9f000471541ff80023af20e7c0011d89072617981fe82eb073c0e44139827205d213fc7ff04fd18e615c87fa83470c140d1426982f609a231bc20b2b610b2e165957681fb142c07e463585ee532a318c0af2af5053e162814e81eb0b2407a4167860e059a0acc2e702b1187e21086a28c23141c25786110c3e18c41fa8be08c6317e430fc611095a187c5f5462f818218b626981c08c3f12b4283914b178e121c30f874117e60d8c3118b948c3f12b4283914b178e121ca1f861f172a2fcc311c50905a5184628384af0c22452c181862317d218ae3a0941c8c4712bc8a58bc50a0e0c0c2438f6b176e02cc5d482ed0d264a6cac592f10b3a2f9420791fd111e03042f381168c23141c00884ad0bf20c0c3118bf31ed62ee4163862b287e556c0de8bef0d9256845cf8611060a060411992d28c572fcc3a38bef2b422e7c1b18b950c2e2fcc5e3862784660b4c16388890fed188e28384ad090e1d0430fd43f172a2f1c17781c324862e7a30ac7432ab517e628385cb8d260c0c94d949d08a21c740f545078962121c7b9850717f2172c60194b3179a2e6417783130fee1ffc8fc91f51052139c098919526ea030422d85f78bce13942ecc3fb07e5172e258850717f22bcc7b98487179a52cc5cc82ef03860c4c5d187f723f252b4a608bc08a0f12c42568bf10a0e4f046014507896212b45f885071ee517260dd94b8879b0f34270452d828a050429645bd880a510a2bcc6fb2bbd15460a2813f0e161c1417a867504f226da2a5c30905d1147e00c80210056009caf584b1096e29c21f1c237018d0f7e9fe94ac87bb1a9c11d41d7857208dc0eb401180220f72152c4c9226500461528011060214442858141027e0f8c1ef83050a3e02744e78a23159a27d405482ed057213447b591fd062a2a9406087f709a647e48fa946d0a3a128c42b93b48a3f0a94008813f06020f7c28f854b0aa2283c51d84cb13ca28ac25794651ed6510c94790f310b2286c07f86a70bce47e409880c1100d1546008851f027e0c041ef854b054a132c2bc84e30aa221949cc85ca8af3004428f82a5095e3e342b183f589860fd22a8c4cb09c621944008859253e0c5417689df28b626d21f1c0110a3e0a941808143027e0c2c2a885cf03e6029c1f1855d1342262c4ca8555130d15762ae8579141e10142a44579899615240e182ed0af115764e78a232a9e2b322a8c2a50a22142c28185150aba15444d08acd2b422afa2a8c0110a3e15440f5457181924a5a2a8c54b014e0f8c2a48995134e261c26584af086b0bb40be43e38586172a152c01106021bec0a1814505d2130c28f87412772173c395843503d60acc7c6854b0612576c0a080a72bea15442b8916307c60a944c385878996145e176929e87c700ac28a87350e660f8c28b84a88ae303fca2145518a92262a28fc301028604fc2ec80bd03e501f60a0813f0d1e047c03e40118032009c0f580bf024600443a3955a802308cc00c802703d60f7405f86fb028204fc2de8305061200442b28949126224944a7892d12ae132c177817d1ed612b44a2934d127d004600c802703d60f742de8309060a02fc1d8850b0a06) (q (ReplayFast.packedGroup 6 0xedc4d04029804e0504015813f026a008c03e86e102f20064010864b0b0a02440148143139e102c4de4179827e04d42c441438056009c0a0813f0336128412c84808113009c0a0802b027e04d4011807d028a022416a82ff05f625844db8149216a02f624d8410811304d400c8145017a49040138141005604fc09a802300fa23b40088a33017a258428880890286192c4db86e102f2052491190b5214610440cb83f9060a3dc4aed808a8287009c0a0802b027e008c03e814514561b842d68273227e43048b98259136d02f64768011004e0504015813f026a008c03e85110a06050c1f481ed0c7e02f42ed419185b6128c2f8413580fa00ac09f8141004e047c373866680fb00ac013807c824f00ac0138141027e42e48898191226d048e25780db85da445a015c02b00222352015c9531262252428380db124a49944a784cb05e2009c0a083130fee47e48fa8131018223540e189270056088206dc02706ce167417f83e881b312bca21402b8bce18049ba8956804f00ac06c81270c0a036c51d8027074e105409180c1041e500487387a10d4e231c0d28a1b216214b44f241238782520c4f28f6b1435009e01580d90452036c4b0893111da048c12b85110a06050400c813f004e178c05f8a0f0b6a02bc7f190051fce19340ca900081b7049c01580d90c0a073c09182f10452095c18987f723f204d406d81a5156e133ca568131140a03041e041a581b210540158605053104d617883130fee050400c8143004e02fc0d28717060a04d422c41a59302528c5424135a3ea47e417886f50c2e07d42818141003204d4a0092fb28ea4dd414680c501860a3c080854f0d561fac2c885f311021d8ca5188cd0ac6019c3a7880d14c60d5405583331fc9036e06c8415074e048c93a87f723ea47e40e7802b0c0a08a40a0814309a21c5c0979475060a083ca4181a51ed6036c4b641a593ea27c422d83e681b749d43fb91f528ea13448fc812f28021ffc41487fd0f760bc437a945b1ed60a341478aa5128a1fac25884e304de072c06d81a4839f03640158605024e048c11481410286247c46c92750fee1fe48ff885311ee0e9c20a8717060a083c47394831ed62412093c0d9299200aa091c02b01b208a412b850b0a0600640a180210a2a051409f80271232254c4bd81cf0dfa0c24562815b2486191c328822d024e048c4ec81490006102c2028a55109e29fa0e7c25715be095c562802b01b2095c519822912f60b4c3fb814102861c5c01580d904ae28cc114897b05a61fdc8fa84c90e46179ca4c8919060a083c4ff83af1ed629fca988ab081b300ac12b82b3039e2b4c519895308922b7c3a480d905c20c1410889fe81b3050406c42e192320b84519897b2932103c26591fd23aa0b4c06084ad0fee1ffc54b91f923ea20a427384e506a22b7c9e0947508b62ac21a8c14102860c2481741cf86a223b40e782b306a212c420784cb04660bfc271885b23fe15442d594b3141d073e1a88a2a81b3073c06c8edc8a3f132c1f24351856600ac0fa851f0dfa0d4228fc2f10962147c48f8ad9099605f228fc2f106261fdc8fa84b106ce4bcc29181350992445c39191950b16186c2a7865f11a621a2159c2b304ae1d24224c6fd00560d4618482e1046503660c8819301b109e628a85030a22142c2b6827906a210cc2a6855886a328ac4768473131509e62658919146626ac4ec80c9244d00ae0158230824b1bf41839222805708ac0928931131623b401586fd0a22142c28185150ada032413c817113ca0c1c170c2ff244509e64768141204a19448118a23080a15bc507412580561bf4115825705fe488c183812505e20c4c3fb91f904f2239ca5693b1120909e612b822b00560bfc37e9223060e049417883130fee47e42b7827906d60ebc4ca4279934253ac1a84125923226ac4a989ff01920af463b84cb158900ae1158257005628ec48f8adf24ea1fe48ff856f150a12dc97983670cea167417081250a56277c8748a9d240a2adc5668405254100ae12b822b005628cc2b78a0f096e15bc507898b11da51548fc88590472288a015c257045600ac13c8ac50ade29fc257823910b247e42244279a4ea1ffc41487f923fe08ac0158145027e0bfc2b7851f014e16dc979867504f215744d08239132916de25894e48a3f15bc170859d0a3d15be05e85d105c100ae1158617038e095c00c8135004200ac01389191196238493a87f70ff21ffc8fa91ff1052242c26484b1232a522c391836709c61a9c2a786750a46197c2f385ef0b3a0fec3a6887b0b6e0ec41fe88f30b0a0b843768125023e3e2c2269457097f12741f740d981b2391a236c6012ab911ae26581c288932464a2a89aa87cb103c1e743918962440c8744351a7622a9219dc5e72b750846268814102860af4a298f6b18ee1fdc55880c123f247d438b84d325f61c84108811728cd0b860a1813f05fe07ca137c4b106cd09b68fc91f525f649bca3a425784ae004448584cb09860c0c0948303056e00444768019004e0b2447182ed061a1ffc414826d0e8e1ddc22442578022235448584cb11da04fc0b588e3057e0bb418687ff1052095c136c0110466244ca59946511ed095e1818019004e1d1c3bb955b03ff02fc0f5419b828204fc236406780fe134c12b80670382066c2c285810c86182c1f2851504da) (ReplayFast.packedGroup 6 0x126e545821b153d120e1fd83fd0906511455c448384364f3452e421b8bf60112106c4cb0a59082e105820d093624342418339144a086c3fb8461813a57bc4e8421b890e0c0c10d89f703d6243418f831b23f220e4a75846113461a9c9b28acf0cba0b1c94d939f1111120e539850723f2133ca7584831345141e2618319063a208c2a683c50796101c2ce932f1581120e18f831b1072120c230956b159d126e105820d063e0c742638507093628442a3855109c214ac42c8a7b0fe20b3c0be4551898e086c4f682110166270c17684e510ca200418882bf0c21151e2078a7b0a561974108452b898e0c7c18d84e110b220e424187f3150e1a9c3a193148937082c28384c7041a10142578319063a126a283c4c7041a0c6418e88f9095e141c24dc49b03d5141e2578403122a131c250821b0dee23a43d48920841b141c240820d098e151a106c507090224345398a250a5602742a684cf097a0832295c33315821bd418c831f063a0274267821b103a08344fb8827028a0f142958ace8a9b029c057812905fe25d2295c401149e0fec1998ac105e21bd418f831d099a1614aa887f1134622c4385859d0b6a25d4114932c8a0f246c5408ac7095e131c2028319063e0c6c18e852b09be216442d8839104a1fcc1e286a7015e25f417f8129097a141c54c452b958e12bc263840506320c7424d4481896212dc53944638fe2208c1e5433984222a3c2598a72842312b42578a64841b2a3c10889d08417118c29584c70a5a0ce4a59852b098e246c51a897d05de086c500820b146a53040e189ac8417131c10d8a01296625f451a82ef09822b840e18313135a1fdc3ff82c7060a2224414826d08621394105820d02fe09141fd80a3202e12022a3c6f509410ce629584c70a8e2a6448d821b140212b426385070d4e0ce437b86c515c1141e25684c70a0e1bdc57084e110b247e41b593651359141e25685068a8f131c296c31d063e1bd425887ed10b6146a295c90d099e2b1c18f831b296628944ba82f103860b4c4d187f723f220e4098846101821a9c9b285030a4f1054288c60507e50fa625a83e884231bd418c831f063a12d433e821088c7118c4868a250a222b3c26685cb0e260d8c4ba82ef1ed6070c16989f713461c943fb451584662222288c90d0606185426ec7410151118e23188ef09ba172c50a44dd895a144451e84dd0e2628b226ec4c7081e137424188588a2312b4263830306320c7c30a8a2d081e149c26e446388c6172c2888713098e0c6418f8a930a2a2b6a293c85b0e8220c41a893ba8a23131c37b87130a162a4a231c5cb0a22131c18c831f08c6248447f85158e8212b415393bb10b619d48914463898e0c7c18d831d081e1314272885910ca20e440087f308c60c4c07f8287059e0bb43f884ad13de2a7c18b89c68a23131c288840f0b960d8c47f88db095a0bbc95445118b960d8c37b84c709ca219440082d312d2142e25684a08a0f131c250450586320c7c18e8f1b1059140e3a480a8894f0c0c261827b03d5128618f831d1059126e05387e50789120e18f831d0dee13343f84339863e0c6c19c448180320d2c22544598d42487a224c2a90823116ca3a43f9a64e0f1a1f4c319063e43a433e88b68673069419c43c189a21fc21dbc31f063a12dc9d4827884af0c7c18e825686670bc425b833286a319d4221433386320c7420385ab24664d6a187c23f05864df2170c6750e161674a5542b58b3a081a159c80105a50aa618f831d09261e8c097428fa6c656ea13cc2f1062105e637a831f063a1fb40bc88c30f3657e4390417985e21bd418f831d0fda05e411642738d864c5a134c45b1a2d095e25b85ab225108b627b84f111861e6c3fc9475025e43f418842218dea0c7c18e94610925086e18f831b0212118c41f87a329590846419881e841f19d480f4209813a2e1a102c1bb05ae09140f78639009e00620f4c54729c5079611f93f4839f06ec11494fa8397173c3a193b8837b12dc11c41a5863a0c7c3f64191867e12e46f781910b2e10942118023016e023c3c641a3882a53ba0cec4af0471066e2e7801d2771066616e9224832f1ffc41487f723ea132425884a704dd0656178911682f7567410341798906211c45341678b2652f20aec65f2029053e29b8595004100460088526828b004432d408f8022023a0a1c0110569050600882a8827f00441874075802201d209ac01104d104b6008821a824f004410441258022081206ac01103d102f600881e4812b00440de40918022068a044c0110339021e008819880fb00440bd406f8022059a035c01102b901a6008814e80cb004409640638022035202fc01101290176008808680970044037402f802201a2015c01100c900a60088062804f004402f402380220172010c01100950066017801180fa009c0a0802b027e04d40118019004200a43708011033642d4887914312860244093913506c244ec035843b284a201495f93570db64512008c01105aa009c0a0802b027e04d4011807d028a02f2014c2fb002301f40448027028200ac09f8135004605e437080290022238c15f90b50a0a450a014c027028200ac09f8135004601f437081790112008401488e312320afc0a180f71286114447e402980fa00a43a486fd004e04d4015817902820494911841106121cb439795db04f2)))) (q (q (ReplayFast.packedGroup 6 0x2b1c93a87f723f204bca7180ff134609c44fb85a5154e4ebc033850284e3027ca59897513a2289418d82c70242252c52382bf0292432a116c09f0b9629cc51283032536167432e8ac1063207ac48680a708c2101c1fc4211882654a2105c6f70459042e07f82a8813f0374085820b013e09c419984c90dee0a6410884ad08ee0c842078405155a1c4c53542119516132437b83b7042208b21dbc71315262a2c50a8f6b2b4227bc4cd8363058e25a41c7c2d30a2a1fda14cc0dd0216082c04f8333053212b419c84c9142a0d8c3118968867f127ca4142998532027a19ed51b08e10cce54c84ad08ee2acc14cc29907f6132437b83208533132437b831f063a4324147c7230e42179c353828e84e3027c10580dd0532132437b88ff095a0aa40d280ff11860cf4238409f8416042c06e809f06662a7c23e8a5d153e12b451e892109960cfc1a28adb02fa138c1678270868b1c4c2c28417094e0e4a19fc40f080a2b6c3898a8686670374085820b002e027a190c4e304e3069442d422186064f2c19981ea83ff044c0a7c1eb027f02dc05d8018804b14c42978206802f135c26186fb0e8204b49dd93b9288a05043448691029e04fc254842b004a005c0ff409f95c22a64256847d08ee295c55986c327622b5413993b3084e11c407f809f2886100c540409f89820e9c2098365052e56ec03980190286027c9bd420b82160374105822115c21bf41388a8106424d345594321946a09c4540891b296625f417784cb08f6295c92289db038616944d694c1140109c626584bd04e22b549d881450e8a2acc500831f063652b4084879d0eca55942334271880612bc18c831d04e251942d7885b12fa209417f86cf07890886181929b0b3a18ac32e8adb0b962a1c26582708417042c06e820b044109c618c831d095e100c19094648417132413883f506064a6c2ce86930dee172c97881eb08a21c741a2820b120e23e4257822c8417029c21284c90416103c2a4888f132e179c19dc06b022d09c632e85cb03d6245453d80a704150886264871b0dee0c649e08ab308f6295c11684af09b62a0419f819108261d248d6420b86320c742578405078a1ebc271410b821612c437a80dd063e0c7413884cb0fe2216411084e311de102c105840f06750886265822084e312c437a831f063a132c3f887f7071e49d4138438f89961bd4258831d063e1fc43fb838f24ea23ba1c7c4cb0dea12c40d2879b063a0c7c3f887f706d649d451e93af13190d0636183a704e6104cadd842708e204641ca834102850cee5048a2d032310640c8410b81ba042c26484b10dea08b618f831d0fda230c224410b821608b450e4299920e11dc47f4271943a11dc50a410b899212c437a80dd063e0c74229833b021608b450a847d055228243f887ed053203fc42c879b20f60b2409084e306d65004047820b131a0304051422d8992088625882208217132425886f5001e002c18f831d11fe23bc154827105e208b43f688a911864e3408591948677108426984c909621bd418f831d0fda230c3cd94688533132425886f5063e0c743f888b121d208844dc422d863e0c743f6822c84f757a41c9834100f9082e47784051421037614c80dd04f6082c37b8a1d071e12b49e08a14853309ec06e86f704160cec14c890715160e3c2578a6b296625bc17783130ffe20a427283bd07f6102c556819114950a669e086f7071e0ce4a59896905de0a6219dc4c90dee142a14cc4c906261fdc3ff91f510521c8c27285e707f60a6213dc0dd041609ec55343238e8e00a4363900c84f7243404e89d104f6289415f894a84f71bdc2688a2504f62b1c13c82f1076e1fdc9038a7323f2179ca0080c12a621c6c281890c84f709ec51284d1041a274417683110fee47d439086a7064509ee5128a8f04e209ec563427189a20c7c18e827904e21fe213dca25121a0c6419d918304f607aa19dc90d013a274451284d10dee0c6418f831d03d6029c13d906b06761674a1790df04be46cc38780a90f2229cc19c846286774ee4371820684f702744e882ed0606130c268827b07a20f5419d920686670f64103427d813a2432106c4c3077d037610580dd04fa0ccc51a820d14490cce1998ab30d862b1c2658323153212b425082cf26190cce199820d12190f0e060836486670ccc1068a73154e02744e886fd07d24d345474333866608345534333866608349d88ac084fb082c06e827d15c10e3e18f831d099620b213ec20d159d037606e838f0e821d1c13e8a8715722b6c37d83c3269a2a7a1e1cacf099612b425082cf02fa24821c7c0dd06060c6418f93b92776507433a838f159e2a1c54f84ad0b9a110c56d883110b62b3c1de8920871f4eec33a8303283a037418c831f071e0f0c5538a8b14d612b4221943f106e0acc4b743c3a776126c9dc438fa7764ee429b813f143909f63a08a3c81bb120c1818319063a03743a08acf15b612bc201838f153e4a6c2ce827d07850e3e2578319063e0c7413e83c30b3a081c33a8443272e139213ec825071d037624183b10606130c9dc93bb283a167433a80dd067209f424d8aa70996141213ec3b106720c6418f831d159e2a7c56d8443080609f441a449b8a6e04fa241c3b106320c7c18e932f0cba562c01487470b3a129c19c86750936110c41a88270786120c553821b159d) (q (ReplayFast.packedGroup 6 0x57e8fc91f528ea4bec114851d037622246a58287228e44e43258645082e44f40f78d8524c61d6c0d540f9816236946c884050326369c2d584cb058251941f2833505ea216c42f8c47018234148ff876703760b24962862506b6544c33a85e7212209dc16e82e50486057c111822703c6060c30580f8832702c46568da506d647e442c879f0fa61e1c3cd91ff0f8e0324265852f0dea077c62382f7035e08040fe87bf0aa6130417b84b114321c2438584e30a4619842ce85a307f6102c2418fdd0eea029c0e880df032600dc9bc41df86c64cf429741db83b6077c174452f816236946568d91096214b6202857086c70d8c058452b881e55fa1b1c3631b49143620686248a171344a6184b705e20d9c97983130b6216843fb91f50e424dd42a7865f0a0f17cc44184da8a0b1bfc93d44638b5a118a1dcc87f09b5002e00583b889f3002c3a84139801604e227bc00b0ea513c6005875c801b002c00644db80162082250c00b1099126e005880c8907002c27c448180161d62233c00b0e9d118e17880c90a19118625a867d0e1911260d7863488734874a00442b8cda19bc2154437a02e10940354213842602fc97a930a839347fc37a81c9258d10be178830d0ff21bd42d681af0392508220cc2290b910b6e38590e90b3a0b6c6cd43259b5632b41928da687f3051c2a143e9881e10146f443d585ea1d2a1e8cc75182213bc63843cb89ae1ad21e2c00b096249d41b392f30fee148c2d191f5232a4dd432f854f10d10f069c086810d090b861708708877f002c17b84b109c643cc42c885b23ea47fca3a901f0e16197c2a785230b4621a20aec4cb05de0b4c1d787f702ba37aa1dbc3fb05531d141544363995a11cc6d3433985e211aa199ccdf038636aa190cc7518225544623431fa3ea51d435391f925f603fc158817f0862091409f431d899611cc1f28c1086374cf46f5420580ba08120fcc2c92a25069e8f992ac816302c40fc8741034e07e405884c304fb51140a041f983f209f2154d3150c021aeca22805d026a1604329427d96fa2e040d3827d05510c6633e852484fb09f43a280b084fb069c13e82a996fe2d3c178874b086609bc5b4829987f64d2213ec4b1034e2d3c178933d16d209f494b813107fa1e6c8fc8b5d23fe1fdca4583110cea0adca0a427d816212c45a781a7267a2da430082f10dea030493a8525086609bc98687f90cea0fec1da90170fda4bc42178b72834f069c5c080b10e8202c413e9243163109f60d38b81277216745a78b03045a560a0d3c1a703f3132c5be41a796fa2d3c58184b124ca2dfc0d3837f16d1069e05892750fee05768fc80e9a89e11b2058cb8309a2069c58c80b101d22dfc9c188c7105252cc14c40e9816203a43bb8b8081d3002c0588b83034e2c6426886f712062d3c93a946305e21fdc3fc91f923ea500439087230a9e07e42f782710f7e198c99e8b69096e57acac78523101a228435b40b19706069c58c8b03035e2d3c17786f705a61fdc3f5827123f24bec0749401019a032c26891f50e461c842a786630bde4e0c5bf815d1702002c481932f0e261adc2ce8b69114202c4ac1415d80160b4c3fc91ff12062df410f83e704de05742d9884a84e31bdc8fc91f5051a1faa105d0ab295100b60dd830521f647dc510802d030201720d3cb7d1706082c5a78271170209f42688b2d05da0c4c3ff88290e8e2dfca328b6929662d3c1388b8104fa1d1c1198b03165a2d3c17683130ffe20a426887f723ea1fe43e387d90ffa1eec8fc872304e22e0413e874716fe51945b4851d02de2bb415f8149034e186430e90e3253e13942e5843716e50a665b4946516f909f62688b2d05da0c4c3fb91f50e46179c8fc940101822df418182ed283a2dcc25685d9222d09c65968b4f03ea240c5be81978016134417683130fee47d439187210a9e149413781970cf219ec948420b96fa2e0c268820b17021bec1388b7f169e09f458190fb281a2cfc5b4946510b22194a2d903684fb2e0c1058b81169e0b4c3fc87c709860bec16493ed0b3a05aca57812884e3082cac68b808417082c5bf8b4f04af065c93a420b801612c40fa84d11206185c5a7836725e649d429187f723ea1c84391865f26b9075e299814282b3056411341a58d2a0bf448440278ce6511c34a82c9004e1b1c375417985924f6c5fd869b0a821baca0a806306ba17d42e28fde82171b1c35e802081bb19d4484409f8baa1c62007c3a7082656ea005c09f02f22a3c0058ac7144a003c9f189d0801f027c13e400b813e042c3898179151e037427b800f001613c448680a90e822b3c512809d06c627444ba82d30fee1fe48fc91f504e21f6497d9475087210dc22d81d70f2d042e04f817906320c7c18d831d14e60ce4253810b154e133c0d28acf0e82095c78487f0834b027c0bc80dd02162a9c26783390415042e0bc8339013e0c7c18e82990e822b3c37b84d10fde0694463879b26ea51d42f386a7280203040858806853305e419c809f14e6095c1388017159d09c618f831d0dee0f0212bd3b90b3a0c6418e8823079608b605381ea82f3027c0bc84cf09a22a9c567842104e505e604f890d144a08b456386f5097a037418c831f063a09c4539848104ae15343f887ed1582208c3cd83c529c610044d194c902f22b3a138c09f121a02744e88a25045a) (ReplayFast.packedGroup 6 0xe420784cb00b6172c09c8217095a319417782d323fa1fdc3fe80c123ea1e1c9ba85e703d6029c2fc83f3279e104c6e1413998ea3804177813880b7103c02d8217095a12bc62d8ddd05a61a4c97894570fee127488a421789960c0c9369117251e138c176885910ca30948fc88010d2a04bc18a8909050e30da02dcc75054637b201ccdab27a6311c01c8d911432103c2e58d9b095a138c42c885b23f247d43e387d9251e04bc098937500c2030406185e70bd2028c0d4805b1a0a07ac053820102a6352c18282c7063d054e8fa93750a9e1aac0808153090603cc27842018b5205540ea415385e647d49ba854f23f21aaca2d828d0202098407ec15302aa057a02dc4c321a61a5416493ed03d64244a92826b0ba60f5c12180fd25d100e620784af015e16bca32885910b6217c8fc87c7104a1e1c3b381d5078e0394314922f070200e40d0928f00b604ba0aec041016252cc0ae9563042e369a0aec219296602c41008325054a0104181956302ba12b42578ddd029a1a4c94d92f10846175421280890675057605884cb008205f427182ed10b2219469b91f910020d6c947812f062a1a9c07f82b702ba1f04182831d83d60abc05c824500310a961928219099652cc05882011b563644257946521e64a3c42c885b10be17a42f591f9104a1e1c3b3812f0262018406180b11b22010418e93b903d6029c15280e4863b03fc0f580a701ca01ec15282070dc60482152c0a7143206ec2ce81e7078e46049178039060a352c355810102bd05ee2b386e102f5086619280410162086418e83210432103c1b183590996103c1818335054a172c25682ef0386333a18ec0b1008208041e2831d19b50f16058804104020c941b194b306b10d8e10c84af06690d666f695a119890cd6265817d09c60bb442c886523f2200418a82b706d6337c645945b255608fc64e43338c6e089a192c01700810c8663885dd19b50c76116854886374a5c8ea80c905de3042172cc5b0bae331200bc3030c56005a16dc7410ad20504af080870d824f1216cd243195909f6261874104f90a9663a83d1182212b4152835918c90b0621285f08547103c25780af0b5e0a4ca32848d07920acc41542938566219210ccda71b56103c6568325054a12b42ce8d9b2772061c10342179bd2155469942158baa170c0104201a9660fa20aeccf528b634da07cc745288a4c5430086bb00ba1952020c0411c2203e463980b11b5208040ae8e191c220b4c3fb91f92802030426491f50e46179c3ff8829033a554c6f5415d808203e4639815d0161080602080f918e636a41778e110162385420782011c321d24264926d034e0b4c2558cdd0fee47e427380ff008236a407c8c7305a61ff43c38215008203e46398da905a61fdc09482d505b208cc8c04215808203e463980b1014e039403d8121059208cc5fc930f042a34d2100cc731c2236a42ee8cdd05de132c8fe83af018237ac0e8c3a70c262e5a07cc0f9008238440588da9040206ec11481d11c32085c0ce84191bd5085e265885910ca47e48fa91811002139c3908305062a0a1c6b941d18082384407c8201099608a40dd8683018204c48fc8859099608a405885c903a237aa100c0410162384407c8cdd0636077e1b591f910b2132c0e8c4af09d103e6a5980f8827312b48ea40f9808202c46f58e11095e38542078da9075e132c94b82ed28ca032469a885910ca33744008315056e03e46b98305298208fc2188e1881f30af45fc40e986961142020c0b1008207d407c80e9154604e42818e1309a2142c93a8de7036f1fdc0acd1f923ea5004aaa87228273027469882f106261fe48ff90e91bf653249b286a72486184c184809d1a62383ca6094c30d761b0436a8d6f1bce4bc422884ed084a0d2c1a4816f00d60562074c4b1008207d405880f905e203a4265929f06260fec3fb81390c0a47e426581b5aa8604c209cc26f0b3a0bc425884cb253e0fec0be8e1703a22aac1e2959318e103a602094c901d104ae3a2941481d303e402080b105e20c4c0e887f723f210cc26583fb0262030430983ca808303e40748cd90162077caa88e130192027469882f10dea0c4c0e187f70ff2121c8fc87dd23fe565c30092f306ce04ac8748d6f0cea148c33c8dfb057208dc08082890e8a4bc4af181b5036e4c54a228451084631bc35381350a820a8c09c910d008241e20efce0f08c6530c63794b31bcd03a607c80b105e2077c30b83130fee47e410b80e909960bc41b58321066626741e240e981620bc418987f723f20ebc26580e90401085e058933d05e20c4c3fb91f9075e08061b58cc483bf03e405882f103be0c742358cda83bf03e405894b303a312c417883e923a904e609c829283271f0c250415f8902128207ccda5032602c407c815f083207d42658a190c2e311c25894c91b560efc30283a7081636141fd82f703a2341416d950d1161074662382f7099612c416481d10cea1a643468709005e22c445d91f91052138c1fd94c929de36aa0e8d0d32a4a1054302806b07e5057e07c8da50162369c26583e52966311a07ccda5032602c46c8840501f2132c0af8c47035712c4271923910a5057e6d280b11b22132c20284b1037608a4271885910b647e48fa91ff05fe53246d591810a3a086410b815f0592341408b82f521d21c246cd867525e1))) (q (ReplayFast.packedGroup 6 0x1426264850889d30d8c274953b0a8d13a635386cb232a232440084e91666115c5a244e98a1e46521b1c4c909d214cc1b188b08a9b023c090454789920bc497d92110f360adc8ff948b0cea150637686eb0b0a1d22299cb4d16aa43a4592451d8a3a4be2192c13929660c94353910b219a14ca192d4c5263603fc192453385fe41ec1a24531892e4202297c59b004114ae97c814d0a3b484c81844e996ae2d4c5aa8b25169613241ea44b9896212b45bc4337aade0cdc1cc448b8d2a487a23fc40b080a3702210c57f0b06008211cc6bd0daa08e21f4c4e50f1603920f9c00103e50d66205924a8473085410341398472503409c8359096212bc152820d1bf10d6611c940d0272132c83d84211b321014271885923f20dac65a82c90ce607e4a21835b011204c407f80c102420d641f483f2884308e4a06813909961084ab1847f080a33346fc82f1038511fe94b80c9086633aa235c40f0a91108611c940d027241ec164867303f20d6c210840f081610146e083cb1bed1086044835b20f6132c94b84e3018221641f991f909ce03fc090835907d3023c20d43598c0a0b7e08b86a2827308e4a0682ff06b212ac09480b5017209ac30f9251047250341ac82ff095604a405384af095a3fd416f8cc32b4206d409c8de085bf08e4a0683591fea1bec25784ad05be43ec8a587f728a6357a1e8c8c7042d0f2e0478f7e878b47e48fa9392870347e48fa848a85bf07ac05a80b904d60b7a0e6d40128ea07349ba4363a3ea085a13cc26b08e108e617f823906c612ac13c94b305490d8e17f831b04720e042658d0d1b460d8c65a94e30f3647e48ff885921d2138c6db840f0eee36d21b1d4b31b46132c6cc840509c6216c42f91ff0f0e43a46db84c306b60d8c363814128861b7407f83c4870352cc26582390702349420284e310b2217c43291f90f0e200427380ff079610cc6a143cb862a0adc1e2c1eb014e52321c0c2ed06761ddc1c0946321d20ebc6f2438185da0ebc6fc433b89960bb40be83af1bed0c76a2d831484730bfc11c831b897a09e60a68129016a187c135c11304d508e619d8239296612bc25684c91a3a0bb4284831284730ceca59831b063a09e41c0823905ca0e5e2078d2087031ddc11c8d2284f30d6c264845305e209e40be83fb081610146878d2106c61614302822901aa195a18ec45305da0c741ad83810eee129c17283fb10060e548e08429011d0b9626984c921e64a5c17284e28703134c264817d07020e5c6fa438186b618148ea83fb06c6470423494f88473132411c847f10b10c6e269838106360e5c643431bab42032418d92970eee1014690438188a60bb418e83c50eee0e021e2c4c902fa070c2698cc9072f101411c90f3252e0b9642c85e701820b921c0c4c903860ebc665431d89920bb40e18279080a0c721b9c2f102f90d8e9d982ff22164c5c00c84972a590cee9e0833b06b30bfc8e08325092e10a408983458252057605a815c867b076407f957122310ceea599250866b134c1b98858854b12b41524245848a15e2192c4d308e21a8c35384a321ce4454060885920fa0fec7cd4321896212bc6fc431d8a4a065c33e8a6084f3132c87984e3252e216442d8865018a47fc40091f528ea47e4273948b2bd609e432f852328b6003218dc4cb019255440e1929705da101469142e5822e51b216fd1f506790b666cb8d8f21d234020f6c1bb045207b2152c4af1bc90a3e21084b928910a361fe929c850f180c0c6426b821e0062128c05705d108663618470842f105c14741cf850e510a0dac36b01924102056c301283900e601c80410e2602b20cdc7470602173c0e78396815b02b46d280b1013a34c401c80410eee06d40568de7016231bc057803900824cbc2ce819a836b0bb43e387f9061a0afc5fa419b80362fd20aac56900c5054e257847d0652137c091c7af078d02b605680390e260102056c0ad0072066c0aa80410162085c091865d02a5048e30284c902460fec2028c5b05a61fdc8fc81b4824749b4ac68122842f132417284af080a0c6a0aac1550071066e056803902aa0104058819b2abe37b463a8201899612bc17785608337066c20282008337066c100cc5b0bba33120cdc4af063505563bb804082a712b42578ddc8247316c0918c24827301ec0cd40ad807201043898041016236442028777188e02bc0568dab033a216c412865d265e366c2ce83c706520d146c240ad8e8615d416c405b84a2578a01cc0391b4a02c404e8d3105da383c551804100b6384c18987f70ff21ff48fc91f50f8e20943c38767027250049ba80c3018a17ac2f480ad18de08042e58dfb02a61c946b7415385da0c4c3fb91f528ea47e497d87f90fb2054c33f815505bd080604e8d311bce14ac05785af040203941e3801b0c520e0449740ad80723694058809d1a620bb4707805b1c260c4c3fb91f5027251d435393750bd217ac8fc92fb01fe500406280c303ea1ff43b387f9104a2a8c02081c729660d6c6f3852b042e35bc13881010d5606e43aa8481090602b491785a7078d085e18282c70f820c720aec0b9003104e670980b11c1e568466c405b808200e426e80b0807300e405883251c2e369c0ae8c7105a61ffc414819d1bd21fdc8fc84c9008204c406091f50e46179c2e58dfd095a1764936403981620104192821902ba) (q (ReplayFast.packedGroup 6 0x1a1e205827b19091a1665982d3182d125624a8c948d070424a2146819642306467483e519d519fe25884ad19a919c617784ad261912561698c06849319c41244397880a0e5a162c2c50d8a1252336d2451b11165e2cb8d468c43102c26f45fda69a3da401945ed899217b42d7936c8bbb0be42ee407d8bfa0e9c14a807d00460d2498c43c185de50b20cac4b107ce065423b84050781148e26484b125e609bc93a81950cea148c3fb840b23ea1c8c8ca858b0d4e153c32f85f3241222044c8849a8bbb0b2434d80f512121bc4375824324610f0617884c706264bcc13787f723ea148c68b87230d520f022dccb7b21622cf22afc2f10bb913ae23b8de4890b440c2dc44318cc2179c982430d89920bc425893df061a188490385230fee162c8fa91950cbe1ac4283417585e605d21c2c2372bc61f7a1bec48508610a4617a86f50e3d093e084829129c1093608695bc83a70b1c0904175835e16b437a81d3049a05d441d41d38dea4d44127930903a506260c4837586ea0df47dc437586ee0e0c1c28fa8831342947db4077a286443c2758189271e157c3ed94cd00ee225489b8545228a44f47c29095257e117c1ba93f08bab175434e820689ef1f5c27b466982861ad2333c1a90b26182a2add13d214242d21f5c7410e2218ac34983eb05ae0b5494985c100c6008439c855b0dd101be38a923f0a6e01ba1abc3ff06ad013e18184c32682013a331c1491779045e08b84d322a60b7a0aac74102a906fe0df95728cc30c1caec4495860e49dc7ed931d0e7d0b6e1ff94ce82ab0c2416d8495274e1cec30481548cb71e64a56413da9120b4a09dc13b027a1faa32cc18510a507162f681c483e315ec02e81f0817b1b1405e441d89a21bdc20e946c805b0be4016465789a211d232ac01b057e1f1c35c46538d6608ea327d4552b121122326c2ef1ef90a7e15c8237053e5172243c0c12261080e05785af0406121c446424583760c14122439585fe0e52325cb3b081e358a323ccc91996021460646438ac62c5231bc4b12bd518d68ff820e802300441f5462588064a7a301c7450c064a0c3984623a95a30ba30ecc4d0e96312a30dc2ef05da30b22e3c675291516ee58f958d16390b2e16595e2802300442e385bb00550ab637782af055a15ec8be46198b5e36ca20ec41d0fe117ee17782ed15ed17e6178874a80ff01fc09245e3880a06aa0c5c18b16a9081600082048bbb0bbc640439188fa0e422edc403080a2c722ecc3fd080a2bf223fc2ef05e23182052c47f2a6d015e02b80a48ba31274ae341558e820552013c747004d0db623b836c82f31d140bc41ff821e07fa14ac6ff052905ae164816a83371f440cd45cf80da00e210dc745043501d6182807482eb1bd40ba427f85de09fa2e6c0ff2b511726177930c867f230c3cd947526ea4beca0086a70bce03fc060833e88eb134c8fc91f5026204bc06080ff07e6493c2f395ad08e9171625784ad1bc116e62d595ea87131b2c1c4415f865e0cb40af45b799460c5c64845a98b5609ba2cdc0ff062d165e6a88853185d16463a080448b133334a518c188b07216c836885e832b12c40ca416d8ce61a64010404f82da013c0f54049809207aa102c1bb040908763c7821c8adf551cabc41a18342431a277c4af09dd094613182508aa71c049e1453f97164e0c5c74481971a100c5b843ed818a030c24040558232015413542e984b216e2123c4d307da154a102c17f05d2091c0c08204875b1354368439b875a4ed20f8d57503e101363788393009a0e6a21ec6ef0a7e1bc20fdc1fb087610f483841fba35610fc83440d78fc63e5c0fd843b2072035c7fb41fb9fe6035c81a404d809a07ea08ec11d0ddd14fe29f810a8adb4bdc039c07308e1129625295d505d1029600c815d014915a625884af1995158e207840519910e2608582630f250df61c4837d1f49158623e8dda8abb1dac432455986d632ca2aac36b196113be20184ee8aa721bc035452f8c7e15ec2974215842a1bb22a8c4d50e824d1a13dc41509a6161413d800e8a9747e48fa829ba8020a6c9ba4547874e0fbc9bd8142868f0d1c1cc409f86021a4404f452b8d22008210ac3010afe1b8410a8718872b1bf40dd854a83af56ec1ca81d707350d1617f834480db01b4287c6c327660bfc885827306bf05741af450982ba0d8e98b835f892e04a2118c23102090c9620784051bea0ce4664431b881e10146ca423988064752036c06d0283130c17f81392766442c1a2413989861b1c11c814080db52cc09c806d064a0c6c5b88b6507fa14ac59a8b8f16f611f4265839086370c9403681392966142429594c506362dbc5998b6307fa036a18dd54706be0c6c1b182f109924d7c27484e307fa2d6c8748b2689d32164433886486bf0bc42649459079a13a459e835f16451426264832500da04e4a5994c516aa2d245928b4b05ea0ff4271885b23fe14cc88d8708864b01b409c94b3298a52541928b57171e2dec5b282f108fa4c32274d45b10b10d8e59e847d16710c6e5b3847d16b101b617f831b027252cca62836316ae2e3c5bd84cb09d22cd4874867d116222ec03691f910522d1c09884e3022a0baa274c36302722d5c5c782f129662dc4265874b171a19cc0fc84171efe01f408c94f886c704e4a59832506c613a459982ed0a120c4415c95471689) (ReplayFast.packedGroup 6 0xf441ac41438072050c085414b89a647ea0a1c27b00660e9c20a84d305f6130443782c9025204fc95285e4808b1d14022410b80720b140b5819f0216052ca4a85c500da08bc2f081430e9245dc1dd83250ae1050e03694950b8a0b243618143061e106c40180072272073c8b0410b85f61304085907b059207140948365254a04fa139c4b1095a38220cfc19f1b2a01b45a985751895067e0858db30dea52546cf84ad099601b45a98c4b29c606bc17b879b0f7e47fc11a87090592549a0b5c2c5033e09e4a4a806d02963fd424a881107764754137840316dd050e36182fb0ce609cc27e84970946050c094953f2769052e164869507b20bf4ab1816b0986081c29d81290296177ca9f9301073509e626582cf02160716164907b00660e9c26982fb0982434c0e2806d045e12a409486c30d9611a409f874922b2425c09092a5276a417c8a395a30bca4bfc5df912102d215949fb41c585f613048698129016e09e20cfc2c5033e132c03681c52836125457d8b4b041b14045aa41c580da0b2434a820d07b2494424a8afb169617b45ab419f858a01b4147810b0bfa540424a8afb16aa2d5c2d682f70389042e17e8695033e174c2e0810b03fe11c2147c06d0996155c147830f2a02125457d8b55166e06bc04282f709ea1bd4458828907862d2224ac40f0ae10f663a0943c859f0d9400780c10bce04c43cf91f90fa61fdc2ff42c580ee320c03b82c5161a0b3c647877719220bc499e83af190d0b3e1628077161a0bfc207843319220b3c64485cb0c561a4c6438c9325e2515c0ce849d09bd0b3e03b840f086632441ec82c509962614256847706da107c0be929703b2216442d82cf018a030c08191f5104a20c413e94b30fe2324c64383a1045a4dd4a3a83e90bd61aa401a815f07da0f1c2d384a087b3173c162c077190601dc60282c5192201dc2589265191e0f64645834d1912125403b8191161a3214205843287b301dc1ec8495a946321a1ecc077096249946478b0d00ee1a1c21942c580ee301458682ef00ee132c1d78c870e26172c6478689191100d619780350889094e23e8620837b176c32140eb881e1a0a03bc07704a60b1407583d905f206f448486750a4906f625885cf296612546528b0f1932326c0de944b0d36515c26fd11510b112567b58109164216f466640eb85f2132c24a8cab0d362424a4a80ea892b32d44c484b10dea0b2458885cf00da11dc1b6841f01d6446485381d9278e216c416823f0d521abc2c781070206030c41894b3212232a4232c67507af057c22142c580ee094c16283d6887f11dc82742c589620b242e782c502f20ab41ec8c9b02120edca2143d9869a173a162c5cf05e2132c258930d08ee0e2ca2582c507b232840be8b0e87b35464a56438b87162c5a1ebc5cf07ae10fc0bc874507b232aa21fc5cf07ae2c442588cb1081e510a1ecc47708c90f5e07f8109062e3252129d1cd04a50d3617884b1089d094e03b8253069a0f5c17884b1059210fc1ec844f007110fe66b8495162d0f661a6861707ae0b241ec843f0a462bd221fc2c9092a10fcaa38b0e892b185c291443f88a610fc23e82c90c9a185c2918b1304f62c5221fc2f1099612c428d93c703b200fc88c90a710b613a403085b323fe003433b948a87b31a642c4847d04f633021a6c3d709620d34381874909961a0411783e70a4a10fc82f43d78e06302465a868b1312132c58885e307ca32a465883bf0816329c13d80390326491465541938962132c2f186f508ee107c01f9119278e20b42d985a30d521abc061819284a7473412942ad8e8a08fc362830705590d36607926519a5094e1a684b10592094c3a2804500720f5c23b847b1972518c2e3941487af076407f8109062e19c2129c34d05e2132c25883130fee47e427380ff062e086401c94d304a60e2e0be8cd2869b132c604834d195605e465883e516210d3660484cb09622c441f28cb10e8a011401c836d10b2216c8fc91ff05f652b480f80dd19290a8ea498ca2808b0b2410d943d008a17d40b6415387fa054a129c47706da076443281090d1d01de12982a305f203d4120869b121207e49ed8bfb085a0b24ab194b3069a32cc58f8ba31946332c1ae80b510920af4202808f00ee44e41c58f8e8547094c2e784c700da0be4ab194b313522c7c66a867f2686332c20f840509be0a2c42c885b01fe0424081810723f247d44188ca30b6e04c44848ceb018619d437b9475214e110c3f8854f0d52163c0af425384a645d4a4a8039054656340bc8ca31ed633aa151d17500a6328ca5691f90fee1a12029c69b05924244121949522ea0bec5fd93db00a618ac8d385cb0296415c6ad425384a6185cac685bb1966305c177867f19aa132c95483af08fa4d0c665827b197d094e11782fb0592094c66a8cab0d3a2c5c66982a30d2a07ac07181a50fee103c0cf83d719ae326ca2d913884a712b41298c1715ea305407181a5081e3064603928f1ed6510c353953b0071094e256822f09960b24358869502d607ac07181a5040e051c053859d07b207543e287cb0f8e20a43fc84e1092a094ca2d82d319691ac62658cb3163e339c177817c8d4b49b4350c7f70d3f0fec23a4465aaca119234ec2d3181d19c6603867119351a6660c867119ad1a3e40084948d1312b40be42a399562c5c66182a3181d))))) (q (q (q (ReplayFast.packedGroup 6 0xdc6125800902160c3423b847b00a601dc6358b091902315c8ba852d1ed64914619430d8496014c004807703ba2c2c57d83e7161104ae6c1812b1b3d0a3e01f85b3075108365bc8b7b051e2d32029c24b0012042c03b869503d6038cac68207034a029c029859d041a12b41869583169a11ac6cf430d960211ac634420d841a11dc186958306790d666f092ad1bc90cf60a18d48861b114c2918500844f2c246268c6103861524205840f2436064463e42138f3253aa106c4c703ba13840ec885b02121f1c59b93b715f1065629d95010bae12e20c9c2d3211a0f020c6c1dd03b2042457c4009a39a00220c5cda9021235420b4cc4d15f6312c2588512827b000482340538cba014a03ac1431aa5009e3a293aa801301d4004802700725634048813d096212b42519500827b01d4a64818d012201d4ac682c9004e00e4004813d0316434c2e48477059e518cac7867502d209da0c6c075012256340138039001253240b6418b8996172423b82cf1abe178c59e416d828635446a489e3166e354c17b819282873dac084853d1b4503460b68b56804f01d4004802709960b4c3fb91f9026203040c54027801201d417d80272a02050c0688b4d08fa2d242c2860509a609ec20b82132a65034683d807509a60344869806b0381034603a80272a0241ec0c580c101a24a5c1e583588317181416482fb022e06643c195cd025105b66db85e31b31050e0b686730122009c16484cb09c2216442d91ff031a2d5459b8b570316407ca2d9119169619d48c986a702861bb20c6c4cb09c221648fc818d2232555c97d418d899636dc2f193c70c5e3662004c0750c2e092c0c6820d0072024400494c90a76089c57c8c3d032a30fa113cf6b021214040ec400980ea08340c6853b29920022106c18d0a7601d483d82c9012205b4106847f044e30f461a8c3f28c611f4ac78c310c0a470433a841729f211a42a0422780ea063429d907b059205b4106867305f60c3486984c1248204a416e82e3016e04fc13592a5024240ac03882270c7654ac017430d8c2e132c0fa855f067a138c1fd830d0bb20dc42c2922900d50c366308b9312ce0af4186433d90b2219419e903686e3132c27183fb06e1157e2af8b0b075e318a23fc0910996138442c886510024fbc19e927518790cf615e945b173508366228c4f067a11f46208585082e48a40358370831b563403ac091041a01d4a5d8039031a11fc25884ad094704f46b6447f8996172423b8373027a001a1b9c2ef24ca05f45bc418da97601d4048820d007211fc265853b094611dc0c68c6b06e631a2251c1d90212128a23fc56108fe172423b82cf24ca001c7b58e0a8ac3132c29d856102b5024617d823f060a024448445619ed6148c251420d80ea52ec164867302da1d242b085751fea08322bad07b05f6434c2609241025208cc2c1420d85de08348ea456180ea52ec0b687490ce641ec16484cb05f614ec119815b078a21642718589041b0fec2f088030c161084026415b8abe2c2c0be8c7e80eb52eca8084cb05f608340b6803900ea03ac0ad84772532367c1f28b4c82b703ac265856109c2029c42c885b025247e48ff84c1295a165a075cc4b15f603ac617407586121bf416482fb047e01d4484938702b50836a5d95010592132c1068039001208cc2d184cb10b2216c8fc91ff295a155c44485748b470db42718d9f081e2d322bacd51166e0f9400340098072313c27f91191ed607643538009185d08362ba907b29760b2417d8233041a162686984c1248204a42c1c2dd05c602dc09f826b20560482106c4cb0b062d2c1068b528b07132c18d84e310b2216c8fc91f523fe155c97d8723251e1c1ca004575a97614ec2658c4f18962bec2078335866a138a2b0c4cb09c221648fc94ad10be1e1c59b8007081e0384060861309ae571c6a385af0b05155e6da80851b6d14ee25884ad18d5148e23b8f6b18691406636847718e913fe6228477188d13f68b48c4e801303fc00444fb88421bb21f6c623188d0636580847708fa0b2405883ed15f905b616486730d8606343078609010e05b492386ec828718fc37085810af65474017814289d3364423b8d8e89bf09ec6c643ed8ce61b0c0c684fd010d06e61f681b889b70bbc16991d50fee47e4273813101fe0baa251c809187912861e287f6890b1944119447f896212b416743f78212484217ec315295a2eca0b4c16920ae0bf437643d9895a0db420f93a487a3429c88c93c710f207621e1d275061a516c3fb43a989c221648fc885b214e4464a0092fb06f2162c2a786a908ba136c416809b0fad0e6e084840b288508461d38210864b12c43b092c482b71a340ad40919d7202420d0d17103423e52187c40309090bf627f84fb0da50b3e7068f6b1ad90a7637e84d707ed0a3e1698269223d0a366cf94811b4507168ff833e833f15847064023804650da0a1c3a90041042e01c814302160b140e2819f095e14b40228027059252542e78811039e4c341468b01161211f4a318afd2b1e161420b867507260a7413b428d899612bc13cc6a505a5073e5c7837f16150716265819f095e14b40228027292a01b40c58b57169a22c445d91f51052085c1468b48833f067c0228027099652542e78ff508fe070c5b891170d420c4a0cfc045004e506c2658d9902d72d2ca7185710f42) (ReplayFast.packedGroup 6 0x8863898023001e091c265800929c604c4060822100720db41398c2311920bb4a4b422189820d9425482210b8221c430583fb18164a74607427386da31a42b08c6c84d3132c0048c290d12308a123c00f03272164432880103821c4c0c941c190ca20040cfc00926260c4a0c9c0230012064c22b831d1859064e8fc836b0046002418982ed0c36306c39282c4801f008c58084cb001e2c2c093836d054e00e423e834115f9003e58084ad0996002457b85fb024e51641b684e308fa00e457e800f272a2c22007c3fb09821bec3898b07034e0e9c1b2800f15ea0a5c1234127801217ec24440bda982339a04ac3030c29008e26582ef098202540c982d303861fdc3ff91f9105204c40608023006610cc29283fb0cea02f4228844d069212742118668817b12c427380ff017a086401c40bd899604c4060836d09ae11b435a8613071500ce26581310182139c07f81c300660f8401c94ad09ae0a540e88ca3017a0d2434b84508067132c0e1803300724ebc1a08cd50cfe094c65f4033a95a0db46b694c119a9008e265819305a61fdc8fc813101820bbc0e18023007200cc1f28433081600341b284d31bb20704660400d84de16cc17782d30fee1bd409d852509960f948fc8131018a139c8fa81c3232a14641e1865f001900ce01180390bfa008c01c84cb03260b4c3fb91f9026203048fa82ef0386025401984d30c5a0a6c6754033804600e4265819305a61fdc8fc813101821ffc414809506ca00cc1398e0904a6375a019c0230072132c0c982d30fee47e409880c106ca1ffc4148095077a0e040cf40238996064c16987f723f204c406084e70ffe20a43fc91ff05de070c04a84c100460aac25892a10a4a20241fd840b0cea09a41708451089a515c0198cc10692049a155d1f9295a132c09880c109ce03fc8fa82ab077a13941fd840b055e06442438dda855f38846738725000d0aaea56847b06e2376c6bf8ceb05820b1c051854c8047064c16987ff10520db43fb91f9295a132c09880c109ce03fc17781c3012a008c1f292a110120fec1348cd70a22382a011c4c119aa35b47068305058e09b418f866b0a2a0604011419383260abc26a86c32176064c1578009012a0aac258926527620024598831916ed0abe0c9920d055d0b5e8fc87f708ad0abe0048193012a0aac258926500720d3415783e70a6d0abe5bb8b2b0e8a1694a498b3c85572ccc15780390d860b4c15587f7068612e2155c4cb05de0b4c3fb91f923aa04c41fd80c105550ac61208b44855f083426082d30fee47e42d284e7168a03fc163810d0d8a0c1c09082b1055e01c416b420d85de160a0c9c09509960bbc1d88575032617f401c820d0962499414784110a6f0e9c5b08413097f0844a4e85f10a6e48ac25f420d832617f401c8575012a132c1778009166608341638589082a1664243c4cb23f247d409884870a31162617782d317161fdc0d38515163d064e2ba8193007212841694193812a12e42ba82ef0b0649942088009032614f45bb45838972113c5bc4575812a0bbc5c784b124ca2e342ba8b7b0bfa064401c8b6508f64c322bac095171e002418c8b348a7b16341b640958012013c181812d0a7a0b4c3fb91f909ce03fc1d38575012a00e22bac3a709960b4c3fb91f9026203043ff882923ea0bbc0e185cb0e2652b41b6857506e2465427283bd0d4e0fec2058dc519a6001c14b80a3003115d617784cb0b961c4c6978e0b081e0ef40be847b1b92104c00181490c2115861b883bc8a7b0c0c29e855f807215260ff83a7012b134c025d5a90096025436a84708a7b172c38984cb05de0b4c3fb87ff23f220a4a56836d167a2ddc5bd82c7034e145458b452b88ee1722291c29d2762532423687450cde4d5498a45018c0a10da255c5fd007112a637d83a70982134c0ff95a90952012c213852a85af04fc16b812889470aecae8447fa06200e2235cc1d010a342a008c0111bf2378c0a28d648023557c3a38de50022359a1ced2ef0739043608691dc88d3230c3cd885b06e21382208d30d06261fdc8fc91f50a96139c8ca84d308b602c21fbc5b511620f0401f428f8dee11ec14743e788f62022093c49d024d0446163811102410d0e1a183e087970bb424443c1a3f247d41b8c41125f50c36a498d5e855b0afc132424185720fda00cc2c70f820c141268018844f2c2c2028c62841b2d543298b44832b100c06d4193964a2cd459882571665063662195e31951051e58b812b981e330c2f18cd480a7090404740098496002408584c700ee014c17d812b095612c42578129032a029c5fd9175044e051c0c9831716aa05e42a4840f1b6504ae186820d031a014c00491cd0496042c23b80770592131c09582ef05a60dcc0e187f716ee47e415694ad167904ae23b847b08a62d3494c94eb092a1e6c31a812a841b063412582fb00a600240858077061a473410643179b6e3dac6a8420d88ee131c229820d29d61e6c8fc91ff0fee0b4c94c816d01ba407a186c18d04960bec029800900ee042c26381dd03b21384084885b10ca47fc40082d316aa2cdc06e821e831b06341258009021611dc029845300ee473427f8c6b06722c020c6c30d0496002403b810b03b203fc18b818c861b092c004810b061a11dc229807706e20f048ba84fd06722c2c7b58af88783140427f95511601)) (q (ReplayFast.packedGroup 6 0x1382042c4c109ae0a7423686010e8a5324215873680fb01f42fe800f004601f4055810109aa00ac37e84c1074e0a74213808510de104c0eb8547016e023a042d50109960214129812682032d4c5aa84cb09ea0d045a440ab804602ac03ec02b0046003c01c84c706da011c03e83b3010a135c08081279b120f946c54101874e5274108841302010216a8085131b3d01f65a98b55169a135c1e784f507f62d24a4e82110f2a1c9a015c02b241a008a015c85b23fe21648fc8023001e01f40158127275e15540428558824f01f401180ab83fe086203ec85923f2008c0078039098e00ac02394e3295a01f41f285552982353a040d5010e1219f46cf407d996653046a84047825a008a015c85b23fe008c0078b53010a04b45aa4023801e00240118c1d008e22c403e803900563134874808080571c4c01540818bfa311203ec04710b200ac007802315f60db41d98c4503223102023c02b001e008c62784cb02b100ceaaa93748057003c0118c4f15f6132c625840f2b423024015816909ca011c2e584fe8057008c0078afb189e312cad08c090012307442c885b23fe00ac2fe8047188a43a4626402b8046003c57d8c4f18965684604872509f9008e01585fd0056002400784cb004600cc04080ab2a02138c1fd840b09be09ec6c18d8b19fe0714874402b8012003c2658023006602040558039076600ac0c88d8b096201f2015c02b007101f60c881270982138c27083fb08160f046c583a71162087c33a844d093a01f41f741279b6e3634258840b09c500ae0078023001200cc04080ab06da132c26095011b4605b46d084e309c20b1c1d384150816360c14b9285078222c410f86750a8200ac3539451195500ae2c282c70a82017c305949f005502ae42c80ab024d050e2c785f30f86221a093c85b23fe21648fc8033099613046868db729c612c4874901f196a368c33a844d08a203a4017c423069200bc20a8436815747d49ba85e723f2068a040c713004500ce2658b570e262d542588033116222ec8ff91f923ea20a427184e107f60dc419f803880672d542588b2505e60ec4299901f032219d45a49031051e00e2011c023001e132c0048033010202ac6848db31b6a12c427183fb0816362409380390bfa0cfc2bb8d9e824f0e9c007836d097e367a080c69724560fba055c0810066008c00784cb081e0f9427284e31b6e5404ad08cb3074e17f401c847b1b16104c2f88297293a084421b8697245502060198023001e132c004885910b647e43ec91ff29c6155c0408d09145236cc1df82f3096243a41fd840b1b3e0b846c44081a3ea4dd4a3a854f001e47e4a0080c501864beca7183b1001211ac1f285e905e628c465987251aa2062c11b810128b61aac2fe84d301fa0984a808da1083a03cc27b40338046003c2658009009e0c0c2e580330102367c1b6855e8103172c20784e509c612b46818da32b4232ac023803908f6360c209800302922f1a019c5cb0046003c265885923f2538c0198cb11b3e36d439284ad1a9e050c0238038806721648fa91f90046003c019803903fe0734265885923f2538c65a80478cce12a2019c023001e132c42c91f929c647d442d94ad00661bdc97d947506e2040c354845d08be049c02382f306f1011e42c91f929c6049c8fa93750bd251d42a79401018a030c37b840f10ba172c004804f001e03f400180470e4a08bc85c4047876235242568413105a35141d284f1015603cc1958081008d049e0078009058a1c94676403390b247e4a718cb5295a354c18282c70b96368c23b84ad081e0a2c09880ff018219ac05180330d2202240d481eb005602ec00c403390be1d9c019404b849a053a019c2c72776081c0bd85d30b8200ac3764023801e132c5ab802300122c941798b5316aa0f3c04285ad07f622c401f847523f247d41b880388047003c18185cb169a0e9c011885906da00e426981ff0095008e0078b5716a6172c5a684ad23ea14649c185e7162206a43928b37028612a401c400f82b6049c0078023098200241f593130996070c0e0819303220514134803318560b5c61e419383820024007815b07d64c4c09384cb0386008c0cf87f723f204c401980c1096205f40e88c1482b7064c093800f0046130400485cb2626132c0e1815b032209a461582210fee0c4415f824684d3132c25894632916138c33a83fb0816113407485011815091e00785cb00462e620adc023001e064c2e584cb033e1fdc3fc91f923ea47fc11084b10a36522c0ad83710cea11fa110c00f024e064c2e580092626132c0e182ab0955064e0c981268383003c2e581c0824f049c01182211616132c00783eb161212c428d84e3048e064457e93b108f600e2123c3fb1612132c5839519081204c457e84d704220304a4e94db0d690886011800f0442172c58442218046049c265800f0a36095c583819115fa11ec255400f8046003c11084c10a46132c004812d262614ec134817d18d24f8c63e42218046003c123800904424c4ca8884cb0a7613840049313038604c406083130fee1fe48fa91ff04e60a6c37a813b052a065c8748c6c852b002461182c506da0a5214dcc81182e0dc414ac62d007109ce2658009262614ec0be81c302b631f41348979032d0886011800f048e132c0048713044247e43fb831305da30a4611840f0b3d) (q (ReplayFast.packedGroup 6 0x29c193805916a636d40ce8f6b012a216202cc40302465192005c00d002e019c257800b169a368c19e852d033a0b1c655851510b1002e1b6885923f252b442f878710b620943e38477001a019c1168009009e12bc04a85af08060b6c1e383c9065e0e841d1807d0882016494790a70bd64bec3548103020e002c88491010e1e441202ccb571a1a28e400d80f107d2038402c84f8812b47e40068b531a9e36d4392855480fb0db442d883108ee107c2578445065e0cb4223885923f252b4412840307920e841d19051026e01f46a98d0d058e0964832407da51e429c2f592fb0d52120c081810709e101d603a8daa80cf0034007807d00ce351caa3800d001e01f40338d47058e132c5a58d9707ca3654a0d80091a020bcc6c8853d1b1e0514068828f1b02105c04a80ff03a6049c52380c10f5a2f12093d3c708b6439a04ac4cb025e4c6c3cd86a723fe083c904406789962d2c6cb83e51b2a1bd4a0d8a0d0012340404a8039276203440b58ca9077e019c1fd847511620b6204ac237295a3dac3cd8d992992063203ec00d001e2d2c03e8d47058e049c9288095022a154436583231b32127c18d929729fe43ca093c3030986003400784cb0cba1a4c94d81eb063611342288539014e203c24e85df0182059a04ac00d001e36445a592511b1e13a41b681dd10b232a49ea80111b3101f6006800f00fa00e41fa800f001a01f401c9251002e366404a810180520c8c08d95a8812b2d2c265831b066901f6a568f6b23f2366442c805106da363a015c2f30292128a006c4cb001a003c004802b262601f42578095020200e4096812709c61014aa38af8825b12bc26582b908ae48443fb87ff01fe47e4414813105d6138a080c00d001200ac989800f00fa025408084af09960904093836d09c613842028af916020514113812b87821662093c00900564c4c24441018996049a04ac00926260ebc57b407d80124c4c2658aff1842259c6308339096230340be8c5f2992065c631402b899602541768101007200ac03e809505da132c0068127891212bc095410180fa12bc265800d02021974093812ba8ca138c2028b06824f0f2c04a4101812a0bb403e800d02020ebc5804101812a0bb403e84af089d01f6080803907ea040401c800f001a2bfc04a82ed0996316403e84ad02fa317a080c00d001e132c04a82ed15fe070c60693d518c60904619859900230b1c392801104d90256265800d001e00246108af7095e101429684e3058a21649ea91f923ea30b4273919501fe1a9c04a8471007102562658009001e003461084af15ee1014271885923f2139c29682c527aa30b48fa810906e2306c1e8872500230604014400d801a132c25784db0021008e26483cc801b004400682d30fee47e427380ff0c3d0036011800f1fea0044265845305de02546f18b6706e6070c0068de102560a1c6f240958012003c00880230202049c3618094824f003c00880230632132c13c8df88203132c22982ef1a462ca493281c3001a348416282871a49025616987f723f211e2011c01107ea003c00882ef00fa008c045c5910e820a1203ec4cb005700a419182b70b9a4842011c4cb0046171413c8df680470bbc16987f700460e041524023899605f494f869f16e1004601c80110402132c011802b00a20bbc004807d028a0dfc042c2b1166501f610084af05de08e41bf8b8a802300e4265802300560144177800f00220c4c3fb91f9295a01f40a28c9903862cea03ec2ef06261fe48ff84cb0012191c0e181af16522dbc1dd81c88023008c0158051085a1c6c007800900fa1d140139431093a1a9c97886750a4a348c11d801080fb01f425892651a424a842d294c10c9501f6a608d230b4a3592028c3030c5500ae011802b007212bc17784cb001e005c028852b028e070ca51820c80a30144a6484af05de08e4a518e0880a312bc295404796ee070c669402b804600e40078009002e3fd4015852b1bc61bd49328de10e8a011c661829f0619011e3a2932528620f746af402b9a460d3468e4023899600e416987f723f204c406087ff105247d401580230012003c2658039008e0b4c3fb91f90262030427380ff05de0ebc6928085058e074c523822502920afc132808b090a4362023c0230072132c177800f05a60ebc3fb87ff23f247d4414813106da03046f2802b878217dc9ba4023807200ac0238051001e53140114051801e073c5b8404785de003c181865d0d264a6c0f584510b3a029c29c80512b06177c05f92f50b26011c7b5807d095e08e458e8b43060a08cc9eb407d962a189c59d404785de2dc403e8b8c805700e426582ef001e00ac04a8101008e160a080cb7b069a2e3a04acb6f069a2d9a015c2ef001e54540158239012a3dac2278b3d16ee03ae1638747005215ec85f409585de113c5bd402baa2a00aa042cd670482349203ec4af0471011e1fb885280470bbc1698023261900ae14984e106da3794169802387821fda007c02300fa00e49d8807d007200ac0078047189a2bec0118c4b08e64ebc604407d8056003c0238c4d09622bec0048c1d004614f4622807d03220514620839b185d01f6007802b008e31342588afb0046312c07584730d8a4d94604402b804601f40a5802300fa0254015800f007202140c880ab076650cc3d540ab898e2d545a484b108f6) (ReplayFast.packedGroup 6 0x10fc5bc413580ee0024a068005058a01dc00485cf098e011c07c8135096205e409b885923f20daca354135800a0b1403b8009008e1f445aa81df1b2d03e6acb804680ef01dc0058603008d020617f815d244101de0058077008e00141628081026a483407c4135808e001403b8b3309620bc402840f983be0ce469140818016011c0028b2502d20edc2b840778396011e03b8009008e1bf41ca90fb001206ec184924326ca184c0fc82c90d821b54a7a827703c6096a03bc00b0b9e00140408b31008e001403b80811a7e12c4a608cf9021252cc1cb94428103002c2e794b30102131c00280f909620bc43a5817d165103e62638077008e0014691946510b247e4a6094ad19f5020600280771a1612c42658d09008e2c94207851f09c6307442c85cf23f252b4a608cec80ef011c0aa800a808f001416280470996002c2e7827d00ee020419c81c306d603240ef82cd0f3e47e43e987f710b207f41b6816f09b2503405ecde31aca514c1124081801601dca06807705f209f42e78047298a02f45b68b8b0dea132c040927504de20243fb8801076a47e42498455025d02f6a62808108062dbca8c8525295a19d44848b3a8103132c21984e310b247e4a56812f0b362d1203bc27d008e001416280770672077ca598d2280ef2cc459985a904de10cc14c8b2880cb029ca6c4047802e002c0b4804702ce114c00282c500ca12540ee8d0908f619b40a34065808e0014005940d1649011e00280170016059c26382c52836064c24a8b2516962d54a32885923f2011ca568477166e45d45a6404785fe173c00282c508e652b49e3812f164a2cdc06080ff060e0b0c0328fda800b002c02384b100ee001417680518b9e131c04082a8808f002c03b804700a2001430185cf098e1d14176824b048202f40e182a2817b051404240778016011ca598077096201b401c84c7000a0bb412080bd067205f400394c10ac6475205ec00501f20f5405e800681f32cec05ec1251006049a03bc06d0072011ca598051098e0014176824100ee070c05e817d075e15a4a608d64817b02f40034077898e2e2ca628076808f05ac00282ed008e00e4263800b002e4cf41548ff501030fec94f4047801600e4a5984c7000a0bb400b8ff5010214f412080f91ad6530402340f985da05f41ea8b668103005c7fa84c7000a0bb41258081298202140be8241000d02067fa84c700ee2e2c0e18ce680ef05f43128b6e800b05ac01c8081031612f4028824b001652cc17f81690252001403b8192800b1d141549441262a511420b94330d76001423d813501f241d434b81e123c6097c884419396a632c418d85708317132c04080510496002ca5981690326062c03bd36524860e54a6086d500ee4bc20c5c18b07aa1254654419396aa0f545a54081802e05b4040418d96aa14f45a64081801654042658081026f05ac01c836d09c62d342028d8e8103135c0b584cb2a02092c42c885b23f247fc16c8533080a020401382a9082e15c409b4081899654040c694c121a20bd41ea8080831b1554ac2818b892a32ca0b8c675056a0f1a0b6d4b3001505ae036800a82d352cca0d41678b9e002a032c23f09ae4e1c0328167037d056e2ce82ef291d054e25784ad1a39053e11488be82970bb40d341479b3e11dc6d3412589ae049209bcca719660e44655412d82e208dc15d824e824b0b1c36286610c0e1834092904309f5049e2588586824716ac15c926880fb15fc03e411d88ee0f62085c4b7061d00d6259803481e312cc1ab402b8b0200aa000c00103b503b61628c8c81a3071c00540958496042a03bc0ed0491019e125807680870b8c10e402b8c6614ba008d1f9280206e43f5400f8b5e02bc00d400d88360fca005c00d001e00240058c43183a12bc2658afb080a14b42718c0910b2216c8ff8011189a0bd487487090c3a311433a92f128ae12740139115189d0046006800b0996003c62184af15f61014271885923f214b460493d5189e4a3c97d80110d4e03fc23883ec80170034033800b10a622c48fa802b012a100c1fe840516a62d242658042812b132c0d5402b90a622ec41488b123ea47e417b84af0072132c2f1874b09c22d4c1b894ad16ae565c59b400b8016019c257800d00122d54265840509c6216c42f87c70f0e2f340578d0b0c6205246c580e5003601ec0158585082e0e740014043a762085c5ab402b8b6a1862005c067095e00340078009001600e41fa84a700861d1c99780292b160c8c265859d0af6086c33a82c703d6029c03e809507fa054c2718d03178e352442d87d9005502565a48d451b1a33fc5e1802b0aba067203ec6c70239010e004800d00ce002c01c801709960c0c26184af00861014271885910b61f6403e859d0b5e1c646848db5012a19d4179823704e2516cac8407d801a005c2658067095e002c01c822d0012010c20284e310b620943e3885923ea47e41e4839f00fa5004a7f937480fb343400d8bce808712bc5a98b5708060b92005c067095e0034263800b0cba08b40218b4d080a14b42718cab10b24f546d180110679010eac58675005215ec2a2932f0b3a1d1c2638009009e12bc1b68477083e054c42c885b10ca47e44188801088e3d1c88491db06de010c8e991930c920b1c08f81a105f9002e263830300ce003400b800b0d264a6c0f584510b3a)))) (q (q (ReplayFast.packedGroup 6 0x86125800900160bfc0b3819b0986027ca59804700a2194c033869329b2053494d8451016a4bc42e1942f03ce4a1c2128423004210840478345030604442b28ae480cf059c00580092966011ca8a865300c22cec0ca800680c3130c0dd82ff060a09142828579068a02240bf80d30331014600580092966130c0cd816716962d4c2578f6b08064a3c59b86a7048a0b1c3e08344808f00145ab848116e20bb425791d4805b08a40164041899210d200ec4cb08d1002602380410012185c00e82c5097a132c005816d0b9e0bfc2b48129016a01440308f6b00ce00fc0ce84e3193204340ae8111011e32da01fc2f50dee132c42c885b23ea0f0409d91ff0e461c8401f87090d5e1aa42c5867b0a0d019e0b68569058a332c659840501b50186002816d058a33ac65a8ccd05ea0eba028c00b05fe12f409480b50b9e132c0028b211ed62c3c163810d02ba04440478071162609b423d8096803b059c0058041008e0024a5982ff09965364053801d06d6077c06480510f3e47e48738f6b0fa621641d9806103861e240da82cd05da22140fe406185fe536405a8d4700c2360200ed4c5003a3dac029806705da0bc404acb4522ea2cca029cf6b05fe536405a8b37058e04340ae8111011e01c4055826d10b1007617f94d9016a114c0028b8f16ae025459a80f50bba0074029835c812b0bfca6c80b5000a049c2d280a5168e0186086815d011e0442028c1df000a37e419c8d9880830024023805100824cf4005404182d6010404a8617058a3fd4030809b198626646558cd5080a518c31b948b21e64a3c2d885a10cf2153c283409b858a019423b853d007a32ca04ac16b00823fd4265836b03be07748fc84770fee21646f19275026d01867fa800500c20b14675853d19ad018600281df09d60772028c00b008e002499e805102d6010425c8061169a2de4178806782564c32030c00b05fe05ac0208f6b0dee12e4265836d083e11dc42d882d278e076488c90a7106247fc04d858f00c2040c35786a900ce02f44048b6f122e02545a240bd96962cdc475809588ca2422033c4b90a66202498682ed166501460b58041097200145bd8b8f001614f41b6847705fe2cd442d81d923fe04245a389090b8e2d5a023c00900771ddc0054009899600ec0048067012a0144023836b03be47e43d08859118e0db40598f6b017a529c26581df06d61e8446391f910b20db40598f6b017a0024002848b1c120ce414640bd80120be40028d6328f60d62059c009000a37dca538e0a808f014401d8067012a002402380b3294e2dda059c00500120db442c886523ea2004245853f24ea2d4a023c095000a2e347b58b43047e0b0c488806700120be45b684af01ea2ddc1b68477083e216c4329119214e4f1c0ec883110021aa435785ef019a032c081815f008e110c93a867503ca2e2a028c03b00ce02ccad0847302da0142059c067012a002405e80b31ed613bca53800905f251ec59d40b3817a025400484cb000a02cc5c794a7000a2dc43a582f1008d02ce0048005016611645a38b710902042406c40bd812a019c26580bd09de4ab4463882906da2d9c0678b7904ae2d3205ec095000a2dec1b68865100202f40678b8f24ea2d5a067c48b001102f6002809508ee132c5b880bd171e042c02340bd800a0254256847703b204245a382c300120be426190470f0a4fb2032c6f7099612b423b841f22324f1c853882d0d5e030c0a1403b82da132c0b5803b00ca0b140de80bd0dea1c0c25882f50082138c42c885b23fe1c24385867b0cf2033c94790f307820de42a7858b0752126c1ea8520819f0b140028ccd07aa33a205ec16b017a033c6628ccb1ed63264005830119920b142658ca905da10d48fe876901821a4c0a6929b021a4bc4228945700ae493c1c68110819f05ac01c819d10b247e497d81bd095e4a5c879928f0a9e1a9c354845d033a21641e080c3018a0b1401e80cf196500f625784cb0079033e0688f6b033a21648fc92fb01fe325406782c70d261bb422888af03a5033e25784cb033a21641e086f7105a0e848fc92fb0206216c41882c5131232ac0af8445023a03cc12a825d002102f60028ccd19d212bc16284cb000a10d465a406582d600141b581df01921e6c3d091ff118e019438184b108e601042b88df71a4229dc873937505ea034435486af0bde1c24385867b07720582032c36b0f42231c8fc88590192077c265800500a256848738df51bd21a9c359836d0766002c6b183591b7e0c04163941d0d2612ec821821480a30dac3cf87870192077c0028df91bee1254207800b054a038418080648077132c01d8051058a2c741ea8b1480ef00145b88b3507aa2e3201dc16b0162132c00280511642237c58f8b1d162a06f437b800b060251942579297251e43cc42c885b0d521abc2f491f9078220c497d81070206117441683a3019e1df4233849b0b4e0cc402c80a700761114a6c8b1680a3011c265800500a22dc4594814b16d901460b580b1099612bc02884ef16620bb498683c10fee15f45784051800a2cd42408516808f00145ab8b53169613bc5884005808e532403b8009281a04d400282f1096201dc0048051008d001600282c5026a051c07c80770012173c02381df06d647e43fb885906da1f4405e414780ee00242e7804701f21f440bc94c5168a) (q (ReplayFast.packedGroup 6 0x24125803517121bdc3bb804f160a00ec5a081090d660ae41c2403b800a2c14163822b055a2bba01ac7430606130c00285a500de2d02008c0050022338c004801105da0014010d561170d00460048021000a0bb458d84cf062616948fe87f70ff21ff464f80c5018647e48fa87870ece04bc081803b19ca0b1c1e087210d4e1abc354845d045a00146708ce523ea2c6c05493750bd20bb401a94b30022331c6688407030e014a01ac005133e092c117804f182603f485e4011800a1bdc418899f038e52cc66384070966057c0728491088a00d412a80108077001426e8b1a804300240108005099a0bb40e181a717090086004800505da133c0e18021005b16945a0402185da133c0e180050606130c5c4874100dd00763318c388013002400e802080471f1c165401d800a36bc5a88caf28aa1e8446387130039008600280091b5e364c5a88caf28aa130c3cd87a10f8e231c00e874727720da42ce8c4905e6523a00ec005270636b2006c00501522d42005c0051b2636b4657840703d100260028daf002e36c2003c2e90005001600594b302ce008400384af095a12c40028f6b0012357c6b2865d02ce00147b58007095e351c2588d650016192c00e83132ac60bb467840098042001400384b1095e002400581bb05fe0c14282800d004608a4016918123ee1fdc0c095ef00ba348c94d81528047001c002800b001212c4257816700ce37d4207801d2bde01a4691401d8fee1ffc1e08892801b00240058021000e05a492885d500c1001600384af0016059c004800506420a942ea8d99001a359ca5691f90fee558c22b8d24801b0184005400782ce131c004800b03760bfc06881f5000a008c37b8f6b003a20c4003861704520034020803b007e43cc947929709c600f42f3854f0d5203040618859044647e41e082dd25f6040c22e87f10b1e050c2f98881047a1d8c3f582f119f627f41648851093609d4167832d06a100fe01d8041001a001c30b8167004600748ff8f6b001600240fa83fb080a01946b286051abe563c25e814d086e485201ec1671ed6131c00481f509c6216401f83c1007a359201dc03b000d0106006800b0012001c114861702ce008c00e88311ed61bdc26381bb03ea00143bb89e31a8e0c5c202819d252e4a3c8798859007e031406186af0d5247e41e0918119da4bec16e82c90206117442890910fe20cf433a858f07ad00360058009008e001e0b38023003a20947b584c7001601b40028059001a001c207825700824a3c879929709c61a9c35786a90bd20314061885923f20f0497d84c502060adc03a874913fa359467d85dd059e057caa0811c80eb059c26384e310be1d9c005956319e226cc03b8cf3015a1a4c029c17b0dd9003602c802300160024029800d00d20e5a006c009060a059c263800b21e64a3c94b84e30bce1a9c060885910ca47e440092fb062a03fc15b800c80a7008c02c800902ce131c0fa843500a6036c20280651bc1019e033800880b3059c011801d104a3dac263800500ea001c207928f09c64a5c87986a70d5e1aa44f18d4710b2031406185e923f20f0497d810300b21d2418b83d50b5633b419282c92a8101660b384c700160bfc0028077067a5364349929b014e11442ce832700b101de0af822d02e2047203ac02302ce131c004800b060a0c6c2719297251e43cc42c80c10d4e179c8fc92fb01fe0b1c006c35b001a09342a640238012002c0b38005004601d403b8047010a52b408491f928861fdc202945317d102160028d7f1ace0bc41d7404785fe011a03bc03b00eb008c0b384c7010a022403a8077011e04240ec944308ee103c20280b2811f00146bf8d670bf235f2044c0850046002400582ff000a022404790fb058604f2047cd411a4a530c6a14089800a0cea042c02302ce002c004806700ea558c03bc005072e1a0c67e4075898e00141768435048235f2033c4c30016014604f80608047002c17f800900460144023c35b0c0a011a028c167000a36646a984050d05011e11481bb060a14140a78181040a01740f740238046059c263800b05fe001418d8d991b6a36dc27185ab07aa216442d8d0d23f247fca5692c501ba354a011c00b0eee059c0058009000a008c2ea831b00c21a0c6a940238986002c0368009000a027c03080748043011c004800b02ce0084028802303760bfc03680051ed6019c0b694d9029a0254a62825700a6001c591822905921a6c1ae80f52a4a482416e82430d9a03ea033c167008e3dac004800b0042014401184b900ee01a45a28067167901de25c8b331656019e178844e80a32c940348f6b166d011e0118009001600840b384c70376001459a8b8f16ae503403484b105e22dc45a3874b295a04245c687a103b2510c11488c708ee0fec2b585b90a0251e2011c009001600840b380050986027cab18b351ed6018459140218012059c02882ed098e00841258047004605b4a628053010a1bdc0fa801d06f2065a029c00b05fe536405a814d02da12f400481bb060a043400c83450d4e0444947902b011a08a440140238972059c17686f7001207d400e8379032e059c25c82ed16f22bcc23b82bf0045014602380210016059c029818c808f00841258167098e002400581bb000a2e3c17a853d16f612f40b68b5700ee09041148b47060a04341a2902b0221) (ReplayFast.packedGroup 6 0x5e0028c5d18ce12dc9ca400d800a0024003800f0e06003400b8005058e00243818b8529662c1400c86750cfa2dd4a4e845121ee2d7c1a4849d084619943a480870cc100662d692c7056622f2006c0050012001c0078703001a005ea608502801b00145c28b6b0d5a22f4400857d15dd001e002800d0012003c00b8c49000e00646c980051a9a08dc92a8db1000a3fc40634019800a353400c86750cfa3674978849d004e19646d84019800a353499b88b123ea53248588db0801b0014003801718922d440078009001a364c00c86750cfa367407492f1005e114200cc0050012003c5a880171892001c0068d93264a36c4266801902b222c200cc005002e3124003800f16a200346c98bc90292114c95c90e90b3a3674394810d032210540bb80bb027e024c088400d801a22e4429400d800a02bc2da87c900362f22003c005002e31245a8800f05ea1c0c37a80090a0636b400685ad0032353411b804b00a222c487492b91b3a19d4a4e92f108a2361c24e842325de0d242068087251a1b7403191e507a6001a028c30923f21faca7081ad0182184c26b83330445012e0028c491b5a1c0c2818d930bc202bc9ad840724020eac45c8567064e1f249b2860b00b61b541fc8062803300145a8800f0e06140ca608008802f00140078009002e180c6d8804b00323532025c009001e011c00bc00500122d4417a87030a0636b4a6080172966364a00bc0051a9a196c9ad400f800a002400b871b001e012c5c3850300a2194c6bb4051800a1334163804718f22ff415f95ef0fee47e409880c100a20524029c2c70782433a028c00525de291c855930f08a2035c702404b801e005c0288059009e014c02e8713265e1674002804b187235845de80af0ca90176002805305da133412089f3187235d416991fd0fee031406191f923ea4beca3a937502061a9c35786a90bd203f41198cba80b702bc2d781d480b30014004819b002e003c0288053015252cc17684cd048235d46b0840706261fdc3fe91f923ea0f043c3876725f651d422f8ff1177a461c37181eb040e029c2ce81e701ca0a0c3144053800a194c5a04051802e003c1768009058e014407585150b31014601d80088097001400ccff107c5003e002800f1a9a3dac00b400f800a36bc00b80090076013c0758009000a00ec6248b511b5a02a416383050a2a1f141198bc90292003c6c9801921ce404435380d30095006606080a3045a052400d8fd70b3a02ec10386d50031005e0028009002e014470f800505da133ca6082411aed0146002800927aa0bb42678051048235e2028c00527aa2e2401d8c7b009e0144389932f1be61674057865517fd014600293d5007631ec1638bff04660ab201dc4c300a1005e0028daf27aa36c2004c0050012005c01d402d830a1c2200bc005001200b400b809d000a0024016801700822d040028b51000a0bc4a5691f90fee14d45774041800a00fc01a80e3168200ce7b58b88802f00145978cf71a0e042426780c902661e849a58005165e032469d80171a7a1bdc019827f0eee309a00bc005002e34ea016c005001200b417d91751212069433a803f013a00145a880e716e900fe0028208805b00145978d0729d647e43fb9275000a2cbc68394eb0f361f1c69d802d1a7a00cc3898777265e347c0ad8c2680670014a81402d800a34ec6838741005a00ca01dc0ed013a2c6a01ac005013900ce0028c27165e0bbcab0402d800a2cbc69d81cb0151008e8748b748017001417a8b8516d62d0425b81228013001401a802d0046002c004803b19ca00fc609927529461fdc66391f923ea00cca5b403f800a267ca59850b198d00ee00281450b4a327a01ac005005a008c00584cf00120bd43818b1b19c2140ca6182410626331c64f87fd29660c1c36281250ece135c609873f197a16b42f3850c805b008c0058009099e0bd401a81c3000a00b45c484cf0b4a2d0401d8b0529460b4c0db8b6a8077001408682c705fe5364577815d0afa04443fb807104d900b60028145005900d600284cf05ea070c5c28035034e2e2201ac4d7000a0bd426781c3170a1bd42d2927516821fdc3fc82c7060e1b1433087cd23fe179c35682d116d6578ca598b0480470014004800b00464f8c66840238016008c267800905ea070a011c00500160024010d3e316e90076002801c8017002c0048005195e2d44064803b1b620084624803f1a9a0b1c0d782f50dea53ac327879b1b2647fc2608023286e167402f846120a6367416a94d880471bd40538035004608ac82e403f85ea1bd408482370d6653849a9879b0f3e1e743df87d30fc207dca684021800a0bfc01d8db1195e0324a75879f0f0e00846ce94b329b200140538d930872037c200807b1efe361a01dc005195e03240108d9d028a3534002812d179100860028021195d00d60d782f50dea1f1c02d400b800a32bc00284cf0022002438180c9006a36b4281800b189206bc2d682910f361f3c26b94e10075002e17f94b329b2029c005403d800a0bd438186f51b5a140c6ce8c4921d206bc2d68291116242b43e784d7007710c46a64035801200440028d9d0043084c8744011800a2d42004c005006a0084008800919c61c4c9978777198e167460980af0caa2e8201ac00516360086002800905da0084004803505da558201ac0050022))) (q (ReplayFast.packedGroup 6 0x36bc6c9867d266e22c445c87c9089232bc9d784170cae36c200cc00500121614aa384171efe48a41c9811f023205941aa8539009a53e483e8ff10c764ca49c280188027309c63c90e918cd002600285e102e6140c00286c300624ebc238822f023245548b381571f21000e002800700720004253801b00062dd4080800516be2dac1948b0508362e141ff85af235a46a48d2870f03f5000e003803902020014253801b0002013c20d80090006361a004c001000e00e4253801b08360024009804903d602fc97a80a109a60fc2009c005000e00e404583130ff220943fb91f90836129c00e8013078a375200ec0050152022c3708025040e177c2ce938b0b2a4ed40609401026238746f98e071baa1234078401b8002001c01c801d0116006c00f8009004601ec08c804903d6029c97a83130ffa1e1c13380e48047001405483612a8e3fc41cc82330ace1b9c370855b1f0a44d489d9143006e4c8200fc0051892341c6d68db11b260bcc0578203080e16bc268880f195e223c06085e7022e560200dc005165e2d44176801a803b1d1c03e8028803700140458b8909420c4a00cc005184e31e407b8c66802706241ba80131f720dec8d74013870e0a02004c0052bed000e0028c4916a2341c5e48d93029210040014001800a001c01c82ff0012000400986c302721b2c011850301aa18e405c80b504d6134c83f806a80270024003803905fe01cc009810f0a11004e003803900e60072000c00500120bfc003803927d219bc00986c302721b2c011830b0a06035400081132b564bdc0f9825080030014003803900261b2c00481390d86008c28182ff0cde0c2c1c4933d01aa098c9f4861f00320d3c82d812101321b7436c95c10002150a00cc6a31efe4b542524015800a2cbc5a88021170d004e17f8007007200242b683628017001470d8df1080e18a2004c00505fe001c01c80090016005436580230a0603540098019037608a40194019800a004c004800b000e00e400a86cb00460bfc185818f0032046c08c810f02ba0e24a6c8129013212647f8802f00ae058c7b78bfd177a2ebc0a88bec8033004c003801b0071004e002800700720054004800b0d96008c28180d50d7a0bfc0898013037608a40f880190dba579200cc0050a063fbc0904013800e00e408980150026047c15080788027001400a82ff003e001c01c800b0d960c2c1c480990226004c00480230a060064a598ff10a3a0d3c01382df0c7a41f2013c005227a417489a90eb22750056002800b0012001c01c82ff004e551c0118503002a08a400e811b0232043c0ae808103da04142df86410c8a10f200ac0050012002c00380390032009caa380230a060bfc185802d02360464087815d0252126402b80151fe21ee417382ff29b2043c27993cb00020152017c005195e35345e480c9204100b60038039004e0076269801c804f001c8858038801700640048007007213543619547004e007408c810f296605749d893af083608c40028b2f16a2002c5c34027800e00e4361910a8033001400482ff000e00e401381bb005a0064365802f0046140c11480d5006718e404081ef017200cc08780ee806708a416e8042804752cc011402f800a1b2c35381bb0026044c046833700f205bc0178503045203540f7402f800a2cbc5a884ed1681008e002800700722cbc5a88b8717122d045b582ed26be12dc011911b2b1d00b60138007275e00e2013c00700720bfc013802d005e045408c810f06160574094849900ae00641c48099068d00be0038039005a006e35184970035006600380190071008e0028b2f00462e1a016c113011a15bc03c4027800e143c01c401d88de14c400dc4290689006688582ff262e4ecc1af4009800e050401c4007800a001c04e8008801f0b2412194ec80130014003800901222d040198005000e00240488b4102122d4400c8b05001e0f6ca648b8480330014003809d000a001ca598009001e0b240488b5116d62d0417884b7021200645c4802d0cea42445778235057a231200cc005000e00245a880911682003ca598b6b05e2180c5c2920f15dd003e007803f000d003e003800901221c0c020400d896a4992003c005000e0024006800f19ee3daca648d3c801f001407593251a7634f468384cf001e309c16994a30fee056468f400f800a27340fa84190a16347a006c005000e00240068cf71a0e00147b594ad1a7a47e49ea87f724ea34ea006c005000e341c5978009058e530469e850300760e3c6134007800a00240078007001a006400d80270832130417a8453099e090461c82d30fee1fe48fc91ff026243a40608d690c0a495420a81911af2405c6ab83c108964bbc1a5801d177a024c0418f76804f009c00282f5099e09046b094a31871009e002860305ea07d4267824113e635842858d788037001438180090a06006c26084cf053a184c9a580c10ba1006e00282f5099e09046ba94c31ac100660068007001e00145a082f507bd00360048007001a0064267801b05a61fdc8fc81310182149a00dc00508324c9463d81b72bdd00660048007001a003c0238005058e4c9400b84cf060a0bd437a801929460b4c5378df30fee345c8fc837d0d5e1aa409781b30362041c0818be3041603f415f8052803300140fa8c5d12e2142c63d4017800a005ca5193e31bbd) (q (ReplayFast.packedGroup 4 0x530c00b401b893e1bb401586ea800b00145a04019800a2e1200bc00516d500560028b7480270014582400b800a2bba004c005170d000e0028b888003001400380390006002c0008b510bfa00145c38021165d000600184c1000e00e400480050026002c6d78d070002000c0038039002a4ec49d78caf019200f200ac00509a636746d785031b62152c2b94013800613040038039001200040059313000e00e400a93b1275e0c4c3fc91ff002e00140094017800a0c4c3fc91ff002e006407684631a71006600290e919a2380c0ba842e802f001418987f70f9a338c0e180c9035e123c98282890bce0eb46bb4015800a002c2818003000e00e4000841526260064189400b8006001c01c83030a91000e0038039000612f4004d0310aa601fa001c003002a001400480030002002c6248d071b3a361c6d78d930cfa02bc2da93370fea5372005c0090006001c01c80010016005c3fb87f923fe4ec400d4017800a0b4c613801718f1006626987f70ff247e48fa91ff06a6006200dc3c50033001469e95871c3d002e0029313083617840b98503275e08bc189915f22ce1ff43b3800b22de0e0c62a8dd3294636f2005c0050152159c370928b001645cc8a683670a520ddc21d84b7218900260018001000e00e400a8005001200646248d071b3a) (ReplayFast.packedGroup 3 0x1006a000caa380068007001c0008003003e00240088045003200740008003008a006400f8009292a005425a80112966499400940038042004c001800d0032007c004801105e213440028001000e0b240079495002a4d7c32684b50e12005c33a84c121a65474a4380b704d6006c353800b057a4e72010c003001a006400f800900220bc426880050002001ca598017096e0b24007935f0e1219d4a8e800b057a48449ce80ff0d4e006a006c011001a007c00482f1000a52cc00b935b117a200429a800a801b004400f80090002001c0099495001a005200fd4bb0001001e00380b08033000401a8018803b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40057 : (runProg 6 (evenMask 217) (s40057,get4 s40057 0) p40057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h31 h60 h64 h74 h76 h78 h80 h84 h99 h103 h108 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s40057 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7022,(R u1 Z3 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4507,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2043,(R Z5413 u84 84),Z2043,Z2043⟩,⟨(R u103 Z2821 103),Z5842,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z154,Z3820,Z7310,Z154⟩,⟨Z1363,Z4615,Z1363,Z1363⟩,⟨(R (R Z2266 u12 12) u60 60),Z5508,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z2967 u60 60),(R Z6196 u74 74),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4024 u72 72),(R Z7547 u108 108),(R u15 Z524 15)⟩,⟨(R u93 Z1535 93),(R Z4806 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R Z5599 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6520,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z980,Z4366,Z7689,Z980⟩,⟨Z1834,(R Z4892 u72 72),Z1834,Z1834⟩,⟨(R u124 Z2665 124),(R Z5708 u96 96),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3392,Z6812,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,Z7096,(R u65 Z26 65)⟩,⟨Z1197,(R (R Z4533 u96 96) u112 112),Z1197,Z1197⟩,⟨(R u109 Z2110 109),Z5434,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2861 u64 64),Z5871,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3852,Z7390,(R u65 Z227 65)⟩,⟨Z1395,Z4672,Z1395,Z1395⟩,⟨(R u109 Z2320 109),Z5528,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2991,(R Z6268 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z4047 u72 72),(R (R Z7577 u24 24) u64 64),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4825 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z5621,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z6576 u99 99) u108 108),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z1005,(R Z4402 u112 112),(R Z7735 u99 99),Z1005⟩,⟨(R u45 Z1879 45),(R (R Z5335 u84 84) u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,(R Z5736 u96 96),Z2742,Z2742⟩,⟨Z3465,(R Z6838 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,Z7165,(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),Z4556,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R Z5454 u96 96),Z2156,Z2156⟩,⟨Z2878,Z6016,Z2878,Z2878⟩⟩,⟨⟨Z300,Z3881,(R Z7507 u24 24),Z300⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z4695 u112 112),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5550,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3030 124),Z6392,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4288 u84 84),(R Z7639 u24 24),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,(R (R Z4844 u72 72) u112 112),Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z5649,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u124 Z3291 124),(R Z6640 u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u93 Z1082 93),Z4434,(R Z7770 u99 99),(R u93 Z1082 93)⟩,⟨Z1943,(R Z5361 u84 84),Z1943,Z1943⟩,⟨Z2768,Z5760,Z2768,Z2768⟩,⟨Z3524,(R Z6866 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R (R Z7239 u74 74) u99 99),(R u1 Z99 1)⟩,⟨Z1328,Z4593,Z1328,Z1328⟩,⟨Z2210,Z5479,Z2210,Z2210⟩,⟨(R u49 Z2902 49),Z6092,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z3994 u72 72),(R Z7530 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1492 93),Z4731,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5577 u112 112),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 Z3089 124),(R Z6456 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z927,(R Z4326 u96 96),(R Z7665 u24 24),Z927⟩,⟨Z1818,(R Z4864 u72 72),Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z5675 u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3331,(R Z6700 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z1133,Z4468,(R (R Z7829 u64 64) u108 108),Z1133⟩,⟨Z1975,(R Z5384 u84 84),Z1975,Z1975⟩,⟨Z2784,Z5798,Z2784,Z2784⟩,⟨Z3575,Z6953,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,Z7054,(R u1 Z9 1)⟩,⟨Z1179,(R Z4515 u96 96),Z1179,Z1179⟩,⟨Z2047,(R Z5420 u96 96),Z2047,Z2047⟩,⟨Z2828,Z5848,Z2828,Z2828⟩⟩,⟨⟨(R Z165 u12 12),Z3825,Z7314,(R Z165 u12 12)⟩,⟨Z1374,Z4620,Z1374,Z1374⟩,⟨(R u45 Z2299 45),Z5514,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2973 124),(R Z6212 u74 74),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4028 u72 72),(R (R Z7551 u64 64) u108 108),(R u15 Z531 15)⟩,⟨(R u93 Z1594 93),(R Z4811 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),(R Z5604 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3181 u64 64),(R Z6535 u99 99),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4377 u96 96),(R Z7702 u99 99),(R Z984 u84 84)⟩,⟨Z1838,(R (R Z4897 u72 72) u112 112),Z1838,Z1838⟩,⟨Z2681,(R Z5713 u96 96),Z2681,Z2681⟩,⟨Z3397,(R (R Z6820 u24 24) u99 99),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R (R Z7109 u24 24) u99 99),(R u65 Z30 65)⟩,⟨Z1231,(R Z4537 u96 96),Z1231,Z1231⟩,⟨(R u109 Z2122 109),Z5439,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z5968,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z250,Z3857,(R Z7492 u99 99),Z250⟩,⟨Z1406,(R Z4676 u112 112),Z1406,Z1406⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5533 u96 96),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3011,Z6284,Z3011,Z3011⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R Z4262 u84 84),(R Z7597 u99 99),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1723,(R Z4829 u72 72),Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R Z5633 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3243,(R Z6592 u99 99),Z3243,Z3243⟩⟩,⟨⟨(R Z1012 u24 24),Z4413,Z7743,(R Z1012 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5343 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2747,(R Z5741 u96 96),Z2747,Z2747⟩,⟨Z3493,Z6842,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R Z7204 u74 74),(R u65 Z62 65)⟩,⟨Z1304,Z4566,Z1304,Z1304⟩,⟨(R Z2183 u108 108),(R (R Z5459 u96 96) u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2882,Z6032,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z308 15),Z3886,Z7512,(R u15 Z308 15)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z4704 u112 112),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u45 Z2385 45),Z5555,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3034 124),Z6408,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z894,(R (R Z4294 u84 84) u112 112),(R Z7644 u24 24),Z894⟩,⟨Z1755,(R (R Z4849 u72 72) u96 96),Z1755,Z1755⟩,⟨(R u49 Z2577 49),(R Z5656 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z6652 u64 64) u108 108),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z1101,Z4444,(R (R Z7779 u99 99) u108 108),Z1101⟩,⟨Z1948,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1948,Z1948⟩,⟨Z2772,Z5773,Z2772,Z2772⟩,⟨Z3531,(R Z6877 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,(R Z7249 u74 74),(R u1 Z103 1)⟩,⟨Z1342,Z4598,Z1342,Z1342⟩,⟨Z2231,Z5490,Z2231,Z2231⟩,⟨(R u113 Z2927 113),Z6115,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4003 u72 72),(R Z7534 u99 99),(R u1 Z420 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4790 u72 72) u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2490 49),Z5583,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6472 u24 24),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4343,(R (R Z7669 u24 24) u108 108),(R Z932 u84 84)⟩,⟨Z1822,(R Z4870 u72 72),Z1822,Z1822⟩,⟨Z2641,(R Z5688 u112 112),Z2641,Z2641⟩,⟨Z3337,(R Z6719 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z1138,Z4476,Z7846,Z1138⟩,⟨(R u103 Z2012 103),(R Z5389 u84 84),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2789,Z5803,Z2789,Z2789⟩,⟨Z3585,(R Z6971 u24 24),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7083 u24 24),(R u1 Z18 1)⟩,⟨Z1183,(R Z4519 u96 96),Z1183,Z1183⟩,⟨(R Z2053 u39 39),Z5425,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2832 103),(R Z5855 u112 112),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3830,(R Z7319 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1381 u31 31),(R Z4656 u112 112),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 Z2306 45),Z5519,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z2983 124),(R Z6228 u74 74),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4033 u72 72),(R Z7568 u24 24),(R u76 Z546 76)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z4815 u72 72) u96 96),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2517 113),Z5610,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3205,Z6548,Z3205,Z3205⟩⟩,⟨⟨Z991,Z4381,(R Z7715 u108 108),Z991⟩,⟨Z1863,(R Z5317 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2694 49),(R Z5719 u96 96),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3417,(R Z6824 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z7116 u24 24),Z35⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z4545 u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨Z2140,Z5444,Z2140,Z2140⟩,⟨Z2870,Z5988,Z2870,Z2870⟩⟩,⟨⟨Z266,Z3873,Z7496,Z266⟩,⟨Z1410,Z4686,Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R Z5538 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3017,(R Z6356 u24 24),Z3017,Z3017⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31),(R (R Z4270 u84 84) u96 96),(R Z7622 u64 64),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31)⟩,⟨Z1731,(R Z4834 u72 72),Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R Z5638 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3254,Z6608,Z3254,Z3254⟩⟩,⟨⟨(R u29 Z1050 29),Z4420,(R Z7749 u108 108),(R u29 Z1050 29)⟩,⟨Z1924,(R Z5348 u84 84),Z1924,Z1924⟩,⟨Z2751,(R (R Z5746 u96 96) u112 112),Z2751,Z2751⟩,⟨Z3500,(R Z6850 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R (R Z7208 u74 74) u108 108),(R u65 Z68 65)⟩,⟨Z1315,(R Z4572 u112 112),Z1315,Z1315⟩,⟨(R (R Z2188 u74 74) u108 108),Z5464,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2886,(R Z6056 u24 24),Z2886,Z2886⟩⟩,⟨⟨(R u103 Z342 103),(R Z3954 u112 112),Z7516,(R u103 Z342 103)⟩,⟨(R u29 Z1477 29),(R Z4708 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5567 u112 112),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3044,(R Z6424 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z898,(R Z4300 u84 84),(R (R Z7652 u24 24) u99 99),Z898⟩,⟨Z1761,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1761,Z1761⟩,⟨(R u49 Z2587 49),(R Z5661 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3320,Z6668,Z3320,Z3320⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4451 u112 112),(R (R Z7795 u64 64) u99 99),(R Z1116 u24 24)⟩,⟨Z1957,(R Z5373 u84 84),Z1957,Z1957⟩,⟨Z2776,(R Z5779 u112 112),Z2776,Z2776⟩,⟨Z3539,(R Z6903 u74 74),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R Z7269 u74 74),(R u65 Z117 65)⟩,⟨(R Z1354 u74 74),(R Z4602 u112 112),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5495,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u113 Z2939 113),(R Z6136 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z469,(R (R Z4008 u72 72) u96 96),(R Z7539 u108 108),Z469⟩,⟨(R u29 Z1504 29),(R (R Z4795 u72 72) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),Z5589,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6488 u24 24),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z941,(R Z4349 u112 112),(R (R Z7677 u24 24) u64 64),Z941⟩,⟨Z1826,(R Z4875 u72 72),Z1826,Z1826⟩,⟨(R Z2650 u60 60),Z5694,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3352,(R Z6794 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z1145,Z4490,Z1145,Z1145⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z5401 u84 84),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R Z2808 u39 39),(R Z5809 u112 112),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3595,(R (R Z6981 u24 24) u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,Z7087,(R u65 Z22 65)⟩,⟨Z1192,(R Z4529 u96 96),Z1192,Z1192⟩,⟨Z2068,Z5430,Z2068,Z2068⟩,⟨Z2841,Z5862,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z206 1),Z3845,(R Z7352 u64 64),(R u1 Z206 1)⟩,⟨(R Z1386 u31 31),Z4667,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 Z2315 109),Z5523,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2987 124),(R Z6248 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4042 u72 72),(R Z7572 u24 24),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4820 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z5615,Z2522,Z2522⟩,⟨Z3209,Z6564,Z3209,Z3209⟩⟩,⟨⟨Z998,Z4393,(R Z7729 u64 64),Z998⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5325 u84 84),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2720 113),(R Z5724 u96 96),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3460,(R Z6830 u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7125,(R u1 Z39 1)⟩,⟨(R u29 Z1260 29),(R Z4549 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2149,(R Z5449 u112 112),Z2149,Z2149⟩,⟨Z2874,(R Z6003 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z290 78),Z3877,(R (R Z7503 u24 24) u99 99),(R u78 Z290 78)⟩,⟨Z1414,Z4691,Z1414,Z1414⟩,⟨(R u109 Z2360 109),Z5544,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3024 u60 60),Z6371,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4277 u84 84),(R Z7635 u24 24),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R Z4839 u72 72),Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R Z5643 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3259,Z6624,Z3259,Z3259⟩⟩,⟨⟨Z1065,(R Z4427 u96 96),(R Z7762 u64 64),Z1065⟩,⟨Z1930,(R Z5356 u84 84),Z1930,Z1930⟩,⟨Z2759,Z5754,Z2759,Z2759⟩,⟨Z3510,Z6857,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R (R Z7215 u24 24) u74 74),(R u1 Z89 1)⟩,⟨Z1322,Z4584,Z1322,Z1322⟩,⟨Z2198,Z5474,Z2198,Z2198⟩,⟨Z2891,Z6072,Z2891,Z2891⟩⟩,⟨⟨Z357,(R Z3990 u72 72),(R Z7521 u64 64),Z357⟩,⟨(R u93 Z1486 93),Z4718,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2440,(R Z5572 u112 112),Z2440,Z2440⟩,⟨(R u124 Z3082 124),Z6440,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z906,(R Z4312 u84 84),(R (R (R Z7659 u24 24) u64 64) u99 99),Z906⟩,⟨(R Z1787 u39 39),(R Z4859 u72 72),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2591 49),Z5668,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3325,Z6684,Z3325,Z3325⟩⟩,⟨⟨(R Z1121 u24 24),Z4462,(R Z7816 u64 64),(R Z1121 u24 24)⟩,⟨Z1969,(R Z5378 u84 84),Z1969,Z1969⟩,⟨Z2780,Z5785,Z2780,Z2780⟩,⟨Z3564,Z6948,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3800,(R (R Z7289 u64 64) u74 74),(R Z139 u99 99)⟩,⟨(R Z1358 u74 74),Z4606,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2244,(R Z5501 u112 112),Z2244,Z2244⟩,⟨Z2953,(R Z6180 u74 74),Z2953,Z2953⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4015 u72 72),Z7543,(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1531 93),(R Z4801 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z5594,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6504,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z959,Z4353,(R (R Z7684 u24 24) u64 64),Z959⟩,⟨Z1830,(R Z4887 u72 72),Z1830,Z1830⟩,⟨(R Z2654 u60 60),(R Z5701 u112 112),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3380,Z6800,Z3380,Z3380⟩⟩,⟨⟨Z1164,(R Z4496 u112 112),Z1164,Z1164⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5406 u84 84),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2817,Z5816,Z2817,Z2817⟩,⟨Z3615,(R Z6991 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7029,(R u1 Z4 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4508,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2044,(R Z5417 u84 84),Z2044,Z2044⟩,⟨Z2822,(R Z5843 u112 112),Z2822,Z2822⟩⟩,⟨⟨Z160,Z3821,(R Z7311 u99 99),Z160⟩,⟨Z1368,Z4616,Z1368,Z1368⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5510 u96 96),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z2969 u60 60),(R (R Z6200 u74 74) u99 99),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4025 u72 72),(R Z7548 u108 108),(R u15 Z525 15)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z4807 u72 72),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2510 113),(R Z5601 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,Z6524,Z3158,Z3158⟩⟩,⟨⟨Z981,Z4368,(R Z7690 u108 108),Z981⟩,⟨Z1835,(R Z4893 u72 72),Z1835,Z1835⟩,⟨(R u124 Z2668 124),(R Z5710 u96 96),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3393,(R Z6817 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,Z7099,(R u65 Z27 65)⟩,⟨Z1198,(R (R Z4534 u96 96) u112 112),Z1198,Z1198⟩,⟨(R u109 Z2115 109),Z5436,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z5956,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R Z7489 u24 24),(R u65 Z232 65)⟩,⟨Z1401,(R Z4673 u112 112),Z1401,Z1401⟩,⟨(R u109 Z2322 109),Z5530,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2992,Z6272,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4048 u72 72),Z7582,(R u80 (R u78 Z711 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4826 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),Z5623,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6580 u99 99),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z1009,(R Z4403 u112 112),(R (R Z7740 u64 64) u99 99),Z1009⟩,⟨(R u45 Z1880 45),(R Z5338 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2743,(R Z5737 u96 96),Z2743,Z2743⟩,⟨Z3467,(R Z6839 u99 99),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R Z7174 u74 74),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),Z4561,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R Z5455 u96 96),Z2157,Z2157⟩,⟨Z2879,Z6020,Z2879,Z2879⟩⟩,⟨⟨(R u15 Z302 15),Z3882,(R Z7509 u24 24),(R u15 Z302 15)⟩,⟨(R u76 Z1442 76),(R Z4696 u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5552,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u124 Z3031 124),Z6396,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4289 u84 84),(R Z7640 u24 24),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,(R Z4845 u72 72),Z1751,Z1751⟩,⟨Z2574,Z5652,Z2574,Z2574⟩,⟨Z3292,(R Z6644 u108 108),Z3292,Z3292⟩⟩,⟨⟨(R u93 Z1083 93),Z4435,(R (R Z7775 u64 64) u99 99),(R u93 Z1083 93)⟩,⟨Z1945,(R (R Z5363 u84 84) u96 96),Z1945,Z1945⟩,⟨Z2769,Z5768,Z2769,Z2769⟩,⟨Z3525,(R Z6867 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R Z7240 u74 74),(R u1 Z100 1)⟩,⟨Z1329,Z4594,Z1329,Z1329⟩,⟨Z2211,Z5480,Z2211,Z2211⟩,⟨(R u49 Z2908 49),Z6096,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z3998 u72 72),(R Z7531 u99 99),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),Z4732,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5579 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u124 Z3091 124),(R (R Z6460 u24 24) u99 99),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z928,(R Z4328 u96 96),(R (R Z7666 u24 24) u64 64),Z928⟩,⟨Z1819,(R Z4866 u72 72),Z1819,Z1819⟩,⟨(R u113 Z2614 113),Z5676,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3332,Z6704,Z3332,Z3332⟩⟩,⟨⟨Z1134,(R Z4469 u96 96),(R (R Z7831 u64 64) u108 108),Z1134⟩,⟨(R u103 Z2006 103),(R (R Z5385 u84 84) u112 112),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2785,Z5800,Z2785,Z2785⟩,⟨Z3577,Z6954,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,Z7057,(R u1 Z11 1)⟩,⟨Z1180,(R Z4516 u96 96),Z1180,Z1180⟩,⟨Z2048,Z5421,Z2048,Z2048⟩,⟨(R u103 Z2829 103),Z5849,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z166 u12 12),Z3826,Z7315,(R Z166 u12 12)⟩,⟨Z1375,Z4651,Z1375,Z1375⟩,⟨(R u45 Z2302 45),Z5515,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z2975 124),(R Z6216 u74 74),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4030 u72 72) u112 112),Z7559,(R Z536 u12 12)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z4812 u72 72),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2514 113),(R Z5606 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3182 u64 64),(R Z6536 u99 99),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4378 u96 96),(R (R Z7704 u64 64) u99 99),(R Z985 u84 84)⟩,⟨Z1856,(R Z4899 u72 72),Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R Z5715 u96 96),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3399,(R Z6821 u24 24),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R Z7110 u24 24),(R u65 Z31 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z4538 u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2133,Z5441,Z2133,Z2133⟩,⟨Z2867,Z5976,Z2867,Z2867⟩⟩,⟨⟨Z259,Z3861,Z7493,Z259⟩,⟨Z1407,Z4677,Z1407,Z1407⟩,⟨Z2329,(R Z5535 u96 96),Z2329,Z2329⟩,⟨Z3012,Z6288,Z3012,Z3012⟩⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R Z4264 u84 84),(R (R Z7604 u64 64) u99 99),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨Z1727,(R Z4831 u72 72),Z1727,Z1727⟩,⟨(R u49 Z2531 49),Z5634,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3244,(R Z6596 u99 99),Z3244,Z3244⟩⟩,⟨⟨(R Z1014 u24 24),Z4414,Z7745,(R Z1014 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5345 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,(R Z5742 u96 96),Z2748,Z2748⟩,⟨Z3495,(R Z6847 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R Z7205 u74 74),(R u65 Z64 65)⟩,⟨Z1307,Z4567,Z1307,Z1307⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5460 u96 96),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2883,(R Z6036 u74 74),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z314 15),(R Z3895 u72 72),(R Z7513 u99 99),(R u15 Z314 15)⟩,⟨(R u29 Z1469 29),(R Z4705 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5557,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u124 Z3035 124),Z6412,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z895,(R (R Z4295 u84 84) u112 112),(R (R Z7645 u24 24) u108 108),Z895⟩,⟨Z1756,(R (R Z4850 u72 72) u96 96),Z1756,Z1756⟩,⟨(R u49 Z2578 49),(R Z5657 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3317,Z6656,Z3317,Z3317⟩⟩,⟨⟨Z1102,Z4448,(R (R (R Z7781 u64 64) u99 99) u108 108),Z1102⟩,⟨Z1949,(R (R Z5369 u84 84) u96 96),Z1949,Z1949⟩,⟨Z2773,Z5775,Z2773,Z2773⟩,⟨Z3533,(R Z6882 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R (R Z7250 u74 74) u108 108),(R u1 Z104 1)⟩,⟨Z1344,Z4599,Z1344,Z1344⟩,⟨(R (R Z2236 u99 99) u108 108),Z5492,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u113 Z2928 113),Z6120,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4005 u72 72) u96 96),(R Z7536 u99 99),(R u65 Z447 65)⟩,⟨Z1500,(R (R Z4792 u72 72) u84 84),Z1500,Z1500⟩,⟨(R u49 Z2492 49),Z5586,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6476 u24 24),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4344,(R (R Z7670 u24 24) u108 108),(R Z933 u84 84)⟩,⟨Z1823,(R (R Z4871 u72 72) u112 112),Z1823,Z1823⟩,⟨Z2644,Z5689,Z2644,Z2644⟩,⟨Z3339,Z6732,Z3339,Z3339⟩⟩,⟨⟨Z1140,Z4478,(R Z7847 u64 64),Z1140⟩,⟨(R u103 Z2013 103),(R Z5397 u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2792,Z5805,Z2792,Z2792⟩,⟨Z3589,(R Z6972 u24 24),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7084,(R u65 Z19 65)⟩,⟨Z1184,(R Z4520 u96 96),Z1184,Z1184⟩,⟨(R u103 Z2057 103),(R Z5426 u112 112),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2833 103),(R Z5856 u112 112),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z194,Z3837,(R Z7320 u24 24),Z194⟩,⟨(R Z1382 u31 31),Z4659,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5520,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u124 Z2984 124),(R (R Z6232 u64 64) u74 74),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4034 u72 72),(R (R Z7569 u24 24) u99 99),(R u76 Z547 76)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R Z4816 u72 72),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2518 113),Z5611,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3206,Z6552,Z3206,Z3206⟩⟩,⟨⟨Z992,Z4384,(R (R Z7717 u64 64) u108 108),Z992⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5318 u84 84),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z5720 u96 96) u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3422,(R Z6826 u24 24),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R (R Z7117 u24 24) u64 64),(R u1 Z36 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z4546 u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z2144,Z5445,Z2144,Z2144⟩,⟨Z2871,Z5992,Z2871,Z2871⟩⟩,⟨⟨Z270,Z3874,(R Z7500 u64 64),Z270⟩,⟨Z1411,Z4687,Z1411,Z1411⟩,⟨(R u45 Z2334 45),(R Z5540 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3018,Z6360,Z3018,Z3018⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u31 31),(R Z4274 u84 84),Z7625,(R (R u15 (R Z750 u13 13) 15) u31 31)⟩,⟨Z1732,(R Z4836 u72 72),Z1732,Z1732⟩,⟨(R u113 Z2551 113),Z5639,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3255,Z6612,Z3255,Z3255⟩⟩,⟨⟨(R u29 Z1051 29),Z4421,(R Z7751 u108 108),(R u29 Z1051 29)⟩,⟨Z1925,(R (R Z5352 u84 84) u96 96),Z1925,Z1925⟩,⟨Z2752,(R Z5748 u96 96),Z2752,Z2752⟩,⟨Z3503,(R Z6851 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7209 u74 74),(R u65 Z71 65)⟩,⟨Z1316,Z4576,Z1316,Z1316⟩,⟨Z2189,Z5466,Z2189,Z2189⟩,⟨Z2887,Z6060,Z2887,Z2887⟩⟩,⟨⟨(R u103 Z345 103),Z3959,Z7517,(R u103 Z345 103)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z4714,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5568,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3051,Z6428,Z3051,Z3051⟩⟩,⟨⟨Z900,(R Z4306 u84 84),(R (R (R Z7653 u24 24) u99 99) u108 108),Z900⟩,⟨Z1762,(R (R Z4855 u72 72) u96 96),Z1762,Z1762⟩,⟨(R u49 Z2588 49),(R Z5662 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3321,(R Z6672 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4452 u112 112),(R (R Z7802 u64 64) u108 108),(R Z1117 u24 24)⟩,⟨Z1962,(R Z5375 u84 84),Z1962,Z1962⟩,⟨Z2777,(R Z5781 u112 112),Z2777,Z2777⟩,⟨Z3540,Z6918,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R (R Z7273 u74 74) u108 108),(R u65 Z125 65)⟩,⟨Z1355,(R Z4603 u112 112),Z1355,Z1355⟩,⟨(R (R Z2240 u99 99) u108 108),Z5497,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z2942,Z6152,Z2942,Z2942⟩⟩,⟨⟨Z479,(R Z4010 u72 72),Z7540,Z479⟩,⟨(R u29 Z1505 29),(R (R Z4797 u72 72) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2498 49),Z5591,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3105,(R (R Z6492 u24 24) u64 64),Z3105,Z3105⟩⟩,⟨⟨Z945,(R Z4350 u112 112),(R Z7679 u24 24),Z945⟩,⟨Z1827,(R Z4883 u72 72),Z1827,Z1827⟩,⟨Z2651,Z5696,Z2651,Z2651⟩,⟨Z3357,Z6795,Z3357,Z3357⟩⟩,⟨⟨Z1146,(R Z4493 u112 112),Z1146,Z1146⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z5402 u84 84),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R Z2810 u39 39),(R Z5810 u112 112),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3596,Z6982,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R Z7088 u108 108),(R u65 Z23 65)⟩,⟨Z1193,(R Z4530 u96 96),Z1193,Z1193⟩,⟨(R (R Z2082 u72 72) u112 112),Z5431,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2843,(R Z5864 u112 112),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z207 1),Z3847,(R Z7361 u64 64),(R u1 Z207 1)⟩,⟨Z1388,Z4668,Z1388,Z1388⟩,⟨(R u109 Z2316 109),Z5525,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2988 124),Z6252,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4043 u72 72),(R Z7574 u24 24),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4821 u72 72) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z5616,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R Z6567 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z999,Z4395,(R Z7731 u64 64),Z999⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5326 u84 84),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2731,(R Z5732 u96 96),Z2731,Z2731⟩,⟨Z3462,(R Z6832 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R Z7127 u64 64),(R u1 Z40 1)⟩,⟨(R u29 Z1261 29),(R Z4550 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2150,Z5450,Z2150,Z2150⟩,⟨Z2875,(R Z6004 u108 108),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z291 78),Z3878,(R Z7504 u24 24),(R u78 Z291 78)⟩,⟨Z1415,Z4692,Z1415,Z1415⟩,⟨(R u109 Z2361 109),Z5545,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3026 124),(R Z6376 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4278 u84 84),(R (R Z7636 u24 24) u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,(R Z4840 u72 72),Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R Z5645 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3260,(R Z6628 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4428 u96 96),(R Z7765 u64 64),(R u93 Z1070 93)⟩,⟨Z1936,(R Z5357 u84 84),Z1936,Z1936⟩,⟨Z2762,Z5755,Z2762,Z2762⟩,⟨Z3512,(R Z6862 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R Z7217 u74 74),(R u1 Z90 1)⟩,⟨Z1323,Z4585,Z1323,Z1323⟩,⟨Z2199,Z5475,Z2199,Z2199⟩,⟨Z2892,(R Z6076 u108 108),Z2892,Z2892⟩⟩,⟨⟨Z360,(R Z3991 u72 72),(R Z7522 u99 99),Z360⟩,⟨(R u93 Z1488 93),Z4719,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2446,Z5573,Z2446,Z2446⟩,⟨(R u124 Z3083 124),Z6444,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z907,Z4316,(R (R Z7660 u24 24) u108 108),Z907⟩,⟨(R Z1788 u39 39),(R Z4861 u72 72),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),Z5670,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3326,(R Z6688 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z1122,Z4463,(R (R Z7822 u64 64) u108 108),Z1122⟩,⟨Z1971,(R Z5380 u84 84),Z1971,Z1971⟩,⟨Z2781,Z5788,Z2781,Z2781⟩,⟨Z3570,(R Z6950 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z7307,Z141⟩,⟨(R Z1359 u74 74),Z4607,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2247,(R Z5502 u112 112),Z2247,Z2247⟩,⟨Z2964,(R Z6184 u74 74),Z2964,Z2964⟩⟩,⟨⟨(R Z483 u12 12),(R Z4016 u72 72),Z7544,(R Z483 u12 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z4802 u72 72) u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2506 113),Z5596,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6508 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z960,Z4362,(R (R Z7686 u24 24) u64 64),Z960⟩,⟨Z1831,(R Z4888 u72 72),Z1831,Z1831⟩,⟨(R u124 Z2659 124),Z5703,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3382,(R Z6805 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1167,Z4498,Z1167,Z1167⟩,⟨Z2030,(R (R Z5408 u84 84) u112 112),Z2030,Z2030⟩,⟨Z2818,(R Z5838 u112 112),Z2818,Z2818⟩,⟨Z3616,(R Z7000 u64 64),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7030 u64 64),(R u1 Z5 1)⟩,⟨Z1175,Z4510,Z1175,Z1175⟩,⟨Z2045,Z5418,Z2045,Z2045⟩,⟨(R u103 Z2823 103),(R Z5845 u112 112),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z163 u12 12),Z3823,Z7312,(R Z163 u12 12)⟩,⟨Z1369,Z4618,Z1369,Z1369⟩,⟨(R (R Z2268 u12 12) u60 60),Z5511,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z2970 u60 60),(R Z6204 u74 74),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4026 u72 72),(R Z7549 u108 108),(R u15 Z529 15)⟩,⟨(R u93 Z1590 93),(R (R Z4808 u72 72) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R Z5602 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3179 u64 64),Z6528,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z982,Z4369,(R Z7696 u64 64),Z982⟩,⟨Z1836,(R (R Z4894 u72 72) u112 112),Z1836,Z1836⟩,⟨(R u124 Z2671 124),(R Z5711 u96 96),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3394,(R Z6818 u24 24),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7106 u64 64),(R u65 Z28 65)⟩,⟨Z1199,(R (R Z4535 u96 96) u112 112),Z1199,Z1199⟩,⟨(R u109 Z2116 109),Z5437,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z5960,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z244 u77 77),Z3855,Z7490,(R Z244 u77 77)⟩,⟨Z1403,(R Z4674 u112 112),Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z5531,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2997,Z6276,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4254 u84 84),(R Z7587 u64 64),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4827 u72 72) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z5624,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3237 u31 31),(R Z6584 u99 99),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4404 u112 112),(R Z7741 u108 108),(R Z1010 u24 24)⟩,⟨(R Z1894 u39 39),(R Z5340 u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2745,(R (R Z5738 u96 96) u112 112),Z2745,Z2745⟩,⟨Z3488,Z6840,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R Z7202 u74 74),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),Z4564,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R Z5457 u96 96),Z2158,Z2158⟩,⟨Z2880,Z6024,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z305 15),Z3883,(R Z7510 u24 24),(R u15 Z305 15)⟩,⟨(R u124 Z1443 124),(R Z4702 u112 112),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2382,Z5553,Z2382,Z2382⟩,⟨(R u124 Z3032 124),(R Z6400 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4290 u84 84),(R Z7641 u24 24),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,(R Z4847 u72 72),Z1753,Z1753⟩,⟨Z2575,(R Z5653 u96 96),Z2575,Z2575⟩,⟨(R u124 Z3295 124),(R Z6648 u108 108),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1091,Z4436,(R (R Z7776 u99 99) u108 108),Z1091⟩,⟨Z1946,(R (R Z5364 u84 84) u96 96),Z1946,Z1946⟩,⟨Z2770,Z5770,Z2770,Z2770⟩,⟨Z3527,(R (R Z6868 u64 64) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R (R Z7241 u74 74) u108 108),(R u1 Z101 1)⟩,⟨Z1330,Z4595,Z1330,Z1330⟩,⟨Z2212,Z5488,Z2212,Z2212⟩,⟨Z2916,(R Z6100 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4000 u72 72),(R (R Z7532 u99 99) u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),(R (R Z4787 u72 72) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5580 u112 112),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u124 Z3093 124),(R Z6464 u24 24),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4332,(R (R Z7667 u24 24) u108 108),(R Z930 u84 84)⟩,⟨Z1820,(R Z4867 u72 72),Z1820,Z1820⟩,⟨(R u113 Z2616 113),Z5678,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3333,(R Z6708 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z1135,(R Z4470 u96 96),Z7835,Z1135⟩,⟨(R u103 Z2007 103),(R Z5386 u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2786,Z5801,Z2786,Z2786⟩,⟨Z3581,Z6961,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,Z7062,(R u1 Z15 1)⟩,⟨Z1181,(R Z4517 u96 96),Z1181,Z1181⟩,⟨Z2049,Z5422,Z2049,Z2049⟩,⟨(R u103 Z2830 103),Z5852,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u76 Z176 76),Z3827,Z7317,(R u76 Z176 76)⟩,⟨Z1376,Z4652,Z1376,Z1376⟩,⟨(R u45 Z2303 45),(R Z5516 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2976 124),(R Z6220 u74 74),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4031 u72 72) u112 112),(R Z7563 u64 64),(R u76 Z541 76)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z4813 u72 72),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2515 113),(R Z5607 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3183,Z6540,Z3183,Z3183⟩⟩,⟨⟨(R Z986 u84 84),(R Z4379 u96 96),Z7706,(R Z986 u84 84)⟩,⟨Z1857,(R Z4900 u72 72),Z1857,Z1857⟩,⟨(R u49 Z2687 49),(R Z5716 u96 96),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3413,(R (R Z6822 u24 24) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R (R Z7111 u24 24) u108 108),(R u65 Z32 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4539 u96 96),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2136,Z5442,Z2136,Z2136⟩,⟨Z2868,Z5980,Z2868,Z2868⟩⟩,⟨⟨Z260,Z3866,(R Z7494 u108 108),Z260⟩,⟨Z1408,Z4679,Z1408,Z1408⟩,⟨(R u45 Z2330 45),(R Z5536 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3015,(R Z6292 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z4266 u84 84),(R Z7611 u64 64),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1729,(R Z4832 u72 72),Z1729,Z1729⟩,⟨(R u49 Z2532 49),Z5636,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3246,(R (R Z6600 u64 64) u99 99),Z3246,Z3246⟩⟩,⟨⟨Z1042,Z4415,(R Z7747 u64 64),Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5346 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2749,(R (R Z5743 u96 96) u112 112),Z2749,Z2749⟩,⟨Z3496,(R Z6848 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R (R Z7206 u74 74) u99 99),(R u65 Z65 65)⟩,⟨Z1309,Z4568,Z1309,Z1309⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5462 u96 96),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2884,Z6048,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z317 15),Z3939,Z7514,(R u15 Z317 15)⟩,⟨(R u29 Z1470 29),(R Z4706 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),Z5558,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3038,(R Z6416 u99 99),Z3038,Z3038⟩⟩,⟨⟨Z896,(R (R Z4296 u84 84) u112 112),(R Z7647 u24 24),Z896⟩,⟨Z1759,(R (R Z4852 u72 72) u96 96),Z1759,Z1759⟩,⟨(R u49 Z2579 49),(R (R Z5658 u96 96) u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3318,Z6660,Z3318,Z3318⟩⟩,⟨⟨Z1105,(R Z4449 u112 112),(R Z7789 u99 99),Z1105⟩,⟨Z1950,(R (R Z5371 u84 84) u96 96),Z1950,Z1950⟩,⟨Z2774,Z5777,Z2774,Z2774⟩,⟨Z3536,Z6887,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R Z7252 u74 74),(R u65 Z115 65)⟩,⟨Z1348,Z4600,Z1348,Z1348⟩,⟨(R (R Z2237 u99 99) u108 108),Z5493,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u113 Z2933 113),Z6128,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4006 u72 72) u96 96),(R Z7537 u99 99),(R u65 Z452 65)⟩,⟨(R u29 Z1501 29),(R (R Z4793 u72 72) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),(R Z5587 u96 96),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6480 u24 24),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z934,Z4346,(R (R (R Z7672 u24 24) u64 64) u108 108),Z934⟩,⟨Z1824,(R Z4872 u72 72),Z1824,Z1824⟩,⟨Z2647,Z5691,Z2647,Z2647⟩,⟨Z3341,(R Z6736 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z1142,Z4479,(R Z7848 u64 64),Z1142⟩,⟨(R u103 Z2019 103),(R (R Z5398 u84 84) u112 112),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2796,Z5806,Z2796,Z2796⟩,⟨Z3591,(R Z6974 u24 24),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7085,(R u65 Z20 65)⟩,⟨Z1187,(R Z4527 u96 96),Z1187,Z1187⟩,⟨(R u103 Z2059 103),Z5427,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2835,Z5858,Z2835,Z2835⟩⟩,⟨⟨(R u1 Z195 1),Z3842,(R Z7332 u24 24),(R u1 Z195 1)⟩,⟨(R Z1383 u31 31),Z4660,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2313 109),(R Z5521 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2985 124),Z6240,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4035 u72 72),(R Z7570 u24 24),(R u76 Z548 76)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z4817 u72 72),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2519 113),(R Z5612 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3207,Z6556,Z3207,Z3207⟩⟩,⟨⟨Z993,Z4386,Z7725,Z993⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5320 u84 84),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u113 Z2713 113),(R Z5721 u96 96),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3427,(R (R Z6828 u24 24) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,Z7118,(R u1 Z37 1)⟩,⟨Z1254,(R Z4547 u96 96),Z1254,Z1254⟩,⟨Z2146,Z5447,Z2146,Z2146⟩,⟨Z2872,(R Z5996 u99 99),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z281 78),Z3875,(R Z7501 u24 24),(R u78 Z281 78)⟩,⟨Z1412,Z4688,Z1412,Z1412⟩,⟨(R u45 Z2335 45),(R Z5541 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3022 u60 60),Z6364,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z830,(R Z4275 u84 84),(R Z7633 u24 24),Z830⟩,⟨Z1733,(R Z4837 u72 72),Z1733,Z1733⟩,⟨(R u113 Z2552 113),Z5641,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3257,Z6616,Z3257,Z3257⟩⟩,⟨⟨(R u29 Z1056 29),Z4422,(R (R Z7753 u64 64) u108 108),(R u29 Z1056 29)⟩,⟨Z1927,(R Z5353 u84 84),Z1927,Z1927⟩,⟨Z2754,(R Z5749 u96 96),Z2754,Z2754⟩,⟨Z3505,(R (R Z6855 u64 64) u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3741,(R Z7212 u74 74),(R Z87 u74 74)⟩,⟨Z1317,Z4582,Z1317,Z1317⟩,⟨Z2193,(R Z5468 u112 112),Z2193,Z2193⟩,⟨Z2888,Z6064,Z2888,Z2888⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z3986 u72 72) u84 84),Z7519,(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1484 93),Z4715,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z5570,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3079 124),Z6432,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z901,(R Z4308 u84 84),(R (R Z7655 u24 24) u99 99),Z901⟩,⟨Z1763,(R (R Z4857 u72 72) u96 96),Z1763,Z1763⟩,⟨(R u49 Z2589 49),Z5666,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3323,Z6676,Z3323,Z3323⟩⟩,⟨⟨(R Z1118 u24 24),Z4454,Z7810,(R Z1118 u24 24)⟩,⟨Z1963,(R Z5376 u84 84),Z1963,Z1963⟩,⟨Z2778,(R Z5782 u112 112),Z2778,Z2778⟩,⟨Z3542,Z6946,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R (R (R Z7277 u64 64) u74 74) u108 108),(R u65 Z126 65)⟩,⟨(R Z1356 u74 74),(R Z4604 u112 112),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2241 u99 99),Z5498,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2946,(R Z6168 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4012 u72 72),Z7541,(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1507 29),(R Z4799 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2499 49),Z5592,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6496,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z953,(R Z4351 u112 112),(R Z7680 u24 24),Z953⟩,⟨Z1828,(R (R Z4884 u72 72) u112 112),Z1828,Z1828⟩,⟨(R Z2652 u60 60),(R Z5698 u112 112),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3359,Z6798,Z3359,Z3359⟩⟩,⟨⟨Z1148,(R Z4494 u112 112),Z1148,Z1148⟩,⟨(R u103 Z2027 103),(R (R Z5403 u84 84) u112 112),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2815,Z5812,Z2815,Z2815⟩,⟨Z3613,(R Z6985 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7089,(R u65 Z24 65)⟩,⟨Z1195,(R Z4531 u96 96),Z1195,Z1195⟩,⟨Z2083,(R Z5432 u96 96),Z2083,Z2083⟩,⟨Z2846,(R Z5865 u112 112),Z2846,Z2846⟩⟩,⟨⟨(R Z218 u13 13),Z3848,(R (R Z7369 u64 64) u99 99),(R Z218 u13 13)⟩,⟨Z1391,Z4670,Z1391,Z1391⟩,⟨(R u109 Z2318 109),Z5526,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2989,Z6256,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z599 76),(R Z4044 u72 72),(R Z7575 u24 24),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4822 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z5618,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3228,(R Z6568 u64 64),Z3228,Z3228⟩⟩,⟨⟨Z1003,Z4397,(R Z7733 u99 99),Z1003⟩,⟨(R Z1870 u108 108),(R Z5330 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,(R (R Z5733 u96 96) u112 112),Z2734,Z2734⟩,⟨Z3463,Z6833,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7136 u64 64),(R u1 Z41 1)⟩,⟨Z1278,(R Z4551 u96 96),Z1278,Z1278⟩,⟨Z2151,Z5452,Z2151,Z2151⟩,⟨Z2876,Z6008,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z293 78),Z3879,(R (R Z7505 u24 24) u108 108),(R u78 Z293 78)⟩,⟨Z1418,(R Z4693 u112 112),Z1418,Z1418⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5546 u112 112),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3028 124),Z6380,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4280 u84 84),(R Z7637 u24 24),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,(R Z4842 u72 72),Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R Z5646 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3261,(R Z6632 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u93 Z1076 93),Z4430,(R Z7767 u64 64),(R u93 Z1076 93)⟩,⟨Z1937,(R (R Z5358 u84 84) u112 112),Z1937,Z1937⟩,⟨Z2763,(R Z5756 u112 112),Z2763,Z2763⟩,⟨Z3519,(R Z6863 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R (R Z7227 u24 24) u74 74),(R u1 Z91 1)⟩,⟨Z1326,Z4587,Z1326,Z1326⟩,⟨Z2205,(R Z5476 u112 112),Z2205,Z2205⟩,⟨Z2893,Z6080,Z2893,Z2893⟩⟩,⟨⟨Z366,(R Z3992 u72 72),Z7523,Z366⟩,⟨(R u93 Z1489 93),Z4720,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u64 64),Z5575,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 Z3085 124),(R Z6448 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z908,Z4320,(R Z7661 u24 24),Z908⟩,⟨Z1789,(R Z4862 u72 72),Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z5671,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3327,Z6692,Z3327,Z3327⟩⟩,⟨⟨Z1127,Z4464,(R Z7825 u108 108),Z1127⟩,⟨Z1972,(R Z5381 u84 84),Z1972,Z1972⟩,⟨Z2782,Z5796,Z2782,Z2782⟩,⟨Z3572,Z6951,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z147,Z3811,(R Z7308 u24 24),Z147⟩,⟨Z1360,Z4608,Z1360,Z1360⟩,⟨Z2253,Z5504,Z2253,Z2253⟩,⟨Z2965,(R (R Z6188 u24 24) u74 74),Z2965,Z2965⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4022 u72 72),(R Z7545 u64 64),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1533 93),(R Z4803 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z5597,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6512,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z962,Z4363,(R (R Z7687 u24 24) u64 64),Z962⟩,⟨Z1832,(R (R Z4889 u72 72) u112 112),Z1832,Z1832⟩,⟨Z2660,Z5704,Z2660,Z2660⟩,⟨Z3384,(R Z6806 u24 24),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1169 u24 24) u31 31),Z4505,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2041,(R (R Z5410 u84 84) u112 112),Z2041,Z2041⟩,⟨(R u103 Z2819 103),Z5839,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3617,(R (R Z7008 u64 64) u99 99),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7039 u74 74),(R u1 Z8 1)⟩,⟨Z1177,Z4512,Z1177,Z1177⟩,⟨Z2046,Z5419,Z2046,Z2046⟩,⟨(R u103 Z2827 103),(R Z5846 u112 112),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z164,Z3824,(R Z7313 u108 108),Z164⟩,⟨Z1370,Z4619,Z1370,Z1370⟩,⟨(R u45 Z2297 45),Z5512,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2972 u60 60),(R (R Z6208 u74 74) u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4027 u72 72),(R Z7550 u108 108),(R u15 Z530 15)⟩,⟨(R u93 Z1592 93),(R Z4809 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),(R (R Z5603 u96 96) u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3180 u64 64),(R Z6532 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4370,(R (R Z7698 u99 99) u108 108),(R Z983 u84 84)⟩,⟨Z1837,(R (R Z4896 u72 72) u112 112),Z1837,Z1837⟩,⟨(R Z2677 u84 84),(R (R Z5712 u96 96) u112 112),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3395,(R Z6819 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R Z7107 u24 24),(R u65 Z29 65)⟩,⟨Z1200,(R (R Z4536 u96 96) u112 112),Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R Z5438 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z5964 u74 74),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z247,Z3856,Z7491,Z247⟩,⟨Z1404,(R Z4675 u112 112),Z1404,Z1404⟩,⟨(R u109 Z2325 109),(R Z5532 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,Z6280,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4258 u84 84),(R Z7596 u64 64),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1712,(R Z4828 u72 72),Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z5632,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3242,(R Z6588 u99 99),Z3242,Z3242⟩⟩,⟨⟨(R Z1011 u24 24),Z4406,Z7742,(R Z1011 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5342 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2746,(R Z5739 u96 96),Z2746,Z2746⟩,⟨Z3489,(R Z6841 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z61,Z3730,(R (R Z7203 u24 24) u74 74),Z61⟩,⟨(R u93 Z1293 93),Z4565,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R Z5458 u96 96),Z2159,Z2159⟩,⟨Z2881,(R Z6028 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z306,Z3885,(R (R Z7511 u24 24) u64 64),Z306⟩,⟨(R u124 (R u76 Z1449 76) 124),(R Z4703 u112 112),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u45 Z2383 45),(R Z5554 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3033 124),(R Z6404 u24 24),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z883,(R Z4292 u84 84),(R (R Z7642 u24 24) u64 64),Z883⟩,⟨Z1754,(R Z4848 u72 72),Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R Z5654 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u124 Z3301 124),(R (R Z6651 u64 64) u108 108),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z1095,Z4443,(R (R Z7777 u99 99) u108 108),Z1095⟩,⟨Z1947,(R (R Z5366 u84 84) u96 96),Z1947,Z1947⟩,⟨Z2771,Z5772,Z2771,Z2771⟩,⟨Z3528,Z6876,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R (R Z7247 u64 64) u74 74),(R u1 Z102 1)⟩,⟨Z1335,Z4596,Z1335,Z1335⟩,⟨Z2215,(R Z5489 u112 112),Z2215,Z2215⟩,⟨(R u113 Z2921 113),Z6108,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4002 u72 72),(R Z7533 u99 99),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),(R (R Z4789 u72 72) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5582,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u124 Z3096 124),(R (R Z6468 u24 24) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4333,(R (R Z7668 u24 24) u108 108),(R Z931 u84 84)⟩,⟨Z1821,(R Z4869 u72 72),Z1821,Z1821⟩,⟨Z2628,Z5679,Z2628,Z2628⟩,⟨Z3335,(R Z6712 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z1137,(R Z4472 u96 96),Z7844,Z1137⟩,⟨(R u103 Z2011 103),(R Z5388 u84 84),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2787,(R Z5802 u112 112),Z2787,Z2787⟩,⟨Z3582,Z6966,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,Z7082,(R u1 Z16 1)⟩,⟨Z1182,(R Z4518 u96 96),Z1182,Z1182⟩,⟨Z2050,Z5424,Z2050,Z2050⟩,⟨Z2831,(R Z5853 u112 112),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z182 76),Z3829,Z7318,(R u76 Z182 76)⟩,⟨Z1380,(R Z4655 u112 112),Z1380,Z1380⟩,⟨(R u45 Z2304 45),Z5517,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2979,(R Z6224 u74 74),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4032 u72 72) u112 112),(R Z7567 u24 24),(R u76 Z542 76)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z4814 u72 72),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2516 113),Z5608,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3195,(R Z6544 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z988,(R Z4380 u96 96),(R Z7711 u64 64),Z988⟩,⟨Z1860,(R Z4903 u72 72),Z1860,Z1860⟩,⟨(R u49 Z2693 49),(R Z5718 u96 96),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3415,(R Z6823 u24 24),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R Z7112 u24 24),(R u65 Z34 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4540 u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2139,(R Z5443 u96 96),Z2139,Z2139⟩,⟨Z2869,(R Z5984 u24 24),Z2869,Z2869⟩⟩,⟨⟨Z263,Z3868,Z7495,Z263⟩,⟨Z1409,Z4680,Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R (R Z5537 u96 96) u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3016,Z6352,Z3016,Z3016⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31),(R Z4267 u84 84),(R (R Z7617 u64 64) u108 108),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31)⟩,⟨Z1730,(R (R Z4833 u72 72) u112 112),Z1730,Z1730⟩,⟨(R u113 Z2549 113),Z5637,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3247,(R Z6604 u108 108),Z3247,Z3247⟩⟩,⟨⟨(R u29 Z1044 29),Z4416,(R Z7748 u108 108),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5347 u84 84) u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,(R (R Z5745 u96 96) u112 112),Z2750,Z2750⟩,⟨Z3498,(R (R Z6849 u99 99) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R Z7207 u74 74),(R u65 Z67 65)⟩,⟨Z1311,(R Z4571 u112 112),Z1311,Z1311⟩,⟨(R Z2187 u74 74),(R Z5463 u96 96),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2885,Z6052,Z2885,Z2885⟩⟩,⟨⟨(R Z323 u39 39),Z3950,(R Z7515 u108 108),(R Z323 u39 39)⟩,⟨(R u29 Z1472 29),(R Z4707 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5566,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3043,Z6420,Z3043,Z3043⟩⟩,⟨⟨Z897,(R Z4298 u84 84),(R (R Z7651 u24 24) u64 64),Z897⟩,⟨Z1760,(R (R Z4853 u72 72) u96 96),Z1760,Z1760⟩,⟨(R u49 Z2586 49),(R Z5659 u96 96),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3319,Z6664,Z3319,Z3319⟩⟩,⟨⟨Z1114,(R Z4450 u112 112),(R (R Z7790 u64 64) u99 99),Z1114⟩,⟨Z1951,(R (R Z5372 u84 84) u96 96),Z1951,Z1951⟩,⟨Z2775,Z5778,Z2775,Z2775⟩,⟨Z3538,(R Z6889 u24 24),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R (R (R Z7264 u64 64) u74 74) u99 99),(R u65 Z116 65)⟩,⟨Z1351,(R Z4601 u112 112),Z1351,Z1351⟩,⟨(R Z2238 u108 108),(R Z5494 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2934 113),Z6132,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z4007 u72 72) u96 96),(R (R Z7538 u64 64) u99 99),(R (R Z455 u74 74) u77 77)⟩,⟨(R u29 Z1502 29),(R (R (R Z4794 u72 72) u84 84) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),Z5588,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6484 u24 24),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z936,Z4347,(R Z7673 u24 24),Z936⟩,⟨Z1825,(R Z4874 u72 72),Z1825,Z1825⟩,⟨(R Z2649 u60 60),(R Z5693 u112 112),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3351,Z6793,Z3351,Z3351⟩⟩,⟨⟨Z1143,Z4487,Z1143,Z1143⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z5399 u84 84),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2802,(R Z5807 u112 112),Z2802,Z2802⟩,⟨Z3594,(R Z6977 u24 24),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7086 u99 99),(R u65 Z21 65)⟩,⟨Z1191,(R Z4528 u96 96),Z1191,Z1191⟩,⟨(R u103 Z2062 103),Z5429,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2840,Z5859,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z201 1),Z3843,(R (R Z7342 u24 24) u64 64),(R u1 Z201 1)⟩,⟨(R Z1385 u31 31),Z4666,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2314 109),Z5522,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2986 124),Z6244,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4041 u72 72),(R (R Z7571 u24 24) u108 108),(R Z564 u79 79)⟩,⟨Z1659,(R Z4819 u72 72),Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z5613,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3208,Z6560,Z3208,Z3208⟩⟩,⟨⟨Z997,Z4387,(R Z7726 u64 64),Z997⟩,⟨(R Z1867 u99 99),(R (R Z5322 u84 84) u112 112),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2719 113),(R Z5723 u96 96),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3430,Z6829,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R Z7121 u108 108),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),(R Z4548 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2148,Z5448,Z2148,Z2148⟩,⟨Z2873,Z6000,Z2873,Z2873⟩⟩,⟨⟨(R u78 Z282 78),Z3876,(R Z7502 u24 24),(R u78 Z282 78)⟩,⟨Z1413,Z4690,Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z5542,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3023 u60 60),(R Z6368 u99 99),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4276 u84 84),(R (R Z7634 u24 24) u99 99),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,(R (R Z4838 u72 72) u96 96),Z1734,Z1734⟩,⟨(R u113 Z2553 113),Z5642,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3258,Z6620,Z3258,Z3258⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4426 u96 96),Z7761,(R u29 Z1057 29)⟩,⟨Z1928,(R Z5354 u84 84),Z1928,Z1928⟩,⟨Z2757,(R Z5752 u96 96),Z2757,Z2757⟩,⟨Z3506,(R Z6856 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R (R Z7214 u64 64) u74 74),Z88⟩,⟨Z1321,Z4583,Z1321,Z1321⟩,⟨Z2197,Z5471,Z2197,Z2197⟩,⟨Z2889,(R Z6068 u99 99),Z2889,Z2889⟩⟩,⟨⟨Z354,(R (R Z3988 u72 72) u84 84),Z7520,Z354⟩,⟨(R u93 Z1485 93),Z4716,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5571,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3080 124),Z6436,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z905,(R Z4310 u84 84),(R (R Z7657 u24 24) u99 99),Z905⟩,⟨(R Z1786 u39 39),(R (R Z4858 u72 72) u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2590 49),(R Z5667 u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3324,Z6680,Z3324,Z3324⟩⟩,⟨⟨(R Z1119 u24 24),Z4456,(R Z7811 u64 64),(R Z1119 u24 24)⟩,⟨Z1966,(R (R Z5377 u84 84) u112 112),Z1966,Z1966⟩,⟨Z2779,Z5784,Z2779,Z2779⟩,⟨Z3555,(R Z6947 u24 24),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R Z7285 u74 74),(R u65 Z128 65)⟩,⟨(R Z1357 u74 74),Z4605,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2243,(R Z5499 u112 112),Z2243,Z2243⟩,⟨Z2952,(R Z6172 u74 74),Z2952,Z2952⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4014 u72 72),Z7542,(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1509 29),(R Z4800 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2502 49),(R Z5593 u112 112),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6500 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z954,(R Z4352 u112 112),(R (R Z7681 u24 24) u64 64),Z954⟩,⟨Z1829,(R Z4885 u72 72),Z1829,Z1829⟩,⟨(R Z2653 u60 60),(R Z5700 u112 112),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3363,(R Z6799 u108 108),Z3363,Z3363⟩⟩,⟨⟨Z1161,(R Z4495 u112 112),Z1161,Z1161⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z5404 u84 84),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u103 Z2816 103),Z5813,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3614,Z6989,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7095 u24 24),(R u65 Z25 65)⟩,⟨Z1196,(R Z4532 u96 96),Z1196,Z1196⟩,⟨(R u45 Z2084 45),Z5433,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2852,(R Z5868 u112 112),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z221 65),Z3849,(R Z7376 u64 64),(R u65 Z221 65)⟩,⟨Z1394,Z4671,Z1394,Z1394⟩,⟨(R u109 Z2319 109),(R Z5527 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2990,(R Z6260 u99 99),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4046 u72 72),(R Z7576 u24 24),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4824 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z5620 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6572 u99 99),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z1004,(R Z4401 u112 112),(R (R Z7734 u99 99) u108 108),Z1004⟩,⟨Z1871,(R Z5333 u84 84),Z1871,Z1871⟩,⟨Z2736,(R Z5734 u96 96),Z2736,Z2736⟩,⟨Z3464,Z6836,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,(R (R Z7144 u64 64) u99 99),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),(R Z4552 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,Z5453,Z2152,Z2152⟩,⟨Z2877,Z6012,Z2877,Z2877⟩⟩,⟨⟨(R Z296 u72 72),Z3880,(R Z7506 u24 24),(R Z296 u72 72)⟩,⟨Z1424,(R Z4694 u112 112),Z1424,Z1424⟩,⟨(R u109 Z2363 109),Z5549,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3029 124),Z6388,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4286 u84 84),(R Z7638 u24 24),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,(R Z4843 u72 72),Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z5648,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3263,(R Z6636 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1077 93),Z4432,(R (R Z7769 u99 99) u108 108),(R u93 Z1077 93)⟩,⟨Z1940,(R Z5359 u84 84),Z1940,Z1940⟩,⟨Z2764,Z5757,Z2764,Z2764⟩,⟨Z3521,(R Z6864 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R (R (R Z7237 u24 24) u64 64) u74 74),(R u1 Z92 1)⟩,⟨Z1327,Z4588,Z1327,Z1327⟩,⟨Z2209,Z5477,Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z6084,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3993 u72 72),(R Z7524 u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1490 93),Z4730,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2457 u16 16),Z5576,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 Z3087 124),(R Z6452 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z926,Z4322,(R Z7662 u24 24),Z926⟩,⟨(R Z1791 u39 39),(R (R Z4863 u72 72) u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),Z5673,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3328,Z6696,Z3328,Z3328⟩⟩,⟨⟨Z1132,Z4466,(R (R Z7826 u64 64) u108 108),Z1132⟩,⟨Z1974,(R Z5383 u84 84),Z1974,Z1974⟩,⟨Z2783,(R Z5797 u112 112),Z2783,Z2783⟩,⟨Z3574,(R Z6952 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z153,Z3813,Z7309,Z153⟩,⟨Z1362,Z4614,Z1362,Z1362⟩,⟨(R Z2263 u60 60),Z5505,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2966,(R Z6192 u74 74),Z2966,Z2966⟩⟩,⟨⟨Z512,(R Z4023 u72 72),(R Z7546 u108 108),Z512⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z4804 u72 72),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2508 113),(R Z5598 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6516,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z979,Z4364,(R Z7688 u99 99),Z979⟩,⟨Z1833,(R Z4890 u72 72),Z1833,Z1833⟩,⟨(R u124 Z2662 124),Z5707,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3385,Z6807,Z3385,Z3385⟩⟩,⟨⟨(R (R Z1170 u24 24) u31 31),Z4506,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2042,(R (R Z5411 u84 84) u112 112),Z2042,Z2042⟩,⟨Z2820,Z5841,Z2820,Z2820⟩,⟨Z3618,(R Z7015 u64 64),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40057 ok40057)
