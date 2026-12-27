import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s20466 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918817891967942680) (lf 57349) (lf 57349)) (node (lf 1941675) (lf 1153029265873731592) (lf 1941675) (lf 1941675)) (lf 186922480205844) (lf 3473689)) (node (node (lf 79791760605869319544422404) (lf 810734801861902366) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3825655833) (lf 101166076067876) (lf 3825655833) (lf 3825655833)) (lf 2056395) (lf 3408225)) (node (node (lf 99516339658901) (lf 8265042165009354391606) (lf 99516339658901) (lf 99516339658901)) (node (lf 12027736550504451858498) (lf 1153056755543883812) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15906676933) (lf 89620667023388)) (node (node (lf 253979) (lf 1130534359360454692) (lf 253979) (lf 253979)) (lf 59928551710789) (lf 16443654372) (lf 900805692213133328))) (node (node (node (lf 872488965) (lf 711654505716105244) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 114358605185036) (lf 12282388627) (lf 12282388627)) (lf 135804116164807) (lf 3162407)) (node (node (lf 13624270987) (lf 117653515911208) (lf 13624270987) (lf 13624270987)) (node (lf 516123) (lf 129754720993336) (lf 516123) (lf 516123)) (lf 1827031) (lf 3482023)) (node (node (lf 87421443301511) (lf 16845438984) (lf 87421443301511) (lf 87421443301511)) (node (lf 57729259987013) (lf 7969885260326791331908) (lf 57729259987013) (lf 57729259987013)) (lf 16040911047) (lf 918841536971112478)) (node (node (lf 10551960982613777399830) (lf 1130512371275055172) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8707854109071898132676) (lf 7986815033) (lf 112155286634512))) (node (node (node (lf 13221601413) (lf 963856087935991836) (lf 13221601413) (lf 13221601413)) (node (lf 1098979476296319124) (lf 82473304375316) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 5973401673) (lf 3195205)) (node (node (lf 25840603750407) (lf 112157702848552) (lf 25840603750407) (lf 25840603750407)) (node (lf 4228309039) (lf 135253218738246) (lf 4228309039) (lf 4228309039)) (lf 1013431976714764496) (lf 3359103)) (node (node (lf 7896026205551489900678) (lf 138005085061140) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57729796874249) (lf 8560226107782356140102) (lf 57729796874249) (lf 57729796874249)) (lf 128108541542600) (lf 1008906378532118582)) (node (node (lf 10773132748219717271556) (lf 7305577260705321746440) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 999913480043151502) (lf 210014103650366) (lf 1008906378532012048))) (node (node (node (lf 11208302727) (lf 8265105201110486532124) (lf 11208302727) (lf 11208302727)) (node (lf 135801968418983) (lf 1098997066267033620) (lf 135801968418983) (lf 135801968418983)) (lf 119311374549144) (lf 3244369)) (node (node (lf 12013707411) (lf 1008918473160097838) (lf 12013707411) (lf 12013707411)) (node (lf 680003) (lf 135255768875116) (lf 680003) (lf 680003)) (lf 1925315) (lf 123151745048592)) (node (node (lf 10330573028832560971784) (lf 15838961772) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 119310502109321) (lf 1108019663248212056) (lf 119310502109321) (lf 119310502109321)) (lf 16040935654) (lf 117655261069379)) (node (node (lf 1035927981061849222) (lf 17180983304) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12396716473473078755400) (lf 3211529) (lf 8264843990133075312664)))) (node (node (node (node (lf 1204357) (lf 7379508360984463310872) (lf 1204357) (lf 1204357)) (node (lf 129753781928076) (lf 1153030365385375752) (lf 129753781928076) (lf 129753781928076)) (lf 48934106488855) (lf 3473693)) (node (node (lf 110511187370117) (lf 819742001116659742) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825541145) (lf 17181212708) (lf 3825541145) (lf 3825541145)) (lf 15101304989) (lf 3514795)) (node (node (lf 810733705035423890) (lf 8265105215404137693238) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12027736550504384708614) (lf 1153022670817132582) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7449944167) (lf 918820090991370268)) (node (node (lf 1269899) (lf 1130533259983028262) (lf 1269899) (lf 1269899)) (lf 12249124497688531386436) (lf 16443539636) (lf 85769423388688))) (node (node (node (lf 1409392645) (lf 7895918118056491204636) (lf 1409392645) (lf 1409392645)) (node (lf 31339638464533) (lf 17181016076) (lf 31339638464533) (lf 31339638464533)) (lf 9076798002144061571270) (lf 3326247)) (node (node (lf 42333143932933) (lf 900818886352863272) (lf 42333143932933) (lf 42333143932933)) (node (lf 1564843) (lf 17181376568) (lf 1564843) (lf 1564843)) (lf 1585320401457315920) (lf 3408249)) (node (node (lf 118209782161559) (lf 828747552714588168) (lf 118209782161559) (lf 118209782161559)) (node (lf 44535120453641) (lf 8560226106682844512324) (lf 44535120453641) (lf 44535120453641)) (lf 15503777959) (lf 86868935335966)) (node (node (lf 999886538786652302) (lf 1130517868967493702) (lf 999886538786652302) (lf 999886538786652302)) (lf 8707854107422429315212) (lf 206716105719864) (lf 100059182383120))) (node (node (node (lf 1105927) (lf 7527082315773431414812) (lf 1105927) (lf 1105927)) (node (lf 31339772796967) (lf 114359142055956) (lf 31339772796967) (lf 31339772796967)) (lf 6510288921) (lf 3162439)) (node (node (lf 86871016292486) (lf 918833285130780718) (lf 86871016292486) (lf 86871016292486)) (node (lf 516143) (lf 129756331606096) (lf 516143) (lf 516143)) (lf 1153045214430691536) (lf 3473791)) (node (node (lf 31337759301653) (lf 16845684774) (lf 31337759301653) (lf 31337759301653)) (node (lf 128106595147973) (lf 1153040265150922822) (lf 128106595147973) (lf 128106595147973)) (lf 7449976939) (lf 918844288233209928)) (node (node (lf 12148056197) (lf 82472499068936) (lf 12148056197) (lf 12148056197)) (lf 1071978770662473870) (lf 3187075) (lf 109958679560208))) (node (node (node (lf 13355835527) (lf 900806791724859422) (lf 13355835527) (lf 13355835527)) (node (lf 135801968320663) (lf 101165136543766) (lf 135801968320663) (lf 135801968320663)) (lf 778267) (lf 3473749)) (node (node (lf 7748434236364146507923) (lf 123152819290158) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 16510779510) (lf 1728707) (lf 1728707)) (lf 8929278100447367282850) (lf 7516741648)) (node (node (lf 101715094462601) (lf 1999003) (lf 101715094462601) (lf 101715094462601)) (node (lf 128107132035209) (lf 140753864818792) (lf 128107132035209) (lf 128107132035209)) (lf 62129722695761) (lf 83565568262160)) (node (node (lf 31338833174537) (lf 1153011673687425032) (lf 31338833174537) (lf 31338833174537)) (lf 15101206729) (lf 3195149) (lf 7379409281792660979736)))) (node (node (node (node (lf 1335431) (lf 7379517368183718068248) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852390) (lf 1153035862943596552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 103367511432038389123694614) (lf 3408159)) (node (node (lf 900803497552822404) (lf 7896125284738862252062) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416622745) (lf 118758396592166) (lf 12416622745) (lf 12416622745)) (lf 794719) (lf 3211625)) (node (node (lf 1237015) (lf 8265060189303468556360) (lf 1237015) (lf 1237015)) (node (lf 127008023060679) (lf 1153056755678101542) (lf 127008023060679) (lf 127008023060679)) (lf 7449927751) (lf 89620667564060)) (node (node (lf 1279055281468424204) (lf 1130511270958104632) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 130305886871749) (lf 7986667575) (lf 819741997224149008))) (node (node (node (lf 4630683653) (lf 819740897712603164) (lf 4630683653) (lf 4630683653)) (node (lf 134702322573477) (lf 82472901722126) (lf 134702322573477) (lf 134702322573477)) (lf 9076798002144061472918) (lf 3424565)) (node (node (lf 10537246853) (lf 900819985864507432) (lf 10537246853) (lf 10537246853)) (node (lf 1466523) (lf 127556503011396) (lf 1466523) (lf 1466523)) (lf 123710025179345) (lf 3219847)) (node (node (lf 100615985488007) (lf 1130517864806744072) (lf 100615985488007) (lf 100615985488007)) (node (lf 48933703852101) (lf 8560262135479863541828) (lf 48933703852101) (lf 48933703852101)) (lf 62129454227497) (lf 10939662376)) (node (node (lf 303139) (lf 140751448268880) (lf 303139) (lf 303139)) (lf 14966988999) (lf 2056427) (lf 7516569616))) (node (node (node (lf 4764803079) (lf 7896026204447548293148) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855638) (lf 135249863294996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 53332287234073) (lf 3408201)) (node (node (lf 44531361882121) (lf 918834384642424878) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292319) (lf 127557845188696) (lf 12819292319) (lf 12819292319)) (lf 1925349) (lf 107212852920336)) (node (node (lf 48932092846103) (lf 13288824902) (lf 48932092846103) (lf 48932092846103)) (node (lf 114912455614601) (lf 8560262142076933308496) (lf 114912455614601) (lf 114912455614601)) (lf 7584194637) (lf 109958679560227)) (node (node (lf 56628540203047) (lf 101164197019656) (lf 56628540203047) (lf 56628540203047)) (lf 44535388905489) (lf 3260675) (lf 1008923970718318608))) (node (node (node (lf 7305658333200028598407) (lf 86868935114782) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076626847213796245654) (lf 16375791638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810635) (lf 3424599)) (node (node (lf 3556974613) (lf 7896107282434980642868) (lf 3556974613) (lf 3556974613)) (node (lf 112713432342661) (lf 8560036937906308562980) (lf 112713432342661) (lf 112713432342661)) (lf 7315693637) (lf 900803493190197272)) (node (node (lf 119307280490633) (lf 2097307) (lf 119307280490633) (lf 119307280490633)) (lf 8560226109437932765320) (lf 1657386792527921232) (lf 918817891967762448)) (node (node (lf 57728185999397) (lf 7674674271766769500168) (lf 57728185999397) (lf 57728185999397)) (lf 712787) (lf 3457297) (lf 83565971046424)))) (node (node (node (node (lf 1597579) (lf 7896125281440327368728) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 9076842994153359736840) (lf 3691421747) (lf 3691421747)) (lf 122610110881943) (lf 3522847)) (node (node (lf 1006739467) (lf 1008893185466564638) (lf 1006739467) (lf 1006739467)) (node (lf 499755) (lf 108863999754296) (lf 499755) (lf 499755)) (lf 778271) (lf 3285391)) (node (node (lf 84023517546404981246148614) (lf 963882477960216652) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8486466154191170060422) (lf 1153049060304551992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577798375) (lf 89620801241118)) (node (node (lf 120956816408716) (lf 1071957876786708536) (lf 120956816408716) (lf 120956816408716)) (lf 114912724033677) (lf 135805928128694) (lf 1008893184392282128))) (node (node (node (lf 11074084997) (lf 1008892084880736284) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025301) (lf 118756785979406) (lf 134702591025301) (lf 134702591025301)) (lf 729175) (lf 3391803)) (node (node (lf 918820095354028164) (lf 918844280247222312) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1126004372394033306) (lf 114362497499206) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 141302345474265) (lf 3441021)) (node (node (lf 6715326495144419672198) (lf 140754333794312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 48933166948361) (lf 9076843027138708570180) (lf 48933166948361) (lf 48933166948361)) (lf 7047028777) (lf 10939662382)) (node (node (lf 1351843) (lf 138005220065398) (lf 1351843) (lf 1351843)) (lf 13624729743) (lf 25502253116) (lf 98963563118608))) (node (node (node (lf 4764917767) (lf 8265042150715703230492) (lf 4764917767) (lf 4764917767)) (node (lf 101717107859607) (lf 7969885233938512265236) (lf 101717107859607) (lf 101717107859607)) (lf 123709622509721) (lf 3457357)) (node (node (lf 1225023080250851336) (lf 918844280247222318) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 17181425848) (lf 130857453863016) (lf 17181425848) (lf 17181425848)) (lf 1990887) (lf 100066497314832)) (node (node (lf 48932092846089) (lf 14496784472) (lf 48932092846089) (lf 48932092846089)) (node (lf 119311039013061) (lf 1153049061915164752) (lf 119311039013061) (lf 119311039013061)) (lf 130307833233612) (lf 963882483530252364)) (node (node (lf 100066766635142) (lf 118756383326216) (lf 100066766635142) (lf 100066766635142)) (lf 62128917192777) (lf 3514795) (lf 702645107438092312))) (node (node (node (lf 40133852274697) (lf 963857187447619614) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339772813337) (lf 1153035863883120662) (lf 31339772813337) (lf 31339772813337)) (lf 1827019) (lf 3440987)) (node (node (lf 86321931657363) (lf 963869283820683316) (lf 86321931657363) (lf 86321931657363)) (node (lf 8412634141899923931268) (lf 8707691955289546227748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443580645) (lf 1008889885857701912)) (node (node (lf 972878684850667668) (lf 1130504672546062372) (lf 972878684850667668) (lf 972878684850667668)) (lf 1679563) (lf 16443662515) (lf 85764591550480)) (node (node (lf 1400971) (lf 7674728314962298044424) (lf 1400971) (lf 1400971)) (lf 5973254165) (lf 3277079) (lf 1008889885857480728))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963853888912736280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351821) (lf 7674737322161552801800) (lf 1351821) (lf 1351821)) (lf 186922882859028) (lf 3375389)) (node (node (lf 79791760605869320014209030) (lf 7379517371482252951582) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31339638497305) (lf 118758262374436) (lf 31339638497305) (lf 31339638497305)) (lf 1663131) (lf 3440993)) (node (node (lf 99516071190661) (lf 900819988549009462) (lf 99516071190661) (lf 99516071190661)) (node (lf 12027664485213765386246) (lf 8560118003799113007142) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16443547845) (lf 819740898585133084)) (node (node (lf 1286299) (lf 138005085192228) (lf 1286299) (lf 1286299)) (lf 59928820162629) (lf 134706416615604) (lf 918820090991050768))) (node (node (node (lf 1409359877) (lf 711654506118758428) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 118756651761676) (lf 16308953267) (lf 16308953267)) (lf 118211661586583) (lf 3211559)) (node (node (lf 7453250302387237781643) (lf 123151745138728) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 417835) (lf 130854232637496) (lf 417835) (lf 417835)) (lf 14967038111) (lf 3539313)) (node (node (lf 100615985504407) (lf 738675560167014408) (lf 100615985504407) (lf 100615985504407)) (node (lf 40136939708425) (lf 8560181070686570725444) (lf 40136939708425) (lf 40136939708425)) (lf 16040911015) (lf 963857187447791646)) (node (node (lf 10551960982613777399822) (lf 1130517868833275972) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8117504253868195217548) (lf 7986683961) (lf 123151745089552))) (node (node (node (lf 11074183301) (lf 1008892084880785436) (lf 11074183301) (lf 11074183301)) (node (lf 1098977826827436180) (lf 7674521155976508391444) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 48934106505241) (lf 3227973)) (node (node (lf 9961448974183116652550) (lf 1008923970718318632) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4228309023) (lf 17181491270) (lf 4228309023) (lf 4228309023)) (lf 1153045214564942040) (lf 3383707)) (node (node (lf 7896026205551422750854) (lf 16845553686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57730333745161) (lf 1153035867104346182) (lf 57730333745161) (lf 57730333745161)) (lf 128108541542600) (lf 100066497790006)) (node (node (lf 10773348921001831055364) (lf 7674512142180183867400) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1071971074081079438) (lf 1720439936224313406) (lf 100063074762768))) (node (node (node (lf 13355786375) (lf 963856089681149980) (lf 13355786375) (lf 13355786375)) (node (lf 135801968418967) (lf 1099005862360186900) (lf 135801968418967) (lf 135801968418967)) (lf 123159866572952) (lf 3375445)) (node (node (lf 14161191059) (lf 112157702848558) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 17181802604) (lf 1614019) (lf 1614019)) (lf 1925283) (lf 123151745310736)) (node (node (lf 84122774184073) (lf 16846258284) (lf 84122774184073) (lf 84122774184073)) (node (lf 128106595131529) (lf 140753864687704) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946281) (lf 123156241973344)) (node (node (lf 31338833174565) (lf 6125057697579801018376) (lf 31338833174565) (lf 31338833174565)) (lf 12396716465226405969936) (lf 3293449) (lf 702645112269930520)))) (node (node (node (node (lf 1335429) (lf 7896017195049270280216) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 7969930263337716285448) (lf 61026049810471) (lf 61026049810471)) (lf 65426915254295) (lf 3490077)) (node (node (lf 83572078723204) (lf 7527172388865490616350) (lf 83572078723204) (lf 83572078723204)) (node (lf 12416639157) (lf 101166210285606) (lf 12416639157) (lf 12416639157)) (lf 14832738461) (lf 3539297)) (node (node (lf 810731505810817156) (lf 963870383332311094) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 14430052551) (lf 8707908129171172032550) (lf 14430052551) (lf 14430052551)) (lf 7047274567) (lf 918841536836894748)) (node (node (lf 1286173) (lf 1071947981182058534) (lf 1286173) (lf 1286173)) (lf 12248998395249496195084) (lf 2023543) (lf 86864103194640))) (node (node (node (lf 2483134469) (lf 711654510547943452) (lf 2483134469) (lf 2483134469)) (node (lf 11363464596172608782356) (lf 1098969577939058700) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8191327264458147414166) (lf 3359023)) (node (node (lf 9887797105876965343236) (lf 918833285130780712) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1564827) (lf 108864805060676) (lf 1564827) (lf 1564827)) (lf 193520556818520) (lf 3424633)) (node (node (lf 100615985488019) (lf 1130504670667014152) (lf 100615985488019) (lf 100615985488019)) (node (lf 57730333745223) (lf 1098992671441682500) (lf 57730333745223) (lf 57730333745223)) (lf 1908841) (lf 10939121704)) (node (node (lf 999903581552459926) (lf 1130531063107223622) (lf 999903581552459926) (lf 999903581552459926)) (lf 8707854109071898083468) (lf 206716105588792) (lf 109955994992656))) (node (node (node (lf 1006706695) (lf 8264952078723155656732) (lf 1006706695) (lf 1006706695)) (node (lf 31339772698647) (lf 118757188632596) (lf 31339772698647) (lf 31339772698647)) (lf 729161) (lf 3211591)) (node (node (lf 9346855575561) (lf 1008905279020367918) (lf 9346855575561) (lf 9346855575561)) (node (lf 516127) (lf 16376266832) (lf 516127) (lf 516127)) (lf 843877) (lf 3506559)) (node (node (lf 48929945346069) (lf 16845832248) (lf 48929945346069) (lf 48929945346069)) (node (lf 110514274869385) (lf 1099005865715630150) (lf 110514274869385) (lf 110514274869385)) (lf 16040960235) (lf 963880277192015939)) (node (node (lf 1026919682161262724) (lf 7674521149379438624776) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1712209) (lf 3195139) (lf 963882476215304208))) (node (node (node (lf 11208417415) (lf 918821190502776862) (lf 11208417415) (lf 11208417415)) (node (lf 7010591510958326464662) (lf 108861718052886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1558297153620230170) (lf 3539285)) (node (node (lf 1220629) (lf 8264961099116549947444) (lf 1220629) (lf 1220629)) (node (lf 5167980613) (lf 2097396) (lf 5167980613) (lf 5167980613)) (lf 7315726437) (lf 702645109250031640)) (node (node (lf 119307280507017) (lf 2056436) (lf 119307280507017) (lf 119307280507017)) (node (lf 128107668906121) (lf 1153056760107286632) (lf 128107668906121) (lf 128107668906121)) (lf 1657386792662171752) (lf 83565970915344)) (node (node (lf 57728185999399) (lf 6789149491433807593480) (lf 57728185999399) (lf 57728185999399)) (lf 123709085556937) (lf 3244303) (lf 7526983234382605828120)))) (node (node (node (node (lf 1597575) (lf 7527091320773662916632) (lf 1597575) (lf 1597575)) (node (lf 11142328842320922066958) (lf 8560262102494514708488) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 119311441748167) (lf 3440927)) (node (node (lf 109961364447366) (lf 918821192918990878) (lf 109961364447366) (lf 109961364447366)) (node (lf 101717040857240) (lf 127554489745446) (lf 101717040857240) (lf 101717040857240)) (lf 6510338079) (lf 3309929)) (node (node (lf 30238650343447) (lf 918844282663174216) (lf 30238650343447) (lf 30238650343447)) (node (lf 118210990497927) (lf 1098997068682952760) (lf 118210990497927) (lf 118210990497927)) (lf 7986798663) (lf 85769423708188)) (node (node (lf 121506572181645) (lf 1130517868027969592) (lf 121506572181645) (lf 121506572181645)) (lf 112713566560397) (lf 7986667575) (lf 900806791724777488))) (node (node (node (lf 4630814725) (lf 900805692213231644) (lf 4630814725) (lf 4630814725)) (node (lf 134702322573461) (lf 91268994875406) (lf 134702322573461) (lf 134702322573461)) (lf 9076798001593970114710) (lf 3359031)) (node (node (lf 112710479093893) (lf 963870381587218472) (lf 112710479093893) (lf 112710479093893)) (node (lf 2056371) (lf 16376168516) (lf 2056371) (lf 2056371)) (lf 141302345490649) (lf 3375485)) (node (node (lf 118208171532423) (lf 1044920334828765192) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729796874309) (lf 1098997069488259140) (lf 57729796874309) (lf 57729796874309)) (lf 7584161865) (lf 100066497314862)) (node (node (lf 319523) (lf 138005085749352) (lf 319523) (lf 319523)) (lf 16040730823) (lf 3113068) (lf 918833285130780688))) (node (node (node (lf 1543626759) (lf 8264961085922410414108) (lf 1543626759) (lf 1543626759)) (node (lf 101717107957927) (lf 17181081620) (lf 101717107957927) (lf 101717107957927)) (lf 6510288921) (lf 3457353)) (node (node (lf 1224988445433233416) (lf 963870381587218478) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564857) (lf 16376332376) (lf 1564857) (lf 1564857)) (lf 1990885) (lf 86865915133968)) (node (node (lf 31337759285257) (lf 16845946950) (lf 31337759285257) (lf 31337759285257)) (node (lf 128107668906183) (lf 1153040265822011472) (lf 128107668906183) (lf 128107668906183)) (lf 13429734148749317144652) (lf 109958679560259)) (node (node (lf 88859811084653856798556166) (lf 107761266884616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 62128917192781) (lf 3326211) (lf 117655261069328))) (node (node (node (lf 1122313) (lf 810734797835321374) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 135249997512726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056413) (lf 3490135)) (node (node (lf 29139004465157) (lf 8265042163909842763828) (lf 29139004465157) (lf 29139004465157)) (node (lf 125907840311429) (lf 8707610890496253411364) (lf 125907840311429) (lf 125907840311429)) (lf 7315693605) (lf 900827138058944536)) (node (node (lf 119309428007049) (lf 2097403) (lf 119309428007049) (lf 119309428007049)) (lf 8560262138234951729288) (lf 1990771) (lf 963853888912556048)) (node (node (lf 57727112224777) (lf 8560117987306438590472) (lf 57727112224777) (lf 57727112224777)) (lf 16309215443) (lf 3522833) (lf 810731499300388888)))) (node (node (node (node (lf 1335443) (lf 918817894384107544) (lf 1335443) (lf 1335443)) (node (lf 12282405043) (lf 1153049057083326472) (lf 12282405043) (lf 12282405043)) (lf 135804250415303) (lf 3178789)) (node (node (lf 9597722763) (lf 98959536537640) (lf 9597722763) (lf 9597722763)) (node (lf 499739) (lf 114361557975096) (lf 499739) (lf 499739)) (lf 15101321431) (lf 3375473)) (node (node (lf 87421443301523) (lf 1008918474234003532) (lf 87421443301523) (lf 87421443301523)) (node (lf 1646665) (lf 1108019661100728376) (lf 1646665) (lf 1646665)) (lf 15638257863) (lf 810734798842003486)) (node (node (lf 990878240020267148) (lf 1130534360702631992) (lf 990878240020267148) (lf 990878240020267148)) (lf 130306960629957) (lf 1112522164304265398) (lf 86868935032848))) (node (node (node (lf 13221568645) (lf 85769423487004) (lf 13221568645) (lf 13221568645)) (node (lf 134702322458773) (lf 127552879132686) (lf 134702322458773) (lf 134702322458773)) (lf 5973401625) (lf 3350935)) (node (node (lf 1171471) (lf 1008916274136809512) (lf 1171471) (lf 1171471)) (node (lf 4094074909) (lf 118760544075846) (lf 4094074909) (lf 4094074909)) (lf 141302345474257) (lf 3473789)) (node (node (lf 7895918115861830975622) (lf 10403037198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57729259970569) (lf 1153049061109858372) (lf 57729259970569) (lf 57729259970569)) (lf 108807456308923179341512744) (lf 1008905279020490804)) (node (node (lf 1368227) (lf 76974940848136) (lf 1368227) (lf 1368227)) (lf 14966907023) (lf 210014640652382) (lf 900819985864507408))) (node (node (node (lf 4765048839) (lf 900805694897848348) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669479) (lf 8560181044298291658772) (lf 135802102669479) (lf 135802102669479)) (lf 119311441666201) (lf 3490125)) (node (node (lf 1225023080250834952) (lf 963880277192015918) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 565315) (lf 16376463464) (lf 565315) (lf 565315)) (lf 1892547) (lf 109955995164688)) (node (node (lf 10330573011789929414664) (lf 16846094424) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 128107132035269) (lf 1099005866923589720) (lf 128107132035269) (lf 128107132035269)) (lf 1957999) (lf 112161125695564)) (node (node (lf 126456052375714) (lf 127552476479496) (lf 126456052375714) (lf 126456052375714)) (lf 53331750363153) (lf 3547567) (lf 702645107840745496))) (node (node (node (lf 40134926016521) (lf 86868935163934) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655861) (lf 9076770944255903072278) (lf 3825655861) (lf 3825655861)) (lf 2056415) (lf 3473755)) (node (node (lf 99516071190675) (lf 1008905280094470196) (lf 99516071190675) (lf 99516071190675)) (node (lf 1026930679425286276) (lf 1153022670682914852) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15638241477) (lf 83570400190488)) (node (node (lf 972878684850667656) (lf 1044925283906158628) (lf 972878684850667656) (lf 972878684850667656)) (lf 13758980235) (lf 16577880275) (lf 85764994203664)) (node (node (lf 1925291) (lf 7969876220142187741192) (lf 1925291) (lf 1925291)) (lf 186922882973764) (lf 3375385) (lf 83570400231448))))) (node (node (node (node (node (lf 1106053) (lf 1008889885857529880) (lf 1106053) (lf 1106053)) (node (lf 1941669) (lf 7969885227341442498568) (lf 1941669) (lf 1941669)) (lf 1761367) (lf 3391773)) (node (node (lf 79791760605869320014209028) (lf 7896026205547059920926) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3825639465) (lf 127554355527716) (lf 3825639465) (lf 3825639465)) (lf 9224371956932425629850) (lf 3473761)) (node (node (lf 99516339626117) (lf 7896125297933001785398) (lf 99516339626117) (lf 99516339626117)) (node (lf 12027736542807803314182) (lf 8707691956389057855526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16443547813) (lf 900805692213452828)) (node (node (lf 1302683) (lf 140754334023716) (lf 1302683) (lf 1302683)) (lf 44535388872717) (lf 16443654324) (lf 963856087935844368))) (node (node (node (lf 2483101701) (lf 6641539521041959993372) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 16375709708) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804116164759) (lf 3260711)) (node (node (lf 1155085) (lf 7516569640) (lf 1155085) (lf 1155085)) (node (lf 11584834534455200006170) (lf 16376070200) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1826975) (lf 3252619)) (node (node (lf 118208171548823) (lf 1130493675550572552) (lf 118208171548823) (lf 118208171548823)) (node (lf 48933703852103) (lf 1153030369411907652) (lf 48933703852103) (lf 48933703852103)) (lf 16577781959) (lf 1008893184392585246)) (node (node (lf 105014031999119) (lf 1130531062973005892) (lf 105014031999119) (lf 105014031999119)) (lf 8707800064226900869260) (lf 7047159865) (lf 7516520464))) (node (node (node (lf 13221666949) (lf 85769423536156) (lf 13221666949) (lf 13221666949)) (node (lf 1098979476296204436) (lf 101165002326036) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 5973401625) (lf 3293509)) (node (node (lf 10671480971) (lf 117655261069352) (lf 10671480971) (lf 10671480971)) (node (lf 516151) (lf 118761215164496) (lf 516151) (lf 516151)) (lf 1153045214564942032) (lf 3408255)) (node (node (lf 1253401) (lf 16845668388) (lf 1253401) (lf 1253401)) (node (lf 99135164195684672269221896) (lf 8560262136579375169606) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638249672) (lf 918844280247222307)) (node (node (lf 88255274414891845003001860) (lf 8559955857719852957704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1071978771065159822) (lf 2105568) (lf 918844280247222288))) (node (node (node (lf 10134610055) (lf 86864505929758) (lf 10134610055) (lf 10134610055)) (node (lf 105015642742935) (lf 1153049057888632852) (lf 105015642742935) (lf 105015642742935)) (lf 778323) (lf 3391829)) (node (node (lf 12013723795) (lf 1008923970718318638) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 135255903092846) (lf 1630403) (lf 1630403)) (lf 1990851) (lf 123158389325840)) (node (node (lf 101715094462613) (lf 15973179502) (lf 101715094462613) (lf 101715094462613)) (node (lf 128107668971721) (lf 1153052362060709992) (lf 128107668971721) (lf 128107668971721)) (lf 62129856946257) (lf 702645106632753168)) (node (node (lf 22542605918217) (lf 6789140484234552836104) (lf 22542605918217) (lf 22542605918217)) (lf 14027432137) (lf 3326217) (lf 711652306692849688)))) (node (node (node (node (lf 1138823) (lf 8264952076524132401176) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 8560226073697495678984) (lf 61026049777679) (lf 61026049777679)) (lf 103367511432038939215151174) (lf 3522845)) (node (node (lf 900803497552822404) (lf 7896107270340352737310) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101717107974297) (lf 108862791794726) (lf 101717107974297) (lf 101717107974297)) (lf 1826911) (lf 3195235)) (node (node (lf 810733704834072708) (lf 1008906379606097974) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15503794375) (lf 1153049059096592422) (lf 15503794375) (lf 15503794375)) (lf 7047274535) (lf 963856087936163868)) (node (node (lf 1279038238836817932) (lf 1130534359494672422) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12249124497688531386380) (lf 974935) (lf 86864505847824))) (node (node (node (lf 4630618117) (lf 85764994301980) (lf 4630618117) (lf 4630618117)) (node (lf 101716973740197) (lf 1098979473543856140) (lf 101716973740197) (lf 101716973740197)) (lf 9076798002144061571222) (lf 3457327)) (node (node (lf 10537246859) (lf 963869282075574312) (lf 10537246859) (lf 10537246859)) (node (lf 2056383) (lf 114362363281476) (lf 2056383) (lf 2056383)) (lf 193520556818512) (lf 3449251)) (node (node (lf 118208171532435) (lf 1130511267736879112) (lf 118208171532435) (lf 118208171532435)) (node (lf 48933166964745) (lf 9076734940747651481668) (lf 48933166964745) (lf 48933166964745)) (lf 7584161895) (lf 100066497314856)) (node (node (lf 999903581552459918) (lf 1130531063778312272) (lf 999903581552459918) (lf 999903581552459918)) (lf 14027415751) (lf 206715166064696) (lf 117653515911184))) (node (node (node (lf 1543577607) (lf 810733702350274588) (lf 1543577607) (lf 1543577607)) (node (lf 65424767508519) (lf 127553281785876) (lf 65424767508519) (lf 65424767508519)) (lf 5973286937) (lf 3293511)) (node (node (lf 44531361898509) (lf 98963563118638) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564855) (lf 135253889826896) (lf 1564855) (lf 1564855)) (lf 106994141370981130044981282) (lf 83567380201488)) (node (node (lf 31337759301641) (lf 13154607172) (lf 31337759301641) (lf 31337759301641)) (node (lf 119311039013063) (lf 1153049061244076102) (lf 119311039013063) (lf 119311039013063)) (lf 16040943819) (lf 963880284506996808)) (node (node (lf 1368103) (lf 90169080578056) (lf 1368103) (lf 1368103)) (lf 53331750395977) (lf 3219847) (lf 1008918473160097808))) (node (node (node (lf 13355901063) (lf 963857187447570462) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925158) (lf 114359276273686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1827037) (lf 3359063)) (node (node (lf 29139004497941) (lf 819754095744565300) (lf 29139004497941) (lf 29139004497941)) (node (lf 97926681079912863791333380) (lf 17181884534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258181) (lf 711652308504789016)) (node (node (lf 119309428007063) (lf 16510050422) (lf 119309428007063) (lf 119309428007063)) (node (lf 8560262142083443769540) (lf 1153056760509939822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1657386792662171728) (lf 810731499300257808)) (node (node (lf 57727112241161) (lf 8560036922513145774088) (lf 57727112241161) (lf 57727112241161)) (lf 123159329734856) (lf 3375377) (lf 7895918115857467949080)))) (node (node (node (node (lf 1204363) (lf 7896026202248525037592) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 1153040260990173192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 119311441748119) (lf 3473695)) (node (node (lf 109961364447364) (lf 8265105202209998159902) (lf 109961364447364) (lf 109961364447364)) (node (lf 516157) (lf 135251071254566) (lf 516157) (lf 516157)) (lf 778327) (lf 3244397)) (node (node (lf 47830836387863) (lf 963880278936961096) (lf 47830836387863) (lf 47830836387863)) (node (lf 15503909063) (lf 8707908139066776682552) (lf 15503909063) (lf 15503909063)) (lf 6912794663) (lf 107212853608476)) (node (node (lf 86321998758028) (lf 1044936279022436408) (lf 86321998758028) (lf 86321998758028)) (lf 121510062301381) (lf 135805928259798) (lf 918821190502694928))) (node (node (node (lf 9463472261) (lf 918820090991149084) (lf 9463472261) (lf 9463472261)) (node (lf 101716973625493) (lf 101164599672846) (lf 101716973625493) (lf 101716973625493)) (lf 1777753) (lf 3424567)) (node (node (lf 13758472325) (lf 1008906378532012072) (lf 13758472325) (lf 13758472325)) (node (lf 2056363) (lf 135253084520516) (lf 2056363) (lf 2056363)) (lf 141302345490641) (lf 3391869)) (node (node (lf 118209782210711) (lf 1130538755527983112) (lf 118209782210711) (lf 118209782210711)) (node (lf 44535120437257) (lf 1153040265016705092) (lf 44535120437257) (lf 44535120437257)) (lf 7584161833) (lf 112161125400622)) (node (node (lf 352291) (lf 140753058881640) (lf 352291) (lf 352291)) (lf 14027382927) (lf 25502253116) (lf 963869282075574288))) (node (node (node (lf 4764852231) (lf 819740901605031964) (lf 4764852231) (lf 4764852231)) (node (lf 101717107957911) (lf 7674674278363839266836) (lf 101717107957911) (lf 101717107957911)) (lf 5973286937) (lf 3375437)) (node (node (lf 10035389073414974177288) (lf 1008906378532012078) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2105535) (lf 135254426697816) (lf 2105535) (lf 2105535)) (lf 1876163) (lf 10939072528)) (node (node (lf 48929945329673) (lf 13959913552) (lf 48929945329673) (lf 48929945329673)) (node (lf 119310502125705) (lf 1099005866386718800) (lf 119310502125705) (lf 119310502125705)) (lf 15906726093) (lf 109964249923656)) (node (node (lf 88859811120682653817520134) (lf 108860778528776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 53331750395921) (lf 3449251) (lf 123152819290128))) (node (node (node (lf 13745036271621) (lf 900806791724908574) (lf 13745036271621) (lf 13745036271621)) (node (lf 9076653868811560468630) (lf 17181098006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810587) (lf 3359067)) (node (node (lf 1946329093) (lf 900818889037381684) (lf 1946329093) (lf 1946329093)) (node (lf 1026932878649893058) (lf 1153012775078117412) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 6778560549) (lf 918817891968114712)) (node (node (lf 828746454143238280) (lf 1130494776941264932) (lf 828746454143238280) (lf 828746454143238280)) (lf 8560262142083443769480) (lf 16577896691) (lf 1008889885857349648)) (node (node (lf 57728185999369) (lf 1153022668803866632) (lf 57728185999369) (lf 57728185999369)) (lf 14430134419) (lf 3162391) (lf 900803493189976088)))) (node (node (node (node (lf 7158066364012550996100) (lf 8265105198911463276568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 78074720927756) (lf 12148170899) (lf 12148170899)) (lf 119311441649815) (lf 3195173)) (node (node (lf 13624254603) (lf 109955994992680) (lf 13624254603) (lf 13624254603)) (node (lf 516147) (lf 118759604551736) (lf 516147) (lf 516147)) (lf 1843423) (lf 3408241)) (node (node (lf 100615582834835) (lf 1008923971792142422) (lf 100615582834835) (lf 100615582834835)) (node (lf 44535120453701) (lf 140753864425528) (lf 44535120453701) (lf 44535120453701)) (lf 15638257831) (lf 900806791725080606)) (node (node (lf 1302559) (lf 138005085356088) (lf 1302559) (lf 1302559)) (lf 121509793800333) (lf 135805122822326) (lf 3087335440))) (node (node (node (lf 10000375941) (lf 819740897712652316) (lf 10000375941) (lf 10000375941)) (node (lf 828761849185206420) (lf 135249460641806) (lf 828761849185206420) (lf 828761849185206420)) (lf 6510288983) (lf 3547567)) (node (node (lf 25840603766799) (lf 109958679560232) (lf 25840603766799) (lf 25840603766799)) (node (lf 499765) (lf 127556637229126) (lf 499765) (lf 499765)) (lf 141302345441489) (lf 3506557)) (node (node (lf 7896026205551489900690) (lf 16845488142) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 57730333810761) (lf 140753864523844) (lf 57730333810761) (lf 57730333810761)) (lf 128108541542600) (lf 1008913530995081268)) (node (node (lf 1400995) (lf 78074452492296) (lf 1400995) (lf 1400995)) (lf 16040648847) (lf 210014640652350) (lf 918834384642424848))) (node (node (node (lf 9597689991) (lf 7896125283639350624284) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669463) (lf 8560226080294565445652) (lf 135802102669463) (lf 135802102669463)) (lf 123709622395033) (lf 3178833)) (node (node (lf 1543675923) (lf 109958679560238) (lf 1543675923) (lf 1543675923)) (node (lf 581699) (lf 135255500439656) (lf 581699) (lf 581699)) (lf 1892515) (lf 117653515821072)) (node (node (lf 10330573028832560988180) (lf 15570526312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 114912455598217) (lf 9076843038133824847960) (lf 114912455598217) (lf 114912455598217)) (lf 7584210991) (lf 112157702848579)) (node (node (lf 126455045701766) (lf 16375676936) (lf 126455045701766) (lf 126455045701766)) (lf 62127843385361) (lf 3383707) (lf 7379400274593406222360))) (node (node (node (lf 79791760533807327459983364) (lf 7379508364282998194206) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339772715033) (lf 1153049058022850582) (lf 31339772715033) (lf 31339772715033)) (lf 1728715) (lf 3318163)) (node (node (lf 99516339626131) (lf 7527172402059630149686) (lf 99516339626131) (lf 99516339626131)) (node (lf 1026932878448541828) (lf 8707908128071660404772) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15638241445) (lf 83570400452632)) (node (node (lf 972878684850651272) (lf 1130533259848810532) (lf 972878684850651272) (lf 972878684850651272)) (lf 1663115) (lf 16577880243) (lf 810733698323546128)) (node (node (lf 1400997) (lf 8560172030501967134728) (lf 1400997) (lf 1400997)) (lf 1531272257321074708) (lf 3408153) (lf 810731499300438040))))) (node (node (node (node (node (lf 1138821) (lf 83570400280600) (lf 1138821) (lf 1138821)) (node (lf 1941645) (lf 8560181037701221892104) (lf 1941645) (lf 1941645)) (lf 65426915254343) (lf 3440925)) (node (node (lf 110511187370119) (lf 8264961087021922041886) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825639449) (lf 135250937036836) (lf 3825639449) (lf 3825639449)) (lf 15101305037) (lf 3490145)) (node (node (lf 702645114753925252) (lf 918834387058524214) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 98531217821732469624815622) (lf 9076626837863919976486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15369543845) (lf 900827138327379996)) (node (node (lf 1269907) (lf 1130504672680280102) (lf 1269907) (lf 1269907)) (lf 59928551661581) (lf 134706416615604) (lf 1008892084880637968))) (node (node (node (lf 4630585349) (lf 7379409283991684235292) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 135249326424076) (lf 1482805) (lf 1482805)) (lf 135804116066455) (lf 3309863)) (node (node (lf 42333143965709) (lf 819754091852234792) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564851) (lf 135252279214136) (lf 1564851) (lf 1564851)) (lf 1843297) (lf 3375481)) (node (node (lf 118207768879239) (lf 1130494775062216712) (lf 118207768879239) (lf 118207768879239)) (node (lf 57729796874311) (lf 7969930296323065118788) (lf 57729796874311) (lf 57729796874311)) (lf 16577781927) (lf 89620801781790)) (node (node (lf 855771350710796430) (lf 1130538759554515012) (lf 855771350710796430) (lf 855771350710796430)) (lf 8707854109071898132620) (lf 206716105719896) (lf 98959536537616))) (node (node (node (lf 13221798021) (lf 7379508363183486566428) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 108861583835156) (lf 1499191) (lf 1499191)) (lf 794713) (lf 3342661)) (node (node (lf 10671480967) (lf 123152819290152) (lf 10671480967) (lf 10671480967)) (node (lf 4228243487) (lf 127557308317776) (lf 4228243487) (lf 4228243487)) (lf 1153045214564909264) (lf 3441023)) (node (node (lf 13745439023113) (lf 11141341222) (lf 13745439023113) (lf 13745439023113)) (node (lf 119310502125765) (lf 1098997069622476870) (lf 119310502125765) (lf 119310502125765)) (lf 15638233288) (lf 918844280247222339)) (node (node (lf 10773348927598900822020) (lf 1098959682065825800) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1071978771065127054) (lf 3162371) (lf 1008916274136809488))) (node (node (node (lf 11208351879) (lf 810734797835272222) (lf 11208351879) (lf 11208351879)) (node (lf 135802505322663) (lf 140753864130580) (lf 135802505322663) (lf 135802505322663)) (lf 778315) (lf 3424597)) (node (node (lf 14161207443) (lf 117655261069358) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 17181818990) (lf 1663171) (lf 1663171)) (lf 1990819) (lf 10939662352)) (node (node (lf 119307280507029) (lf 16846274670) (lf 119307280507029) (lf 119307280507029)) (node (lf 119311039013001) (lf 1108019664321953896) (lf 119311039013001) (lf 119311039013001)) (lf 62129856913489) (lf 711652306021711888)) (node (node (lf 57727112241189) (lf 8560027915313891016712) (lf 57727112241189) (lf 57727112241189)) (lf 15101206733) (lf 3178765) (lf 711652307095502872)))) (node (node (node (node (lf 1204359) (lf 810731503327019032) (lf 1204359) (lf 1204359)) (node (lf 11142112669538808283150) (lf 9076734907762302648328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 103367511432038939215151126) (lf 3359007)) (node (node (lf 109960357789828) (lf 900806794409476126) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416639129) (lf 114360350015526) (lf 12416639129) (lf 12416639129)) (lf 6510338135) (lf 3178857)) (node (node (lf 810733705035423876) (lf 7896125307828606435400) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 13490512007) (lf 1153052357631524902) (lf 13490512007) (lf 13490512007)) (lf 7986864231) (lf 1008892084880957468)) (node (node (lf 1279055281468424212) (lf 140754334040102) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 114912724082885) (lf 974903) (lf 810734797835190288))) (node (node (node (lf 2483200005) (lf 810733698323644444) (lf 2483200005) (lf 2483200005)) (node (lf 99517816152213) (lf 1108019658147938316) (lf 99517816152213) (lf 99517816152213)) (lf 9076770979996205891734) (lf 3391797)) (node (node (lf 112710479093899) (lf 98963563118632) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466539) (lf 118760409858116) (lf 1466539) (lf 1466539)) (lf 193520556769360) (lf 3187075)) (node (node (lf 118209782145171) (lf 1130512367248523272) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729259986953) (lf 1153035866970128452) (lf 57729259986953) (lf 57729259986953)) (lf 7047274537) (lf 109955995164712)) (node (node (lf 8191210140077751713934) (lf 1130538760359821392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14027415695) (lf 2056435) (lf 123151745138704))) (node (node (node (lf 2617319431) (lf 7379517370382741323804) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407855654) (lf 16375775252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 729113) (lf 3342663)) (node (node (lf 44531361898505) (lf 900819985864507438) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564831) (lf 17181573200) (lf 1564831) (lf 1564831)) (lf 1892581) (lf 85766403489808)) (node (node (lf 48929945346057) (lf 16845930564) (lf 48929945346057) (lf 48929945346057)) (node (lf 128107132035271) (lf 1108019662040252486) (lf 128107132035271) (lf 128107132035271)) (lf 1941613) (lf 1008916280780783688)) (node (node (lf 30239724216359) (lf 91268592222216) (lf 30239724216359) (lf 30239724216359)) (lf 62127843418185) (lf 3227907) (lf 112157702848528))) (node (node (node (lf 13356032135) (lf 1008893184392364062) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 118757322850326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810643) (lf 3408215)) (node (node (lf 1946361877) (lf 7527172400960118521908) (lf 1946361877) (lf 1946361877)) (node (lf 125907840344261) (lf 6789149506826970382372) (lf 125907840344261) (lf 125907840344261)) (lf 7047258149) (lf 83565971005464)) (node (node (lf 101715094446217) (lf 16846340214) (lf 101715094446217) (lf 101715094446217)) (node (lf 7969930299079227113608) (lf 140753999134838) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1657386792662138960) (lf 819738698689216528)) (node (node (lf 31338833158153) (lf 1153012773199069192) (lf 31338833158153) (lf 31338833158153)) (lf 1728595) (lf 3408145) (lf 711652311524687896)))) (node (node (node (node (lf 1335435) (lf 819738702581776408) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 1099005861554880520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 122610110881991) (lf 3490079)) (node (node (lf 1138699) (lf 963857189192777758) (lf 1138699) (lf 1138699)) (node (lf 499763) (lf 17181229094) (lf 499763) (lf 499763)) (lf 6376054815) (lf 3162479)) (node (node (lf 47832447049751) (lf 8265105227498765598796) (lf 47832447049751) (lf 47832447049751)) (node (lf 14430036103) (lf 1099005864776106040) (lf 14430036103) (lf 14430036103)) (lf 16040927463) (lf 89620801191966)) (node (node (lf 120956816408724) (lf 1130533261190987832) (lf 120956816408724) (lf 120956816408724)) (lf 130306155323589) (lf 135805928259766) (lf 963857187447488528))) (node (node (node (lf 10000343173) (lf 963856087935942684) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025317) (lf 114358739402766) (lf 134702591025317) (lf 134702591025317)) (lf 6510288983) (lf 3359035)) (node (node (lf 13758603405) (lf 100063074762792) (lf 13758603405) (lf 13758603405)) (node (lf 2056347) (lf 17181474884) (lf 2056347) (lf 2056347)) (lf 123709890961617) (lf 3416479)) (node (node (lf 118209782145159) (lf 140747891343368) (lf 118209782145159) (lf 118209782145159)) (node (lf 57730333745221) (lf 1099005865581412420) (lf 57730333745221) (lf 57730333745221)) (lf 62129453998121) (lf 123156241842222)) (node (node (lf 417827) (lf 140754334580840) (lf 417827) (lf 417827)) (lf 16040730767) (lf 3113020) (lf 1008905279020367888))) (node (node (node (lf 2617434119) (lf 7896107269240841109532) (lf 2617434119) (lf 2617434119)) (node (lf 105015777091751) (lf 7674737328758622568468) (lf 105015777091751) (lf 105015777091751)) (lf 123709622509769) (lf 3391821)) (node (node (lf 1225023080250851340) (lf 100063074762798) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 2105529) (lf 17181638744) (lf 2105529) (lf 2105529)) (lf 1876131) (lf 10939121680)) (node (node (lf 48932092846101) (lf 16846028880) (lf 48932092846101) (lf 48932092846101)) (node (lf 128106595147913) (lf 9076843033735778336848) (lf 128106595147913) (lf 128106595147913)) (lf 15906676941) (lf 963882476215304259)) (node (node (lf 88859811120685952352403462) (lf 114358336749576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 62127843418129) (lf 3482023) (lf 5829873772398985314328))) (node (node (node (lf 22541666230281) (lf 918821190502826014) (lf 22541666230281) (lf 22541666230281)) (node (lf 1515577) (lf 7674674279463350894614) (lf 1515577) (lf 1515577)) (lf 1827027) (lf 3391835)) (node (node (lf 3557007381) (lf 8265105214304626065460) (lf 3557007381) (lf 3557007381)) (node (lf 918844288368394372) (lf 8560118002699601379364) (lf 918844288368394372) (lf 918844288368394372)) (lf 15906709733) (lf 918841536568459288)) (node (node (lf 972861642219094152) (lf 828752501791981604) (lf 972861642219094152) (lf 972861642219094152)) (lf 8560262142083443753096) (lf 16443662547) (lf 83570400100368)) (node (node (lf 1400875) (lf 7305793433487435923464) (lf 1400875) (lf 1400875)) (lf 1089988771729391762) (lf 3211543) (lf 918817891967893528)))) (node (node (node (node (lf 1089541) (lf 963853890657894424) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 101164465455116) (lf 16308936883) (lf 16308936883)) (lf 135804250415255) (lf 3309861)) (node (node (lf 11476787339) (lf 112155286683688) (lf 11476787339) (lf 11476787339)) (node (lf 516139) (lf 127555697705016) (lf 516139) (lf 516139)) (lf 15101321375) (lf 3457393)) (node (node (lf 118207768879251) (lf 10402988040) (lf 118207768879251) (lf 118207768879251)) (node (lf 48933166964805) (lf 7674737355146901635140) (lf 48933166964805) (lf 48933166964805)) (lf 16577847527) (lf 918821190502998046)) (node (node (lf 10551816850382935736334) (lf 140754334187576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 130305886822541) (lf 7986815065) (lf 109955994943504))) (node (node (node (lf 11074117765) (lf 900805692213280796) (lf 11074117765) (lf 11074117765)) (node (lf 1098979476296319140) (lf 17181032462) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 53332287348761) (lf 3178821)) (node (node (lf 25840603750411) (lf 963882476215304232) (lf 25840603750411) (lf 25840603750411)) (node (lf 499741) (lf 16376184902) (lf 499741) (lf 499741)) (lf 9445746397716005191888) (lf 3539325)) (node (node (lf 7896026202252887867526) (lf 16845537300) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 48933703852041) (lf 7969930297422576746566) (lf 48933703852041) (lf 48933703852041)) (lf 15638249700) (lf 98966986162228)) (node (node (lf 1466531) (lf 81372987424776) (lf 1466531) (lf 1466531)) (lf 1071978771065159878) (lf 210014640521278) (lf 963870381587218448))) (node (node (node (lf 10134560903) (lf 918820093407363100) (lf 10134560903) (lf 10134560903)) (node (lf 100617327796375) (lf 1153035863748902932) (lf 100617327796375) (lf 100617327796375)) (lf 123159866687640) (lf 3211601)) (node (node (lf 10134659219) (lf 963882476215304238) (lf 10134659219) (lf 10134659219)) (node (lf 614467) (lf 17181769832) (lf 614467) (lf 614467)) (lf 1990891) (lf 117653516083216)) (node (node (lf 10330573028832560988168) (lf 16846225512) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128107668906181) (lf 1153049062452035672) (lf 128107668906181) (lf 128107668906181)) (lf 13503521126143666995246) (lf 1008923970718318659)) (node (node (lf 1035927981061849222) (lf 135249057988616) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 62128917192721) (lf 3178761) (lf 7895909108658213191704))) (node (node (node (lf 79791760605864921497911300) (lf 8264952079822667284510) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3825655849) (lf 91270471270436) (lf 3825655849) (lf 3825655849)) (lf 2056403) (lf 3375457)) (node (node (lf 86321931657349) (lf 7896107283534492270646) (lf 86321931657349) (lf 86321931657349)) (node (lf 1630279) (lf 1153049058962374692) (lf 1630279) (lf 1630279)) (lf 16443613413) (lf 711654507528044572)) (node (node (lf 237595) (lf 1071946881670430756) (lf 237595) (lf 237595)) (lf 1679437) (lf 16309182643) (lf 819740897712504848)) (node (node (lf 1400973) (lf 9076680864566774104072) (lf 1400973) (lf 1400973)) (lf 186922882973716) (lf 3424537) (lf 819738698689396760))))))
set_option maxRecDepth 524288 in
private def p20466 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e41e34c6789f6319a17dc2e300820bea647c41f08c118de3618637054932360a2846097b7146c5ed4c8b8aea1652644cc8700f931e62048c788997132c1824c878bca18ec327830385ba0c0a63cc2dd03d2145463c824b18d132160b88c83806e0232640c1bb177531fe0b1809098fb00dc0454c7b85c60bea63ccc5b060d190623e84790851021632086b100b6021261cc51d06c630e22fac6af0be931de12581d498df0b8c0208c6e98c70144631808098eb0de41e24c738a92154a638c0dd0231311628d82e506a6311262dcc5b0c9931be1cf82f898db0e741c9848497b713ec5ed468d8a220c12133c26104ce0ae2266c6b10d1a1332635c2390b0d02163258b608107318c03e4001810600040424bdb869214f20b2c16517b5319e1718c6697fb2ff42ac4c0b98161902633c04518cd31a60d9851503a9077e28e81de98cf0d7c17d4c658c9a316c0e94c638bca18ec3278b6098c305cc0494b83800a004c5c14c5f83fe0ae262ecbbd0c95316e33e862698b3147c5d0841989be158220ac419082a121262bcbf30d1d2ff626f858088630b941a58bfc885f10bc23b843098ab118c185845e98a7140c5ff4c5185c62e0a627c0810bc719f42f14c4d82d6017c04842738a4a018c18c427184e20a9c1394c4b89f2150a5f1c1b117c5312609f8009011917ae35285ea988f139426c8c45883a0c6234cc009000a04e2312c1b301ba052412581d5023218942fcc6990bf1310e1b58092988312841858428987f126c2604bbb80de2eea61ec49d098930ee1ad8c3989f614f20a0c141148a055454e414182a60564525413d8282003c09e4a6994d230e454281ef153d30e60f981f5150129a64ed89d103e227322c4c379078105460a88a4b153a052453741518b1229140a88a408b13055c0a58a688b0b16242698584833302bc0cc40a1878e0efc05080c8986f15d42c14c35818a0072619c0df02752dfe26784d189a2158210acb7f0429070e0d8802b038530c62ba8ba0985f037c0854c2d813603222cec4a1090916662cc84d90b392e3e0c28b8f090930a62368c28985712742608c2988e20efa264c2e3090e0bf2263c4c908da131a31ac6ad0c69309e171850305f9309624f84c09847026c05c4c218312060c05c4c07837a07e400e464980a2301a2e4c5df0b9219241824c1f802213a260ec0d115952d8628a830585ba0c1217ac2e305e92c6e58d85a516c1306e16e805b060d306610d82b8982f05ac5e14c15808a041a609c1bb0a4613a2608c0e7082a0fda607c52300c20772606c05d013d187630e8c0b8d621782604c6210d1d301e16e830500fe301632486af0bbd1b0636086c30cc524be1a08327125d25064ce82291281300e1fd8c018d72199e356866697ff0b8c1b08bfd80760bea5fdc4e90b5e15ec2424bf989fe160426c856097ef145c29f4bf58d0212aa355c6b90b5617562ea86aa85db0b6c176430185ba0c025f9c6af0c912fc612688b097df06c40e14bed857a16d25f5c5390f492fa616d84ed06660bb25f3c4ff0b012f9624e84c097c708a4277802f03892f6606f810682470b440914bd383020b0c08981a096f316342dd41ab830a06aa087c55116f104260848009021d02560dc80390a0a08dc0e54093812a00140494bc380be024a2e6c04505ed172e00185cd0b952a3e2568a8d8b8228ee5b8867e8bff1ab42ff41e189f60bd2024c04d009e01440248a3b14d62a340dd8be1157a07842938ac10b422a6412c81d883c32f8455e81bb03be078454c82690b422b02536c4ef038528ee068804d009628ec53683b5146128ee068804f009228ec547852917c22f0c0ef8ac704d22a6c2d08acc9477013c025804917b214a45e981df076a2f8451d8a390b4a28d20efc1bb03bd2f4e1728bd283bf09640ef4be1837614740ee409f813e03225efc21b04d92f76022810a97b7037c09f4bd9876a28ca34bc6af0d2d0ec61d683b1084612125ebc507008e0be2322c67d0c892f56358861c97a710741a6831897a3038415c4bc78836166a051c18901451866243837907ce0e8a2edc619095a176c345460f978e183a5e7c52703bd2f360dd81e09797037c09c43eb87d613025e4c48903312f1e361867e978b0edc1de8ab89763060c5d84bc383762eea5e0c18303311a563528694977f15d42c04bbd8d6219025ddc52903bd2ee634a86a50c8519b6361866c976f1ad43404bb58cda1b0c35946738d1219ca5d9c5d50ce12ec62458198975f191433e861e8c17122c3054bad8c821ac43484bab857a16da5d4c69f0ad92e9e28c853c8a8f133c2cb45458a8a133c2a34ba5954a2b4c2d28ada9747176435e4ba18a3e165a34fc6c10d861a6a2ebc5d70d3d2e7e5b886b2973b1b1435a8b9b857616da5ccc0b303312e5e0de8b95837e0ae25c9c37b090918ce29a856e8bbb079c54342518bba18cc1284b918bae17c406b46058d6e18125c7c0e7035518be35b862e971b0b9c1748484971710e45c4c3f107fd2e1e5bb8570831f05fc0c74b858202065a091c185024606aa5c1c50305f52e0630d86218d5e18825bfc5c10d9218b6350862c96fb085434d862b8d8618aa5bdc0df003906b60c281ac96f315b42dc8b778d3a1ad635b86b496eb1b0c3074b738d96185e344861696e31b0c360460b830602dc0cc45d98bb2182a0cbc183032d) (ReplayFast.packedGroup 6 0x18c611586311b131ae42db4d878a6a15c26c2cb870b65360e0808240849f073c12748ff8b1e23fa6c0c49b08b2130a6bfc6c51afb1ad465b4d7b88b22f926bcc55d175135de22c8317024e10ba0c9c3f7032535ce6b986c49aeb0a042c78d53089e35726b9c6b50b652ea65d485c09ae3195c1c64d6f893e048a6b6c62d042135ae21e84ae9ad30b2c2df8b730345359e076818e9acb04544854d638d8a358635a8baa9abf119c1c64b6d8b1e2db26aec5ab1ab717543634d598cce0fea6abc489032d35562c985be9aa70b142c785be8c1318241c54d51973e16fa6a7c5d50d71182632c86088ce719cc365463b8c761af26a6c6b90baa16b26a5c6050bf93526166828f05b1351e2f886149a8b013c1968515010230141834d4382c630ca664c35719912dee01e810a832700f4086818303261212331c06516f5100631c8663080132460338c909a83009469fc5e11a7b2f5433c4d3b894606aa024c0810092000269cc6491a630f5c6984d3786be31ea69ac067189134ce16a82b89a6302141764d138086344a1d5c4f5075534be25181ac9a5b00140e545798af20892695c0430a0a08ec0e5439d873a34a602082f69a4f0d1c63d45078a0e011c17e4d25804e02025e7c02100962f3a691c35918f5348620e834714d9347e11b81ca9a3b141c0238c7a9a370eb420bc4170826121268cc38f0909315e2848c568d1313ec1ad86889a2f0114628468980821a2233ac38d0cb219d268ac34918f50eee1dc83ba9a2713f411ac2350395344627a82ec998713d46614d0f8a22008406886489a1b086c1374d0b9976177a2a1c4fb06be150a684c2711a0f092c4584d0586ca15121a9c51b06a6150a681c06b17c134060ee84cf039608b40fe82b904ae076267fc1fd05711a3601080cb0bcf012c3468c0500f9024603080908b8f171c2f380aa99fb0bb45d6853a99f700c411481c480af015c12581d499f314140e54cf788da10b267ac11f01d133ce27d843099e311dc2604cef838233b665d861a99af335c29d4ceb8a0e072a674cc0f0785339e01d82f699cb017c0b4808a8ba7174c327830898eb128463a4ce397aa09ec0e24ce180c2022a66fc4a50355337601d8363011d33060808ca58916065a1d5c033194a07121d2c3a508e20eaa648c5231799197e66085ce8cbb016464843e3805a0e141f144cb8956174434043e387c6197c32e8bbd17e6132a5eec0df17b9336e10d823c99b3149c0ee4c5d98ba1a325bcc2cf16f113de28b84f697d30e0c5f4425584aa04fa63bc05718ed315e182856718ad335e3478cbb97e62d822e7c02d1975030e2e780c299ab13ec17c447988f21312669c4cf17fd334616881a6999f08740744ccd80c2023a2f5c5191915173e2f585ce999711e426045cb8132172a65ec03b00c632f2664c0630d85331e28b83c2998b13ec63d437b8cf60f0a051c37b014506a625281a899870e1417644cb89960bb2660cbad197f13b429d4cbd8632133c63d4c6998b631a265dc38517d132ce06f8b98992f11dc23e83c098f3127c0d64c658912066a624c52303b92fe624e8588973304ec09f82d116f312940d64a6d8a520c62361c51b06311ade27f85588d63019462446af8a3e325a356c51118c91a9602d8c788d43152c5fc468985c632ca343c035011519f602e808a8cf7145c2a044f789ee14fa33cc1b114d919de24a8b78833f06040cf41a38302068a31ec48b1731071e0d881c6838306c40e041c5836207120c8c17f032106360bf818c834306040d041d78366075a183c2dd060d074e0d981d286130b74184460d8c7a18322f9c63d0be5196e34486868c771a2432d45d38c76174a2f2c63b0bc9193633e864c8cb31a8432c46538d42194a2f8c6a10be118c635686308ba31adc2e842a58d6e0a9232bc6b70cad18e636186388cc31a9433045e98d6217a22e3c6af0b8d11ae33c846a8ceb19ec23546398cea11aa2e8c67708d50a9631c82a48007174400145cf8b9e000a2e3c5c70005174e2e980028d1b01543464c4780da311a65cc173188531a602d8c6884e70b9413941c389e6070a608c2e918212d8602d8b6097c707c45f145cd85c617320f0c2e303c1027e033809e9793060c5e440e9830e03a20edc1bb03b506560c181948337060c0cd41cb8372072a0ecc1bb03b10bde17182f685fb0b8c17e431985ca0c62112c1bf04490fde17483f6835306140d441af830a06ba0d3c185034d32de15f85b685f30b8c17c46258a4a18920efc06b03bd32d60338be097af0b8c5eb4cb387320be2658c58f0efd32be08d801c978705a45e14cad88e20f12655c503086132a61aa82e5083609ca653c46d08e20f02637c50118dd303e0dd8c0e994b089c08546298c7618a263bc1eb18ed328e1bd83a69943094c15c4c9f86f20e9a604cc090a75327601d836118992a3e2488a8e98af315c29d4c9b88fa10ca12dc1bb04b6149c0ed4c9986f20efa0eec1bb03b9066624581988ccb1adc3324c9185ba324264bc4190b2907560d981d498ef06cc2868c7698cb06cc346820d18c9172628585c8979f032c03f426980d606ec1348bce992b142c1824bbb83762eea649c02302aa0202648c409060d19c6206846b0ce21ab433c4bbb84b22eea641c16f190531160368c4487770eec242462585ca01b42138318878f015c31243c38786)) (q (ReplayFast.packedGroup 6 0x23c00380c891ab0f74299856e910f221c46a4e9b8d32017c0454e99892e0b2c6aa81171cd1221e4868e89110d3a5e74b81ef03d229fa74bc9cf03c627325b9cb7303d607a44ed4b73952607d44e7486f9146231c45a886f05822dca74ac2c91ae13a4e269853e845f08bc15c4e918b8a0b6241cc839014e2eba742c1cf1d093a3e58489ef03de2bd271cc4a5035638e40d64e8d83e229fa518c06700d628c2745c58f15d93a261638b728d47017c09f45f38be61a8a743c6650bf93a1613f8a8a9d07003405c4b738aba30d45b98db09d0301e422a81609cff01ac64d4e7d800a076273dc0b70916327a64bcc97085539e64f481e7143539de2c785bc9ceb04fc10e80df047939ce06381ac9b57163c6d54e71851a37fa71cc11b018d0ea61bc83a91c72347248bc3d7122d39be185836e9cdb228c05e886e9cd705b40d54313862610ba734cb730341399e237847d075139265d18e10995f16c40fd82b8986b12647244121824232ba44cc89911d12e465c88614818f031c61a4e6582fa05e402f808e9cc70b1c0d14e61857e2ea40c74e5f8392040c1224d4f889e353a72dc27d1cb5397651a8db51515396e0e78a8a9cb301ac0ee4e578b02090272ac0fd020a0072729c5050b0139466ec81aa913302f444c4e4f855e08fa726c1ab171e04fa5d4c60d1751392e10f82b89c9302f40d14e4789a6133c2cd4e45843e090a719ce33048508b61168cfe9c87005409f4e418b022baa71fc06103b10a8e15182109c7b08b415c4e3b87ca0e9271cc3e5193d38de08b849703412e1e2a883d7170e38d62a885b89c670abc1044e3189420f126bcc2c91af134c61ee8d308b530b142d443e3863a0f8a704c3211c1138be1b48ccc98b7145462d4df38a1a37ca6f1c04f1bc5377e0158dde98af0c9c62b465f8666197a6cec2c91b390c1602883049acf0aec6b3404980420122661c02b1985095607282549c4f12647134d55858a3552710c49d1c41385e24e8e169c230afc0c84d43890e3842688c0331a21349e02f8d429a4301146934b1b80da3482589c2cf18f118f658d85a10b3e2c4a2bcc1830c7908ce11985789c0f140c7034a6d80de29b2715c2cb16ea2dc47154e2d859e373a715c4991c4e06842c58111085938a61e984ac9c4f0b2c2df4e2581de388e15f818e9aab12546aa4e2186f20f9c1e24e1f8a4a108418c4e1d892212aa70dc48f0955386609a8cd09c2f121c1f384be9c2b125c08a81a09c2712ac51d85be9c230de41f383a69c1f13f4104424984920f12706c5db0345382e0538190849330b403483be841f0924107439b87220e6c2424e09804e142c22780810bbe2fcc21c83068af303842bc43ab97aa0eaa703c04505f9381602f80df02c604fa62dc65d18b6015a701c41b0b312ff627f8bfc9bcb12f42e24de180da18946f045018a0237926f0c41d1bc1302660481d299f70f942c44c4f929a256418f8950975f13d40198bae8d5b016c3564c1f806634441bf8bfc97df00cc27a8bee8027004c60f4baf85da2ebc5f7497b8efa054c627861e92ef02d42ac477d89ea33ea3b6c9770eda03bc3be497781ee03c43b2439f8a0201041cf82fc926713b4176492980ce37ea491c92312f625da491c929124624ca6f3c0451bcd265616b897092ef26540f9897692f707d44bd4e018a020bd2491c1f103ea248a4bdc93303de25ea6ffc12902f137f60b1808a9a3f141468f454189fa150230ec61d17c537b62818dec97032e045f7430586460c126fdc189030a0322000c1f5029a00026fcc1e500fd37de12c81d89beb12640d14df389d607b429d4df1857e16e25e9c4991b2e2dcc5e94d0f8652343a352c32d0d4937be0a784091a8935a624c8d689bdb0d6417a4deb8a3a14fa6f2c3591bc90c1e02883069bd308ec0864c138a96304a6f3c1870306041a6f2c39705e9378e0f481590101093612688a69bc3061c15582b1030a04ec0a1816d04d9377e0e1861f0bc601226e6c4931b9931c62028247009a051c6384ddd883609ba6edc52900de07722a6c5b10a9a12126ecc12d026600726ebc2e305ce0e826eac4911b3e28ec2554dd385a2128c09a81aa9ba3136426785869b9f128c09281aa8d1717cc3454dcd8346183e30784aa9b972dc45ba82cb1b62068c2ad80bb0791326e2508c9b079137265948a0d06462d026e3c417078137161f8843b07fd370e08082449b83128418b83c88cdf35f43374dbf89122e126dec52703b503a61fa80e89b7700dc0474db987ce13026dbc29105b136d603381d896cb14d45b24d8d9b1a1ae26d9c55d1b630b2c24c85c09b5f04040ca441989b210622bdc57b07ed1aae3558cb69b5b02946d64da78a6a369a6d6c0eb032936ae2ae85bc9b53111c2544da780ee286a6d2c44f0b55368e22383fe853b0de41d0422b853a08aa207c3f10872103a6c6c66707fd35c624a8d8c97531afc65b469d975215b42338d710d3936862ae810e9b3f12446a946c187e210e42c683ff0d8216fa6a8c497059616346a88cb69b3b15742e04d9b843609022dacb9f0b69363e2c58d8e9b33140463d4d978932354a6a7c5ab1a9e16da31dc63b0711364e2448d929b2b15441c44d939792065c01e80ad01f20072318c2bd0c61364629181da8b53163c2df8d5b0b51363e094842c8cd718343354d8d8b1a16fa6c5c6b31755) (q (ReplayFast.packedGroup 6 0x7b453f4f398aba2a3a747c3df017a38362498e0c99f3127c16781aa846f08dc67c4c5b83c6316a63fc05f006e31fa158c2b1055609aa4f4ce8f03d2078c4f44df980ba023260dc0251bf12a2e28a8c1a95032a0454581e513a11f3e24984ad1476389a1e6cf390f920f343e74f3987b60f544894f099e1236ea1ecc3d907be1f1276dc00f1db53cde22984ae9ca30b3c72842c382260b0c3074f3589523cce5db8cb69b530fa45f24381888e0fc42478da90cfe1a0433286b507f616dc2d9829b070218e2798c2cb1ae13cbe247843d095536366c68baa99a33a7c6684f2d85922bc26c1c2911b0538260288e088333060c0cc4f2b89f237aa6a0c1ed1a81307e27f8c1e9b8f12846e34dcb8932372a360c4950d812a362488a8d09553ca620e8f1e9e4f27ec1998a129e4b08fc68b823c843b03ec10e4f23892612ac33f8b711b6116e62dc86bd0cb63872790c06b1865398e05e8e629e1712842154e4f9c0e393a23bc4771e153c7e036831896072c0c17b4eb39c6627ec7598a129e3b133c18c4cd184d233446de4f1b81c6041a78cc47b09020efa593c33b164d3c5e68e820307493c5672a81969c6738cc598832316893ace1908a049c670cbc19d8b20843b0fd410e4e1397ae0bd42e68503048933d627c84fd047d2cfe24884ac820b041417b4a7b976e16da2c8c59114f52c0e0238e3295ef163c4284af18922384a082c10500820652577c9cf0b0128861348428843b087467a4a1d9d662a02003c007000a03224f9cb3f16a20cbc50549bd9c0e08fa121c037048526ee4de89bb1442032c4eb49bb819a033c4dd49e780c6279601c808e937b28dc50e80d11379183e249860f0341278e4f389f313ca079c0f989e293e7279c0fa81eb13c527964f281ed15dd279e4f389f303c607bc4f149f3960607944f949e795ee2bc40f489e69e27040c07d80c69e23140c2c04e33808201147194f0f863213641fb4125824a116c2154ea380ca019c7514f0d89b2133c2c04f0b88fa0f2272bc2410aea14162828e569c8700347214f09801e00140864ebd879e3af2769ced30d913c1e3628d9c89a32fdc28b84d09e0b36745cf8e3492f7009c4bd4f03813e099a00bc37907ca0e82009c017002613a2762c0151d89039613180e49e0305a40d5457d9dc61a8a151c0390115005600a800f019100660688a288027004c00c80c8844b0ef41db836c81cb03942be8224849f073c13f82a3049d3bfe0ec8e3f00d605d277ec12700ba05ea728c4a31ca13bee1678cde986b0b2461a4bfb8a4a2fea76ec0751d8f16145754e7385963b1c6b84e3189423b747184b8f894a060c5cb848b0af20de45c78e728b0f140c2c34017802e00440644ee5857e3b922bfc57f07ea0892111c22304d932b62368cac9b9f373c2cc4ef9802a002405c4ef7802a02e277ac0f10c610636077818c9de735843084ef186160dd2777c5510d393bb62678560844308841374eeb8aea165a14fcb9b0d7a176415d421789fa072a109c217053e084a774c4f90a7e13642c14d679ace2e6a15dc2bb01ee063a773c0f70c613b964378ba31c6938de1618e369ac7358c6cb4ceb808e33aa6b3c6bd0bb2359a771c009001e022a67cc03f19f13ace7598a9e9dc300fc01e823c9d4f163c7534edf8b1e357276ec3c906160fb276dc005020d3b661208043047d3b5e24c82cb0341333601a8ccc9beb0b2c6fa4ed58a6a3b542db49ef83d627ba76ac44f1a99325e2508c969da7175c2b54e4b8ab636c24e7c5af1c9527364ed89cf03ce2732768c5750a8e1602206c67308193b3e1fa84849ce712945c68e728a0b08f428282409d9b162c2194db785a209b26c1cd83054e36da765c0771a8e034a764c037020d3b1e36586171c293b1603281389d870a2403b8160916b0a0415f88b49d830e0c6884ebf859e06b275ec5330ae1057e144815e93db1ad42db49eb996e1af42ec8e248247129409142a58d6616da107c6110c2a0a94316820e93c727ac4f181f113d93aee7518cd904dd2dce5b989d1151607b454f4eb988ca19941ff4eb787da2b3a34ec3d70592157434e4d4b9a960582611cc2d000a308a741c687006a3a0a75ac0ef031d3ace0f38a8a9d632dc46cb4eaf8b1e16aa6d5c2c11b552b662ae8ad89b8b03bc6e24ead859e0b62755c5230ac13aa615382d89cbb073c72e4e93801a0762443c5191d26165a0c6c0a7031921be15f8e0a80eb01d41698075059a0b3c443886f05aa3aa2734c2cb093239a46d84ea984fe2aa2753c58d12113a961908a029d47086c1354ea1894a3a2e0d58065035939e60828e6d81620652463c08b0d0e00dc0ca48b58b1e353a44cc6b316e2355241cc05f02711fe618581d189420efa0d3c035011901d6748807505160b5c0ed81d91b6a147403581a7147e2b7c43785351131070673c89ee80eb3a4414580751d220b5c4b882d7152e25cc1168a8903ce079456f89e10a8a0da41b18357159e2adc56184f5006634c447481cf121901d6748822705220b5c3fc8a9712e225cc1168a891072278403c80750382186c5f9886f116a3a2c0e881ad094616620e8c8b51d16228c45a81d1118e228c2cc855d080a2b9c18383bd158520e6049831b1072339433e8cdf1cda28fa41cc037006a00ec514819510722ada4cfc99f136e07c44c24e9f8a4e019c0ee4e9d80ba) (ReplayFast.packedGroup 6 0x14ac72985af05663a3c4b5823f1a2e37942c0894f89fe29a47298953128a24844a7895712c600945d6496b8b0a25aa6eec9731262257c49389871bba37944974ddd855a0acc5cfc061182e260a4c3c2b3055a14a47948ddc9307336413781d892f30094026808092eb037c0b18037075524d60fa8e0892572e7c71349259ca624ac49289789257394c0f881eb12e90f1e28683c6924f257c498895b0b4a252a492c1f103ce261a126c9351ca6249449582ad0566249c13681e30499257e4af8e3312d52506729894113053a3e0308c849a0f09ac6834c0b9986302c79d4c1b809e306a4d1c4bd08c524c616b8972925b24c41a08333125924c64d18930934b16bc78849a1934226921d3c3a705ed390672989449163163c4584e338b5e375e27c85809b3f14a47944595899e16525f8c2ad0566162c1368bf09ad7038c0cb4d4b855e08f2697c0f11ebd088e2ba82229a3f10f4578497b83de25ea575c2cd15d52f7e1458bde989f12446ce4b9d87be2e361648f3896572a54572820d1479139624884e489c313846cf4aeb85163432372c1c103ca07cc58642e38dca2a22092c12505c617145754b1d8b022542540c453095529ee193834113ed28ee1f880f11b1926a6085819a92b311b42194955852a29ea2dac5b51b61254658e8b6f0b422da21ecc2951d690f361e683d307b1253619789f88eb33ad40778d4a8cd70a2c16c42bb857619ac1ff4755821606523a6c2eb15591d2668f8ae88e2b14e44ed470b8b1a2e74713470784360a2c12046f384360a2c166826a8dcb27840f28a968da32b5c55b83f914a514f674b8a8089cb0f5425644e1947612a226dc48707ce2f9226ac2cf1a5d102e719832d06860ce459142e9863e0cac4fe42e7866e281a172cedf1aa50b8e26a84e50b01049609284e109aa0b8c17284870912156438587150aa22b241eb86d085cb0b9417384d509ca0ba46eb858112d50ba61718be485cf13542728e4085c70fa4171812505ca1c1c24482e705d2102c25ac49d0909102e1f482e30eaa138426a83e70e9215644d442e589aa13942c0896885c70b94171840a824b0b9417181250dca102e3a684b50816313c4a8831d0de512d617289530642136c4af440b8a7a0b9c17484b5081612cc25c848488170b9426d840a896b0b9c17484b50976121229ec74d05ca2b0c29e831f0de62b5a3a6cb2b05ca0b8c4a78ab7155625341928dd7155d1b9609282e505c61d3426d875915562ac419586e48eb304943ac874d063e1b966be8681095e1b923acc4d509ca16041728abe8e9b04943a682e505c61d64555832715611d6618e833315791d3626d81248a7b0b941718ab7063a2b0a26dc31b09b6135429e472186763a9237bc74d1c451236246886e8c130b1c74743858c7637c2092c1250dca0e1430486f39ece25544ab8dd7159d182637b83850c123d9456284bb15ad182637b8f6512b6256424e8b8c824b1bdc1c281251eca12ba092c609024a1bcc17186810c0a1ad47088df1014a153c71d46098dee182434086050d6a38441c38df08c130e1459f4125870a1bcc7998124891b029c3044125895a123409246f7870a2cac70e86e4824b0b9417484af095a35ac22984930eb21bdc09287209c3b32dc59ec6bd0cb62cfa595cb2b1ec60b8c25a84bb129e25345c64b2b89aa1394171858116551cf659584bd16790e161c2873c9baf12e42598b8c8e7b1354272858105c62aca1c2c3850de635f4340873d1bae10d470e86e48e7b375c1e5845d0e7a27ac37b4dd787960b8c172836d09b6135429f46e5853e1b9239ec4871bad1b9637280750e793d6e2488f331747111c255474f82522e821c2c385070639223a6cba31be11bce37984d509ca0b8c2c08e611eb62b4a379c6f3080a136c26a84e50b0216542c68ae88de710d47b4874d0de61d3c79984aa9ed312543a68f690de711644f586f29ecf12f44b88f669ed312443a74f67897a12c425b89731719375e17382e31bae0e8c2a780a51c9339246f84f6587f239827b1c2e3156d3d861b485449943095c6504f5f905e03bc3f94c8380c2320a760c04b019e0d0403f4a6b809a29aa6e7c4ef0a7529ae012814d03de0202351c1690d4513c66b78dce85db13c4176440b9d822b4456283271575102629c853310e1101e2038a6b08162b02203c409080e29ca7aeca4f1eb70fe45594ec19d822b1c1958ab89d830cf41928abc810b0c740428ec09eb30d8c27d867a9ddb152c77685589eaf0d7c68e4f559bca25ca6fec05f1bf93d4e1a889e69ea3015464a4bad97d22eb42858569197d0bb601682ec9c0b091c2028e049ca7394c4b54f4f8a160c127a6c0510046054c0404f4b9dc6042a7a4c5b11d5508d602182349e8f0d9c0b8809293572fcc18249a98aa2258a497c92f12620cbc4d449a59356269418e89ac8aa715242b1855283af18a40eb4bc78b5e14945e34ddd990237745364f45809a05346924f43804e2fa2643cc8701013d0620f8f3e9ca716bc7294f3f8b5e3cf6293859493470cec4d14c939a16324a634cc6915152fee1728bfa9bd3011c6f44f3b8042034403f42ed870e0bb2692c33b1a4926e62c688d2933b26e42d0899c932716844c949918b4226424d0cf3b064e0ccc4d04f3b93520c844d146b186aa10740b586b093cb01844f24c098a1a302253fc9cd03e6)))) (q (q (ReplayFast.packedGroup 6 0xc9c7a8497d9ca625f24c0ce5313010b067298984841f0b041074a9d9d163932127c2c1049d2a467008b02951b081478b422d9ca608b2541ce531a0129fe7298e3c87b70f6c1ef88bc94ef2b9c1068a3e94ab06f44b989711729290e4f882d515cd27c627184dd0ac1272e22e84c68e67138c26e856109ae06ec27381b90b2e14fc399858f16022c440f38b6a8e671ccc2ae8b648e5b1cac396855d139527364b88b969397165c5b645dd8bba2a52262c4c50e4d26ae22b8da88eb70f541ef875a885b05a40b9842c928f3b4c6d841bf837606f40df8947152e2524699496785ae2a5a4b2c1bd037e25944b382b8921b06ec0dc85fa91db2edc79748d784323bd2444c49315011d361998cfc8333121c0cc401b8376004400d81bf027636dc09f468b891236a22fdca7f139a2a4c0f28a848a27181435a8956898b1b9c05e873888a3157455142a7819627820a4c149139629dc0a98a42829305244e1814d14a905260a4814713e1036606c868b0959090603a87c681730ba44fb400d801a001405c423d89420c2c67d423b84360a3412041a7954e2a742cf8a9e8337325c1e181110ab639a2090c1210f85058627c8bbe8243058409088890e860b2c0cd890d0912065c6df80eb11da2eac36086b312162dc4713858b1aee249a0cdc121111212645d181211112066c33f4161834e12242e28160834f205c0908889034e243446b82c708a6373430780bb02222bc4546858b0ab608346b28c9b1902315454841a7832e205c0b0812111121f0c739890b034e12f42278b9f15a608ec11c8ed11e1a2a0c54e8ad5051216845688c3b18960d3c55783691576144c4ec41a78936065c5e084c108ae02dc48189070b9a0f443a64161847a058440b818d85223b1a0b0c23d04ee0484444818d121a12240cb80eb0f86127426184c5086a0fa4481807902c217ec0cdcb75135506363e181211112124c1538f370d0617fc33f8b7116ea051411e827703060b2c6fa8db11c4e38540d080bb0ab6162c48581111936063418b830b120e240c114848b06f2114403c841702c2285407581a703350a9e09088890f860f541538906935f1a2c06c42a786f20b2c24983cb07b6240c15381a31c2a02ec48584a106161622153c49316ea185c33f86cb1b62156c3fc890b087e12aa11ec1211112235c3e1823d11da3bcc61a423d8242222416c88d70f8602f43058907116e0a9c4d780a5040608f408088171d9630d24d7cbc9121a0f544d74199893a0f9c26241218f861d0c5fa85c50e862fd448681990d021ad4090881708922b5c5d588ed08be22dc26a80771cf219f44f04bf589122f245f881968333048440b874308922fd448385790332254c70d890a97eb048440b84490f860f5425741219c5a242c0908437091e2fd2090c6b5059e1d0c5d588ed170a36bc23681ad0356026c73c8120980f10fc70d4bf199f2264c5894bdd8926398a5e3c30b1e152eb624b84ad0cfe21565b88f30831b12443e183d5095a19fc5ba818d135622220c6c49107aa12b434086b50c0a1d0c0c6885509aa03144a98bab1cf223b25cfc44f1703161456949af921a0dfc24884ad0cfe1a045ba86b5175623b44d588891d5a0a445678817116e0fb4224807715ae0d9c4f049ab986a235a15dc0f70575269e12c8e3e934b00940f2804f170207524d0c089010e00724c9c09b007a04924c8c14712f1261e2a5852109d125ae5668a3d019e277a2e0c4990b81257e30186b312af38446f880a50a9e350a2e0c2cb16ea2dc46fa85c10176156c71049558a4632840ed466389da14242b1838719f90496092866292a704947284945824a3c524a1c1251e2524fe0928e5482430494090492f824a38e2063c125018d24b60928c12924f04946c948ad824a3762454c125180d13a609284e8803b049400e46278a1a013c0f780250c4e07544548281010122a62778ce30bc1189e02784ef03de0094311862717aa178c0e2828701011ac66a08c1a8c93171476e45bb819e19222c9c16d06b237b42308395071e1052289c051064613d428980250b26020414381c51356186a2c9c9ab0bbd09360b38bdc845325cc498895f124e250c1148de5124a394c240847b055a0acc2dd88a90c4a3ca420e826d099e14841e286b1125a348411e89a51282229c12688ad0682164c4d748a98b760ab4159826b178e22a44d2892f135e0ccc4d3492f925e0ccc4c9492f934a2642454c5bb055a0acc1358bc713390e9e6cc83a68b770acc497852b1342314c01d82ad189a09ac4ce85af19a6165a2dcc49115e225542554229845224c44af8943124a11ec15682b31292252c0d685b910d21b2c16584990c2e06840888d068b7324c44af8943124a08a423d82ad1292252c0d68bf11c4e21a2114c93112be250c4928927086a394c11488a911761244255867f16e2252449089451296013c2778bf115e23cb42dd82951812158c2dc48a99262257c4a189250176249c23d82ad1292252c5f88d6912de21a42788c8f035508a602e893112be250c4928927190a394c159823d128a252c49f82291151253e02c8c56928724c449382ad05662e7c49889531bba25cc4af8927129e25044a18f411339250e72982b3047a05d44a188091242051c49f494f9ca60acc11e89870a5616bc6f28583134a253a4a9cddd12e624c44af8927130e) (ReplayFast.packedGroup 6 0x74e01185df0c4231dc5398ae901be381c3058de883870084027831b1e76378c566835915a901c6011804512da01c40fa81f3154e2a0c543407180e2312457240719bb62b0428580690636008c022896d00e22b542d28aa715062a1c6fb8a73029e197460289788363381c574407180a201a41ac8acd18ae343c275807080d3008c017cd1715d1008e0348add00462a9c0e1802f03e206c2017cae9038600bc5608023154e150c0348add14a2314c4ef8d1d065e3d3430e8a86838700bc5608023154e150c0348add14a20c6c1b089df03ea01442e4402f8a860d1c01781b19a3a2a1a017c543005e2ee44ef402f805e008c553806915ba06c454a81d30c4d06c60118aa714a2054c0348add17c6186c2fa8543068e2c6c5368a73080a013406e8119048e3202017c069005e2b72048cddb1529008e0348add004600be28585d31581008e2a1806915ba29444b6896f0a022a5404889df005e008c54380471bb62a0c1018ac100ce01ac51381fd065e28f453989550196051c1bd402f8a86140454a809113be01a456e84ef03e6070c513859318922b940d8802f068e0d645608acd00a2315a0d8c06915ba150c04889df06822b341cc8ded15d100be2808a950a8602444ef859318922b940348add03e6070c5138c6f15c215242b184ef14a200bc0d8872f1b9e1a445ea84cd038a15cc57482270b0d164e0348add03e62944017854300ce01bc51e8ac101062b341ac8b8315d1024601d836102e602420e1c501152a150c5288ae918a6277c0e1868913222f3c5398a311bed070e0348add14a2164c1a085f7159a2f540e1459386360cbc5608bbb190229b46388a728a032ba433d8041144e16ec543806915ba079c28085e713be013c2a18a5112da25bc3448f3b13222b342c98a728d1301a456e8a51005e34fa33dc5bb150e01a456e81e70a02179c4ef804f0a8619ec5138ae90a0631ec1ac8acd1a823cea33dc5bb150e179c4ef8ae900d22b740f38a51005e150c28182fd18f60e641a38acd15821ac40418a3c8bcf2ee42a145018b762a1c2a181d30bce277a0e9c06915ba013c19783411582074c56641c38a86070c28041d380d22b740f38a51005e073433c861b0c42074c1d983b51655179e18d8c608ba714342848a9515ca01bc62445c98b923d322ddc0470e91150e56a806918362b7204ac09515d106ce6558ae880e32e54513406980d201c468281b3198e150a1bdc5e715c906ce27d835281070ca42dd407180d228f427d8a5115aa01c44ef8cf300760d8c33d8ac115ca0b7402a851101061a247178a27152a023c01480990366017c539840701ba174a041ccf309f60d8c1bd407195aa01a4528802302aa01c451e84fb01061a241ad867b17b6289c5728ac1065a1a32041ca3d00e62b344b5833f00fa2f6c560407d809601f42ef8bf316c22f8454a407194a22b540aa802300d228f4025807300e229cc036806b15822a5419687f512d6020a3fac4fb0d120d6c33d8a270d1a2b92038ca5115aa0554011806900e604440bb807315aa0bec5438b8f152a01c40f2851b06921fd461d833f15992e3e51e804b00e614740378c3b1582101c4b5832d19110bee56a8a3d0406289c0658c63085e101c3b9406994a22e3c002805d00d2019c4ef8ac1152a008c17d8a87042e2f2c56a8bdf065a324c6028a8a97970d7c2a24b8f971e2a1c5e58f5715a92f2e5c78a8718c62b045f08a95008e29445e589df00460cb410b8d0b192725b46f18aa705a608b2631c3491a392f2e1b18d1c971f29445c78cb515292e561cf8ae0971f2e3c56083b5034a2b325c7cc8f13be00bc0d28acd172a2f2c1968b8e979707946314b9582aa2e3e6828ad485f7323c4ef81e5004a13ec002806500d229cc5608def1a6e2b52168ccbb158106963588add191e277c0f2802509f625bc64b82fb06920d7c5608ad51bde29cc6498a51008a037c168840518d2351412381451796069417e8b8f020d0b463588add191e277c0f2802505f60d24560835f15aa37bc5398c971926294406f804f12da25bc67d85df1e7602045138145172a30cc09f82d1172d33ee3588add191e277c17d83491582325c65d4c938d622b7464789df03ca2b540278c9285f71ac456e8c8f13be079464b84fb0f3e034417d8a26992f13ec194833f15820d4c56a4c8f80ba3372358c6b1144e081c5708569192e277c67d833d191d33ee02e804103ce1434277853b0d1e32ec5608ce38696023a64bc6b1144e081c570856903ce00941a08df31a7a1a42358cc9713be0d0406886b0992f017464b836118a9334e16b8aec992f00ec0474c8f95aa2ee66298ae892eb2b9434bc3b31599188e1d98ae48a03140457041d58a2a016c4ba86230c9607547028a8a87c307d44ef40318706159c284833307c22fa46888031150e1986528855f9a562ba21f0c5490c7e190c5f986970cc20c042af83e10592347a2a9cc0f15ca2a9c0f88a87040a2b84647836106ce2ad4566838315d234ac528803117d22ee42a94c8f8b4a2b5262acad51837169457682d7154d304e605897b144e30264c98a5097bf01940348406972b05540a78a51132629ca5c5c0f707fd2db6147859896cb0024002813e960703dc5c542e9865a0ba2580c1f51e89154e27585528e430ccc390499f9ca6267a578c0371bf92a8e1668bde930b)) (q (ReplayFast.packedGroup 6 0x2a1c0f98bee809b008456e8001156a00bc5de8ae10ac60bb4513802115ba00944ef88bd03e62a1c11b8ae8809300944ef802115ba000455a8027005e2ef4499837f12da25bc29181db04a6095c0248ae105da317c51340498a961adc574402f804a277c0108add00022ad4325802f03da14bc54a8ddb009100be0108add18aa17840008ab5004a277c0138aed005e0514040804f009a014454a8a731b3e2b02024c305158100be34885e100022ad40108add09da00bc29d850b0a122b040348ae4805f17840108add0a5a0124560806915ca159c017406980022ad401289df004e008456e83bd147a3b0434b40498c96000455a8025060a277a017c9a3159900960108add18aa000455a802115ba009454a8c0f15ca00bc6668a27005a198c57089e5150e0184024402f80422b740178a8703e22a9c0348c6115a901a60128a9500422b740178a8703e22a9c6418096805f00944f28a94804b008456e8025150e00bc0f5805b812a2a9a017c025150e01fc0128a87005e279c560402f80022ad40108add0a1a13b466b8025150e008456e8001156a15a45668f53158200bc5de82ed06f500be02d864b192900960108add0a1a000455a81e7004a2b040178691197e01a457085690ac625d2034c02115ba31540128ac100c601265748c8514a201246308aa68093008456e8001156a2f8c30f8645183d00be0008ab50066008456e81e71a79009602d8001156a008456e8c950066079c69e864a804301244ef802514a200bc0b7809300422a540418a870092277c0348001156a0da41ab8acd15822d843258085177a2b846618106805f00945288083150e01a402489df00422a540008ab5154e078c0388ad5005e0d5c5608c5b03aa29ca017c083150e008454a8aa703c6009452880690092277c63f802e80e3020c5438021152a2a9c0f1804913be0094528803700d20dac626802f9a1229ca012c021152a020c54380690092277c0008ab5004a2a9c0f1877d07f2186c56a8bf306d600bc038402580022ad401280491972277a0a6cc5d15c9020e02489df01062b54055c36b0a89020e330800107f22ad2034c31b0092277c0008ab5005e2b0418e8f61159901260008ab5009202ac5748069154e020c63584d90a7d020e04180978002025c55a4107840e289a041c021152a013c0008ab515aa020c54381e51a0a2b346058a2701560d4c5608085040e2b82055c4f915d1020e56a84fd06a62b0427e8021152a013c0008ab5040634145138acd01a22fdc57283e30aca14fc57084d917ce2ba2034c08300d22a1c0008ab506360c8c560851b0a81020e0108a9503d2013c0008ab5004e020c31f86470bca378c0408ad5029a29cc62282d0812f0fe4528408380d22a1c0008ab50406289c176807f840a2b82034c021152a07a40008ab500d2178403ecbd517dd01c65b08ac080d3008454a804f00022ad4034897b14a207a413b802700e6378c535808100fe2b54539814501be31145608071159a25ac609800b00360eac202864b151501c60108a9500022ad427a836519da07141138ae91ba2312a034c001156a012618d8323158200be28d8c4b15d100961fc8ad48047303c57240219e562ba2000c00113be009456e802118722a52010c023004a2b746338ad50002277c1b180211582073402d851518fe29cc2038c8f1eb22cac049816f06122a9c327824b03ad009600089df00462bc400089df00d20d740108049004a33a454a4025804200044ef806906c22b542038a73005e193c3148025150e0c6c560802303ce31dc6348aa7048e2ba40b78239052501260128a8700422b0400089df00d20d7456684ef0046011402e86b1152a022c5788c0f02de29cc5728553129d00be00089df00d20d8456a831b00422b0428580230cba2bc453940258abe008a010c0010366277a000c00115ba0094543802118c62b02010c02300022b740128a871a262a9c022802f14e6340c54a81e918ce2b540ac81b9065a01c451e8993024a289c04b8021009217842f48d1d0a0e0d6c1bf8acd01a202aa038c025150e000456e8023005e29cc6818a950a2a319c56a832d1a262a9c0f486ad15ca145c1018c3b144e2b340108082805f008c0008add18ce2b540128a871a262a9c0ac8073022205ec0178ac10d4a2a545f0806705f500be011800115ba0d2401740258046000456e84fb008a009468a8ac0804b0094011800115ba319c56a8073065a01c40f281ef152a2a9c65a851d03be28f461d8a7312d6053c5c7807c80e3008c0008add18ce2b54196805105fe00940388a73080e053c643407180e22a54011800115ba319c56a832d004a01cc0ef806b154e05645748d1706b632d451e896b00f901c6011800115ba13ec0228071159a0d6c63d4071804a008c0008add18ce2b546f7851514e6020c51e80650349000601181b103862a546ed8ac100d20c6c039802305de041c56681d3150e01c411a806700d62a9c51e896b14e62614602800083a7070c54a8ddb1582142c0f98025010628f40338070820f01a418d802306b20e641cb8ad5144e2b840838a8703e6377c0a2814f03a629ca083c395073201a41ac82ef03862a540398023008a01c411a800f00d605ec5e081068387334c0e141d3808a0e641ca8bc117b1070e0f6806906362a9c3138a8703a6070c1bdc203144d) (q (ReplayFast.packedGroup 6 0x2440dc82ad035604940cb41b9830635ac24241b3848223ca0d8c49d07ce32620d2c1a501e203dc3ee41a5908e03bc404400b8016264a0cec00b13410566005898682a7002c5f8414d80162fd2092c00b0249041e0058952818f002c4a240c38016250a04cc00b127d025e0058bfa812b002c49740918016031a042c00b1159020e005892680ff002c274401d8016007203ec46d035501c6164821480df0f4c79c4069888e373202dce350d662dc46d9405993d22c2457d81e513e9013e544804d95be079c54b404b83c62c32019cb191612079c57d402f8dca070457a81ed15fd004e2c7800080231634000400b8066137426b800b0022004c15f82bd0e221cfc305873100961d8c6df808b0a7e2432009c03309c6137426b84e7005e06141558013098a0162017c033037600bc5cb8e41129224c44a581e30e6100be019802f09c6137426b81bb09ce0b4c16682cf14861d0c0098727098a1ce40c08c35146628d4105820e809700bc3ad84d709c6156401981bd037206fc24884ad0d0a17c41048739014a035c164820d151d01260888ecc8067013427184dd0ac200cc395855d12c900ce0268069172e11ec02780330452120423984e309ba15840dd8049124a00c4025805b0aa21594037855d0e6901be240847b08e60f941df83a117b626b2025c4e309ae06ec0dc8559040e0f941d183bf17b60d2c4f1404985ae0122019c7190e2e00cc16b804a80d3013c0268995030a1c5c019871880b725f44c481e3132d013e0ce804d005e138c26e84d709ce004c02780bd00b324ec49e8b9680af11746d4404f89c6135c0dd81bd0372295416b804f0e6e0f7c24984ad0d021a1435a85f10e5614f403980db014a08242a785591be2182c380404f89c6137426b85611c42156439a855112c625845cb404d89ce137416689f105aa1ccc396402f805e0b4c16b86d5139a012e26e84d70376263c16081e70a7e26da024c1bb001606145cb847b131e0b040d581e519ca24e2017c6e7005e0b5436a86d70067138c26e81bb037215842ae8031172e26644c581e312fd00c64c0899b03c62632017c6e703760b644f882cd0db21b5c2ae8b0f039e1b52013ca3f054e28a2012c457187d008e132825f0571006e0298099018500060008ab500422b7400d832106660cec5608acd13be008c6ed8f530bb9008e0108add00022ad400d833b13be0ccc56683211582008c7a98a868047334c553801b00022ad40108add06662b341908ac100e20cdc56a833b13be008c0b5817114e629445f1861b0c42015c048402399a62a9c00d831b00022ad40108add06662b341908ac100e20cec4ef8063066e2b546ed8a95190a0234528800917c6186c310805714e610741da8b988037000455a802115ba008c4ef8031159a006c2f08bbd1e86173c0838ae08037334c55380210002008c012803106e22ad44ef8add160229cc00d804f152a14a472c401b80420094000802300620dc41bb89df19a62a9c55a8add160229cc20e8027005e2b347608a3d01023cec0a28153144e006c60440318046277c017802500022ad40108add07d200c42ef8bf31e9e2b041a6830b15aa111c21c88c28063008c4ef802f004a008456e8001156a00c41a683b506160c3c56a8a3d00960fe46928a51028a053c6598a728063000455a802313be009c017802115ba2b04028850b192a192c3268bd50d2600c451e8bcf144e19e403440318046277c5ea802f00422b740008ab5197e0edc0264023805e000455a802115ba13b40188ae100922b342b4838300461d3432f803300d2289a011c02115ba14342848023152900c61028a8700622b94574854b00022ad401784ff0ab20dfc5d7403180022ad41028a87005e008456e84ed0a1200c429d807d0d210126012802100b22b72018c02115ba016c012402f805e2b84018804913bd016e2b38acd00b30d9c62a403180422b740f98030809300bc5708049152a00940108add00022ad4030805b150e07c45538c5506aa0d9c0b98ac1159a1a1c5138cc30c7e2fcc64a89a700b229ca02dc02f00fd01260108add03ce00c61028a86805f008456e802f152a07b40f381eb13be016c543402f804a000455a802115ba00bc54381f313be3154607835506ce2b945608031159900be012804900022ad40108add09da25b40178c4915ca158c541803f144e0bb41c386430d2a31ca024c02115ba2a9c2a983e0805f008456e8001156a25b44b7806700c201bc51e89df158207d4553820303fa289c4aa814d05d900960008ab5009200944ef8ae9005e2ef40418ae105da289c45e802115ba07d40f98aa7046e2a1a041cae900422b740008ab5004a277c013802f177a24cc1bf8bfc80e3008456e85090c4501a61018a868093008456e8001156a00944ef8027005e2ef40248acd0ace2fa45728ae10d422ba2024c02115ba0124560802513be00bc5ea83b3009b2b942b1806915c101260108add00022ad401289df004e00bc5de893306fe13b42858049152a07b47048ad500e232fc041804d1599020e0138d38809b013457640718a160144347869317e6178c1838d25080a3232024c02115ba000455a802513be009c0178bbd12660dfc0248aa7126a2b545748aed17fa2b847a18acd009b12f41f6404980922b9401289df005e2f54026806980422b740008ab5040a) (ReplayFast.packedGroup 6 0x36941728eb90d510a962a885b284af095c40e806f08be113c03a8b8084af111c22f85c515ad08de4018e89103d079643c8b9d112d077e2c78884835336d40ec806b035106465758f21154501be0c8879700de1eb40a687850fa6077c36281e50ee635bc6d587be83cb06443cb806f029a27ac3c2406f80de12443e8406f83221e5c03787d103ca05343c241e580de1f443e987ad03be3c1a037c1e50c161eb43e582c900de1f4a108c5b7176e2e8a0f7cd7f189d07967ad878483bf0afc30286b51c6a255c3e541918f5a1f4c6d986c50d6a06445d587b483231b743e987ad0aba39a46d986c50c0a1ad436586171bea030405f81910f0a044432d86c90c5a1264165860b0f9638d471482990fa208446df81cd0ee61bcc08987be8323026c15f8e23032238d406e80290b8d03ce6be81da80a73b5c6fa809b00a6359c5cd8e610d7a037407985d9023238442e585f683b718443628e271dae162c0eac11115d5074622d842e8303140c17a409b8302124404d82e105be05fc22384ca8303026c0ea829f0e7601d4371415d86160de41f281d0813705740ea809b03021be204dc44f013506060ae81d50e1e026c21a82e105be10e43af8e2d0e4a060424c82370ba203ac36281971b2e389c237846d1b1e1d020d7c2cf09460a9426a40b3894602140d740af815e02cc00e41b9862e3c2a0aec4470135041e06281b88137026c24881da8137095c0ef81d50ebe026c08381d51c5a374c37c82810e81026e0ea809b020f07bc392409b83aa128c04d80eb1c5a0b3c37c81ab02220794743815c8137128c16d82dd09aa0b3c0ca809b0356041c0208aaf083a2aaa152c00b03550a8673c809085370fd409680fd199d095e0ea870f09220b8416f825703be1c340ea870f0dfe374c6ea870284cb0b3c04a42578302132a120c8ed175508e62c68238842b08541a3834b0692284a10ac215140a0d7c503421586c20d8c5a241db8956099434041d583b60754120874b08960d640f78214848310e40efc1df0542090211cc2870b550856386814d0e45077e17082dd05be12542c6867083b7076c11c81de83b7076c0ef84350d9e05340f786d283cb0b6c17083fc83b7077c22c8435042a095c0f281db05361bd20edc1df086a0a9433481da854b079412b81df08b210d416d82df0ca61964176838b014a029c5e486ea83cb095c10a81df08b210d40ea82db05be1d1c37881e503b61c14334837b1791095e10a81d5054a1d1c12b8752854b0f441ee875c84a717044af421583be10d410a860b03be116421a81d50dd61c14129829b85da1944132c66503b5094e0ea860b0e0a0f74389420f862e02320efc1df0912065c0a6820f04ca094c153426583be12240cb814d041e0a940ea829b0e3a0e0c13283528537126c0ef848909820a940cb814d041e0f2c5e480a505c20b7c0c084990aa219d2129c1df03aa0a941bf82db1b7e0bec2c28ab2841f03ac3948305030208da0efc2a5070a0e540ef82a5070a0dfc16d81d5070e0e5417082df0d9e1544107826507120a6c37586551c5a18e424c8252872b1ba438982db05be12321c3c385054a075438281df0ea50e1615281d504ae0e141e88752870b0a940ea82570dd10c1624c8728854b0a94182426585b60b740a2845504c90a9626d81d50e8e14cc15281d508961d1a152c2db05ba0a921c1c2bd041d0dee32c80a507150d66225821486a71bb46df871a869b121c6dc434580823142184c22909090c1626d875c85f717346948c6484cb01e44ec8aaf04ca2aea176c2db05ba01e41a242d18b320002160c2f705ea001478e42a783aa0b6c16e86db0d9a14cc22a82a5955e2b445ed8aba84cb00ec031808c84af0f3c1eb86da83bf0b6c16f81de84a70b6c16f871d0e3e1bfc1e781de849712245e4800b032d090617082dd0b1a35c424a840c841f0b6c16f83d70aa218ec71a41d788de3c2a0eac1d703aa083c10a8439089e1b7c71686cc83af075c0ea86d2841f075c0ea86d303aa053436741e585b60b840f2420b8c0a21ba0eac3e903aa05fc15f820b093e08e41068c2508de11c41078495049609043ab8dd3188231643fc424b8ec20854716844f0df908e621a821483cb0794712421585b60b846018cb68417075c16d82e1196e1ae433383fb086a136c38f82410e5107560ea82a108d20a6c2db86b316e219b4125814d19f2044410a8d530e1a04d438141d583ae075437f8489004a08e439141d585ba053467c825303aa1254386820b08ae009409a8b47185211bc6188c4084a710e4227870d1c5a1baa125c1d70dfe12240128d710e45090616d82df07ae077a11cc4950872075210ac2e105ba1634208419b833602ec0d18d690c2e162c3658e4b07d20c2c32087f883af075c26d8214846f0b6c17082df080108560eb8da9091212640c082db05c20b7c31c86030caa1acc10a82370d9e1c4c1eb8d94846f0afc4378e350dd1085638482bf041f0b8416f86390549083624383ea84170c2c38641f38aa237c20f7c181093207520f2cd590c0d077e2a8838483370c2c0cd41db85b60b841fd41d7893210d40c081d585b60b8416f8d5908d5074e58c8a1b03d22c320e2c3e717f1070e2248bab1b1a1af4232865b150107062b7869f1b6106fe01d8363198906f61138585154906ee29a82890b5906e625283790916))))) (q (q (q (ReplayFast.packedGroup 6 0x2061cb808087c70f6c1f0c3ab059638321c1c4a118ea16245bf841900c610c40ac8383011d02061d581e5105a020444f43cd830e2f420eccc811b6a36440ec8dbd1cfd0eae4328b8d10e10e5645281e510e1070e1cb839503850e8e23f857f0571008e5b98a691bb6394c0fe80230865083e5e3820f1e15070e3f881c311350e8609788a900450e561ca8b8d0ff50e5e1ef83d511810e560e18b8d115d0e3622d8bc687170d0c19b89f8870b0e1456f438987a62e321c3c2f50a062a421c2c32115850e0e05a83a4860704243b68a528603129c1c1405586062d841808055152e144451f8c9115cd0e0e1e68eb686ff061c7674359807601140bb43079472032c511430597ae13ec4f142ed826e04bc00e42e188de33da11bc111046d0b1e2ab855500fd095e12b81d2854326bc257429b995e1562117ce53045d09fe6e48721129a2c7a13dc46f07ea26a20e1c0f10385093e23b8f0a823f049c08f4095815a025211bc55b1935082e23783f51782065c058810a839f116c0e0c44715ad06b62c7824e833f111c0cf411f823e00720cfc3d30aa216cc35c86bb0d7a199c32c865b0952119c232838d1b5a368a0c9c27911ad054e14d82a08237003c002810a81ff00dc7a540f9888e113c40e40c3801e0c62010c5eb00410256058801c808f086413d8ee6807f163c4594035807605f200ac03501f2011c00a803f00de121c02b8253196e2ddc1bf40518b320144000403f808e00d42438015030a127c1678cf91d16046c01f822906f212141fb8f0f083206c201fc45d041900d607c806f006a064c07f83d711be082c4484035808e00541678b131ade13c401a88e71216163c6da88c504fe073c58882d7160d00d60378047162602ec00a80f9033e35bc6da80c3059e13c467c849f012a00d40b68f0102a600fc16b802f098e0fa42a241538b0a32dc3598b710382029c16d8051145d00d61678047002a02540378b130176067c6b78db501f206b40a98203006906b62c28cb70d662dc40d681c191be36ac48241ad857e029c5c38a2d03d628aa061cb13017635bc16782911b6a067c04a80c31cbe07246a58bfd041200d601a817d13c611742a2419f91420b6c45f419391ce082c44b40ff857e03fc744835881ff21e46d0889081f3011c00a806f01fe067c07c88411052121c02b88570382218a07cc0151aae03e45e48dbf090e12741f3837900ae092411484190325067e0a68d6f1082218c428855d15ee36ac36386c90c6a18b4127883681ff011c037819f01fe210442e8829017a0b6c43140ff808e00546df858500de355c07f8bc9014a1224170805705ee06b448c891507a2112c175873d166506b624c81ad11be243c0e0c55d0a660f740e041ad8aa20f5c6bc8d850a66236a0cfc14d10ba0bb44314069815e2ec2023c047002a06b403780691dba2474037807511ee225447280bd058e182c4308b9b1cc21acc35c80eb16ea17540cf8111046e0a3c0bc88c3086a0bbe29a82850b5908de472890904f60b5c72e88c280d301bc11b88e7112e0b1c05e8068846f01bc305823707be387212bc1f513dd08de12b8862835b005403785c5059e025400f8009094a06ac0d68123028a02d416c8db514521a8c735896713c22b5c0688acf07ca0ed42a28ac315be07b46a240518b1e26e2023c06f008e2474473891907aa014444b81e58926176c5ee405180de24740288863010321bc302868109c9014616782ef0029011e0378237008e19240f286091142182446f85350aa23612023c06f046e00540a282cf0b8a2b3c2528123012a0fb40d68e8b0356166400f831b01120edc1da800113c22b9c561850f060e014432785e501023ab46da816d02ca0b8c02386d085df084c04a42df820205e20f2c1e51129095e4208609105108de1ef8916842703fc73640d78126278a04dc2ef0539006e04d801a8007026c0014015802a01bc12b8803103e035c10982370fd9084e18287df093e2c4c05d82df0aba0b241068435196e1acc35c8b710c56199c6ce8dab0b7a084c23288150b1607345c58aa31015035e401806f10320c143ef855107ae035c3f68b1301760b6a06bc0a701ad0c160a687ed017a207c2ae810f0c16206200ac01506090dfe43c8897111a157446a437b9a86366430c420b986a3a24308820b12310c164f5830486b3239c77288de86a708a41dd430590c6095c1a98359060a01ba1acc2570332136c1bc8cf9093e0614243846106b210643578c11090a15342b085171e1a26cc16b899c86b30f9c24381b1068e0a74103861886a7218c037885d05da0c164148e8910810bb658980bb10820b6e2ae810f8aa20f5c087856d05320a545be401585b6182c00a42df88c2136a00ac01504ad035604985450e2900560378bc9014a0b846ab80eb091203541f48da9086a2f4c00a82df11ce30d403786130bfe3b0c46242df9d120f5c46f401580de2f2405282e11aae005405e88e711be154416f4015807a37d451b8d690c2e0054005858b0d96042c5758db111a6157409040d59792029417082ed00f203541ee83d11231035606a80bd11ce237c2a880db0be63af206acdf51a8e0352176c9151d12236a172cb911be90b8644b88911dde21e216fcac917fa2b2a16ecab7097a2aba06bc0bd01ae17b42f78b750cae357c73142db829a095a153c58f0502) (ReplayFast.packedGroup 6 0x2d41788039074a13dc1b6843505420f7c027802a804f008c00c815d047a34d418583e5080e11a421a80271d5a2b3c1ef802f0056278455481e9152d00be2ad8e7b040a13dc4f18f2310e100ae3fd89eb1075009e169896713c203445678ac30406081c05a83df0a2a2a241718ae307d61fec43884f305862692011c01906f21284013840d0046303c6ed83c8804700ac01380230a8a101c202802f02e205ac56f8aa9152e294c53a81eb078d00be0158027081a008c00c860b1c5a15142038383079600bc0198205009500be59f86810d6a0eac0f2846a8057008c203818c804f0064011860b080e38b42a28027005e00ac0338e9f03ba3c344a8402f880e006401180271c5a1514147897100b207641e583da804f182c7168027005635240ec402b8a8a055a013ce2d0a8a0a3c56f8a3f13c207644b381ed019e0ff42044023880e129c23181c0803f0fcc217401980aa101c250802301760064206805d0616007c7168c0d019202840c48369019635246da802715be028c554401f80460064206830b00ba0154203808b0546001c01b82cf1ba60b64149801f06d63d843fc86410a3200aa00fc023003201740458007059e101c15182d91ba60a4c1138687003d00ae2cb8eeb1c89007e56f8a8909de00aa00cc019003e008c65a8e2d000e02ec203802e803f006471680230176101c2538027003e0a3c6da8adf13c207b454b401f800e12840e9899f1b6a019c49484551bb63c0c1d081d107d9006601180bb080e006465a801f000e00be4b889e1152e009c0f482e3155207f410b82d314fd009e1cb83e0803f00642a2830b0636008c65a8407059e374c1f582d90526007c11381c9152e2b0c1718cef151100660118407004e00bc611897113c2006402c402f8046101c1678dd307d60b646da801f052607242fd830115be259c544831b061619e46768ac2804f008c2038183004e00bc1e58059817625cc4f08adf07c207b40fa8a97155236d404f8ca0805f101c011802709421154180808106160dc428385fa804f3ab46e981530525008e02a84070942129c718847d0046151418583c307960da41b28f0b085209a428c853f09a613f42cb8e1904ba01641ca402380aa129c718837d08fa008c01380e907da022408f838c804f008c02a84a71c6211f420384a101263b8c18583c306ce3c2c21484d510720b3412e82d8804701542538e310902120c23e840709aa03341e583ad046e009c10181ff094200bc0ec8ca104ce008a074c055019b101c1e1830b0601015602a83bd076e03a47168007019a103402e8c0d185a070c5fb84f71c1d070e22d836d16fe0bf2065c28f05220b4c0b480ca819b01541db83bd01d203340cec45b08d103a602a83bd076e02ec2688b7f01d201cc049867d000e00ec6e9836d086a0fec15040e9880e03341b882fd00820342066c407060102061cb8ace80ab02047168b7f17ee033402a8203001a312407440cd96fe2fdc20c80811c5a101c1098d490b0207646c181cb01d1032e1d1838c81032dfc5fb808100aa080c0068c49033901565bf8bf700aa0b3c16682d303b2101c5548301147e2b7c54b8a29061607ac066823680ab2dfc203805505b225c451f8a29045a072c065803913c101565bf8bf708320154104892d033b1354074408196fe2fdc25080551d7e020416681d91dda067410180e8833b128475f81950412010c10781ca8103128475f818316fe2fdc20c8055080e020410180e903b23d2465082671832160c4a840e9880e2a24180804d06160e5c11b408183062dfc5fb8eed0412394c15c80e9010207646ed826104be1232074c235032902060c18e53057210645bf8081043608c45d089508103072c01c81d303850156154805503fe07e4157840705b228a41808a3f019627840b7816901d2067202ac1fd040207fc0fd84071d5602041138b7f0ac22fdc28f8aa315c600ac2758ade805710145148a89060200ac18d830b038e2b0c30d8bf300a9083e2038195178239e45148301147e11bc1fc80cb13c23a6c7a3820e810307f40fd840716fe15845fb83150a3e135413a8a89009a020213ac1fd03fe07e415482af080e09ec13a8137025e065418088c7003a01141b885fb0796104213dc4a103fa07fc203829304f613141cb841084f710bc214869904f5131602c8c43006512360ec8c9b1a1a31245bf8d2c88ef0d9c1b28b7288d732dc4164237892212b433f8b7516e208da1cacb3d072908de1d587cf1dae36c42c58236872b0e5423581e5054a227a235c2a510d511a61ba836f09f62fda233c5071c9d11566ed8d3500ce0282218c4d30a8d02ce70c8e7d0165104624884ad0d021ad45d5889b03ca219a206ce9d1c5a024a204c89d03ca21a2203c4a70b8910062d0800087fb10240f2853311490fee1ef83d51baa241a1f9c3f30b2d0fe61858ca682731a64006813887d712840d5812d01210f6e54685fb07b62b3a09ccef702710d8e1b1805d185a0e921f1ca1d07c607ac74643e3950a078c54942578076309a051c1eb152d012e0fe820313ce347401c8e670146047c78540338066012c0f581f115e9055e0ab81d383a6095c4fa81ed1611055e1ed849107c60eac25680bd0d0235f4416404b80962bfa068c9e11452034456740d9892203641ef883b10e235fc6d84141828226fc4e8815713b1)) (q (ReplayFast.packedGroup 6 0x8ac0d685c51a9101d600c8074835b06b400c80750f323a643e041ad803223ac74c887e8247101409181ac846f355c07582c90d8108ae11b822a848303ac0f642379aae08c6075823084570064324822a84630fc421c8d8c845700643ea8bab08721ae42ea82ef0f4508862bb83f681b308e435386a916e218bc11585be81430de42ce401981b2006405040119916004200cc241003108466b3878883e3017c09d41d588da2f0208cc4050231031e69480c6838f10d411b41c39ca633fa0ddc0191195014e6b18052803f128400f419f916200020cec5c51d8d055e5d58c01080504865ec8d9a81533acc054840b05d20b9a08bc3291689041e1b483a481d300e412140d180d62f3200fc01f0855013608b859080330064026887302ae028200cc04d01a203a40508f2f0cfe2dd471b868100320a446be81211e5e1a04332843d092608440838b89052a086c075860f1cae0752090ccc102be04840cf88d082bf2e14239810103060a44166821b19fe336a074c0e9014238741c08823198221da083c1071081055e42a867f1e5d041e74c883c81d31e341ef887a81a3013406881c701421f9c3b581f11759034606880190142088424780e90ed6201c3ed83df1e6903a607480d100320884050811511121a0434185ff1afa1dec0af882c81d3034400c87e701d21e32068c01901423294110848f01d612ac34086651711013606c804d1c5a048c028404d81b2013446687a707be1ff42298f370d0617540dd889a809b03640838019038e2004401876b01a2123c21e804d09521ffc33f868105162dc430282311ae206743ed410782ae1dac403849107be041c3ed8f330959055e00c860b014203a40e1877a81d3088412880a10d0617540ab86810c0a19fc5b880e884a312bc1ef8c0711cd036606c80a0820f12942bc81071d7d08f61408eae84630b3c2528ebf03563a2c0628099032a080c66d8e74835f122c0cb81af1781036621e80d88443112421b880283e30f7c1ea881a823b047411041eb846e08c20f3c009000a050a0f1c1e703d607c40f18b0a83d72bf40f58af283cf2c5457c81e7160908de11b838b017108de198833d067e27f20a7ca4b1482053c4df4235941a27cc1958a0284633c9c505422f808a0be210bc06d0275083e06f8c1481f3051407c40c79c02031a105c28b043633d429f8deb0a322a8a0fdca9f09a211420fcc29704a103e622280f883ef35b436441f58b1a357474a41ad8b323a9c00041038aba06b46d540fb81f6040c00e41b787e210e415d41b5836a06dc31b41e587d207920f7c4950b1a103c5da85b6819b0b2c06641ed85961b020f4c4950b1a19bc20741e5861630a401241d388ae0db2033c4a300cd06b6364862d0d8e18d40d641d18ce6103a0e7cc3d09860ebc20a41cb8aba15aa087c3e908ae39ba063c507041102e65948b5106722832054ceb3081602e2038c3770a360dba018c07100621712038c0311dba1dd2018c0a91036031c3f58185059e2c4c67c80bb021e20042ae82d70fee072c6e98819092a1634038800103ee3344357826300620ae20e5c7f71002204c6da8e84821f02a406387eb10022c4c40d855d039e2b9c1db8acf0ad2134456f40c78ee2206c7448800815302a43bb810f09122f240a680ad0fde201c05e8c351ad2184430b858b0d6a1b2c5d58e950b1e203c40f8817018e04dc575410f8eee1f8c5d4886e81531544054810f1792053405287670d3a1f9a087c0a9039615740e88ee5021e1f5c05d8b1283a31d943b382bf03e633e478286b3092a2dc40378dab026a1dba0e7cae31dda2b9a0e5c76b1dca1f6a054c55101522f2405281cb07ae1a7415286bb0bae361c3f841cb8aa21dac6b98db2815302a43ed8e890ec902a677284990aa20afc0f98e491e0a1acc35e80a90dde2dd42ec8ed71bea006c71141c7814210fc2c685b883873ccc60341c18516336a0afc07702bd067614a8e0a831b07f46a5415d915208ba0accc2f0442042a0abc845037620b20a9c599002103a61ec8d7081b31634796405397361acc5ba805281a30f4c1ea87b080932dc45ba84a11b963b5c713847d0091033616487e68097106402540cb85220b7a064c2cd183102ce21d8a3a8147122402b40a18032005204fc34b1979021602e868681030514697401b81ba006a033c0850355013624884e080972dfc0ac40279902009c78540339b6a00ca017c63d16b500ae53b8a96803301342038d49003200bc0e78545088e2b7c29a802a805f012c305802e80ab10a40948886805f1e94017879c809f0b34335404d880e006402681d9059a0b64033828b04160c0a026c4070032129c223804f15ae118c02682cd05b20a2c763404d880e2b5c0268acf08ee0204149404d803200ac203805502ba134456f804d0ad22a241028ae2810325c41b382d3045a0b8a033c1d90942376c12d8259086501660848a4e80ab375401583d30f79013e3d2876913d61de4305819f0f41012e3d2879d07121e82019ce191d2602ca017c1ef0ef100ae6ea87c2804f32045104023942229e40a38a5e8033008c00c815d047a34d405d855b06160f9420380271c5a182c22d819d00e630340438dfb185a032c015841901b200cc10283a908de0e343a78c40805713dc1b14027804600640ae823d1a6a02ec18583e5080e009c039867d0c16) (q (ReplayFast.packedGroup 6 0x3a544714113808e0064089890702ba224c00588b510bd05760898907008e2f4c00c4113859a05fc12f8dd31126086c0898047003203cc42f81831792113c4ad8c5e8227044c12f8457122610d40bf80470032063444984991aea241c10d804f02ba12f43798aeb0b16106c72b8e2701d63a3c36286c70cca175420187210b4d057620f8aa3026e086c0cb8ed91b36057411f41979e1a07720c6c25f086a011c00c8cf91ba6044409889068227097c21a817f008e00641458907026204440898cf9112505fe0ab80470032063412f808d02fe217c6ab80eb050e065c4898e811ac217f20cbc0470032097c0888cf91126045448c82cb024906360c68893011a0af476b89ed0c210636046800b10be05fe02381079ace0062023c25f008e02346df885f020e241c6b780f31125041e12f8047011a36fc0bf885e808f089c023804910bd011e113818d020e011a0c6c08d050a2302083c28f020d011e023890682ff0afc65b86b3035a2dc448c8d971c5a224a0abc1570f3605fc3bb82f919f204440c6844f02621f0a0c6c1570f36374c037858d02fe1ddc22281570f36002c3c486ab05121e920bfc1570f36002c3c482f919f2044471681e900dd055e0ab8777031a089c0bf80490f11055e0ab806f016606320abc18d05f2065c0a282270422355c5e480eb007a06840cd843508ae161425e87c91596055c2a2833315b506861fa810a83370be424d818d1c56362a0cbc18d032b089c763418d832a1f0c04682f917a605fc0c68776832b1e94166808d0516086c17c80f30f12060c2448b8517921ddc144894b18bd05761668aeb026e04bc176818902b906366df878882ff0afc14f85b7011a1acc35a8b7103b6365c3e14131850204c200dc17f0aa2006a0a6c11119f104c62c782c5047a353c0fc86a6825711641a6412588ae0fa40cd4107837a023207cc535154a3ba454f40b78002163400a40a786020c64180807505ae02dc13182a90376029c14280f71489029e16b82a9014e001401b8043018b14f45f08a68814f06ec154828505ae02dc13182d506020aa44a580c5001e0f3407080df03fa08040ff8983143e0f8c29e80a71e1233740838266818b043405bc60b03060b5c16a82a904c202dc0248daf020206340af820704063bfc4e78dc31bae078a05bc30105520bf403b807503760a0c55089d1040e093c46340b1892a07446aa404b86f20f9c24e81c500960f1203ec4450471019e243829c80530b7c181800b1ac60b8a005c029001638b40d780191ba60534181827b04fa0be407c844f0a6a35342d94029829a08aa005c0c5002a048c167800b16ca02c40ea81aa80170054091860b003203140a6800b03523bec721802906060c0472d827a8053019c06f80b700520752033c14d00ce0652005c2cf19be0b3c062807d002a048c0c18b79001601940cb825508e6317a03ecbc100fa11b474540c5859e337c00a8123025604c45cc812b0262031404a819481f30be42a882ee818b04c400a8123025601a400c814d018a026407c407d832a2f040b2807c816f0b3c75f81250355019e05b80ad059e02c403380150246006403a80f988be03e45c04029859e3a8404a401b857e07cc37b8e490d6600a45ba81b50342006c0d1426184c2154413340a381460352046c2c3011a220418d814d10990c6e01889eb101d00c60468881058638b467c814d11f204440f4884c8033006401841b3803206ca18cc0191db90c5600c86e0860700643e0430180321eba17ec01910090be600c87d485df00643e642e98032214a173c01912010b8e00c879885bf00643db42d380322032161c01911f50aee00c881c855f00643f042a98032228a152c01910b10a8600c884a852f00643c3427b80321e8a13ac019117509a600c877484cf006447042638032210a130c01911d1097e00c891a84bb0064488411b80321f1a06ac01911e5023606a88f9011a354442640d5811a0974426408d803223ec244825f101e1ee40468c3d07d223d403c80d5115d023612f880f011a39cc47c408d8032097c40788fb09122f246ab803d011a12f45cf408d80321ee440788fb004a046c2c288f5011a01e44ee425f84be048c47c425f803223ec24484591af61614569844b07d223d212ec01911f6126c2c289eb196e398440786b301d611645b88e2b15a6389c237859f08963d746bd8adb06b623d208ec11d0219096e1ac82f684b310c45d3419b8932066a127c005001e1d52120c371097a0dca11bca49149a0c9c52341eb93c2051c52941c78b9a01141bd41b988ae126c106419d80c60c6205cc3b9082d028e00c829f10b100be017863d162e168c5b3408383d6071c04180b9066a2cc2041c341164d01260918015033a116424d84890106130c09383171aee012462c824f05ae3bf2024c123002a067422c8083024e12246bd860b1c5a084c05181b907de35dc18b822905ee355c0758bc9014a0f2c0c182cd051e317c101817b04c201cc2a28585046e012412d85390a66096445742378a8a161411b824104b72d2c59b831f16b509662258d8c84a3049c0b88063032e11bc4ac404981b60f8c2f6804910d109062998bea846f0f8c3cf41ed83da1e3a115c0190c91048e11581231b7e08dc0a68d57048221ca11bc2370245090e21c8c01171106b644c85b6824706b400c8122835b) (ReplayFast.packedGroup 6 0x6a61978012834b0cb400941a38656004a0d0c3290025067e1938012832b0c9400941938646004a0c7c3210025063618f801282ef0c74009415f8686004a0aec341002504ce19e8012826314e4009412b8a66004a06cc43901b1029e14580a682370d7c0f0411982ce083a089c33100250396226801280f301e400940dd8c16006206cc6c117120a543338d8881ab13240d140c182fa050400c40bf82ee0372038c0710107020c1bb801281730eec05c8220817b0f3c00940b180260e1455b40a98b1a01ba051c37501ca004a03ac371031a004a02ec0a90025016e03a800280630bac009400380b60b34001828b1d21000e08b82df000609a414382bd1daa09ea001c5c51a92000a014c287088a163424a80d8802700c405e80b11c4a028c02e8cf9093e00a400c80130699017605f8031005202f402e80b0817f035405e80b1017e03cc06040d5806200a405e80b11c4a1fa2009c4611ba6107c00980c08063183435f80bd196e02c2014c113006200a422c8d490182035414881191da2004a08cc545174903560188ec6805300c40ca8031005200c46a488f101aa046443e4029809e00a2089c0310632046a018c0311c5a035600a80bd0162014c67c811103d100c606a85c50062030405e80b10052126c22c834d0266222a06ac031017a02c40608113017f02f409980b0806302fc0298d6f01aa00c405e80b10227223c7728792806302f405880f302261d4407a803082270b2c772801a81ab02f40588745111603d407988ee817f0354051c0bd017e02f405140d5890e0f9c6bd8d6f002a16340008043174e035444788690a6a223c43a86af15b1035605e811281a7126c16685791aae122c0c183e706f200cc1bf8dc7034201a41458ea2817b182c06a87c90016223c0958bc9014a122410188bd11ba30d405e861505ca17c41e580d3187a01cc16b854514d104ae08b80d58256035411381b2825b0a2476a40d58256035408d812b04ba15445f686bb0bae0f5c6c38274825704b42d986b30256002c3c98b71025636cc3d5412b825a002c5e480a502560f5c34e85b30d76175c6c3889c825b002c2a887c50257222c74488d8823f2da45b7859f16c5044e12980b081bb052c00c40b181ba215c0588445022607d441f4113851220ca058c113104e0a9467c811101ba215c3ee8d6f01821634058411381ba215c08981199d320302089c0dd10ae0b2c7988e7316e21f7406e88570b1a000402186c11b162efc075823b108d040e68e8f2482030b5c76340dd81ba1e04413885b1d1220fa06ecdd3018238b43ee82a5019733e408881128183240c060884f0016220c3dd8e89119d030615f87bb018223f4705860d0d7e07cc48140c18182032c44140c185ce03044f588108197094c17340c1893e04ac014405d83160694711402985a2163447f40038052000a029c05d00a502fe03a8002814f086c1668eba80bb084c0248123020236bc5c2815f052200540568471043a047c00e80cb02ea094402e8e57043e2e846e040538456000e14b810305c6000c09983028007000c202810305c60a5c18a80dd00a60b7a001c10305c60a5c0378003036e0b7a001c119048e163424b8315014e3cc46b481db0d8e030405f86051766103c001811105321bcc0e6812d0261046674c830281eb1c2c02940dd82060b8c079829680070a2c166821b022209ac13785271d6a063c07580f501ba1c1c0018c8b0bf20462099cd7f1b2d040e081811702661b146ce80a6826735f414b4131859207dc2e1412d8aba045a081c495020601ba08bc5c50632055a072c1b50376045c0de8a0481af219c07b88208087134c2ca4033890e0de425a4027859e040c07283e91a7604b409a8027056a38b40d88185012615140198293162606a405d8091075e064c0e48043070e02a2021c54503c500ce08180e51a7604cc0968027056a06c445481350066040c1f485451c5a024c00c818518f202ec1d781930282011402180a901ae0772072cd3b026a009c15a8e2d020606c400c84a3078630a41df815d049607940e7841f0a8a024c01982d701ca06342e68d1d070e035c040823681cb07f406b819e804f009c78c8103018f0fa41144027820606c471684a31ba631e40d581e5017604440138c29185630f406382d7086a00642a2809303b206340988b7303a9009e0818c79094606ac6e98185057238b400c83af0326009c0e78485084a024c2a282d7028208cc017402798f202ec25181ab1ba6061415c846f097610a401380c705b203945e1822d0a8a02a40f1c5fb03bb1e7c0eac8bd113a0b6c45c41cf8206128c0c281ce826304c43dd4193896e1052081c00b1ba6040c716829f055e064c17441d1944a30744ee410382060a8471689eb05a5040e03a8dd300b70c04181827b0206055a00dc2bf00b6126400d40718a7e01c42a2414794fa286c0a38a64837b06ec1938a12837706d408b833d064a281a08bc341067e045a0dac23513e60d0c1968b40835f11bc67841a3804a31ea0c6c18d04fe1c8453d419b862e0c3c23041978b320556000803f8b1a00fa0a7c4171e1d052e0a7814b028e0554537414b93b2052c4e4418d84fe063419a831d140d06364fe8329164505fe238847882bb11c46654113889e04c2023c15d1126044c48c80471ce600620aec1131232002c42f8d7d0d8a)))) (q (q (ReplayFast.packedGroup 6 0x6c05c8dd30f1a02cc15f8551000616d471a86b316e2006c05c8dd30d76175c3c58535039502e605982bf0aa216d471a86b90cce1acc5b880b91e0a11946d587911c5a006422780ef07fd02e63d482c51ced006e33b806e800702cc15f8e350d662dc42ae801b000601bc6aa87a88007156c05982bf1c6a1aec2eb80b30aa205bc001401b803615742ad80b3057e38d435d85d70aa2000c0b7806f001a02e40ed80188173000c6b7878c803702cc165801a804f0edc1da8026816702cc3ca849901721ecc04a878301961ef46bf8d52819702e400687b2817302e400c8157057a04b43d040b9800602e402487828173000c05c87bd057a0a3c2db86b90cce1acc5b882cd044e02cc3ca818b160601bc22c81291bfe05ec71380370b16047205cc0b31ac61e52059c0cd0f7a374c03780cb0f6602e405940cd81961ecc05c801904f20864005878301da18c2065c003001a1ef405c80cb003102e6001800b0f060afc6b78e2d0f7a06b403740b381660062054c5990152000204dc21d142a07840c640499b7e0122006c00d0a0e086c14589bd038100361058003001a074c04d409d83c608940f2409b8006013c2a282111bb60332006c00d0e0e0a2c10d82cd012f3c342828e5704463964575400d809e086c145800d012e015c0018545013601746dd8c7f00c30184379409b897a05c403a409797ae3c9202bca6d019900360018095009e003410d82cd0516025c02b8475097212ec15c84670416020c1b6806315e2029a02bc09505160b3410d8003009e003404b820b00ae36a476d80a7186631f406f8bd9196604640c2824101723b6204bc2b7056a394c11f820909fe0a6a006c21b059a0a2c0068ef91dc2080c00e88a91842070411f809d0192082c0538caf1c0e11cc23d822915e209046ed8aa3084e010c04b4095800612240058d57179236fc0758019012a036404d806f0f2226ac1148246812b000c6df8019089e055c6ab80fd17921224739806f135604140958095062e024c2a281a300ea12f459d82311435091e0c182cd0436317a121c4871945073e0e481cf008d06360c681a500262c920c6ca09031a280211dcd1b08c108e625d83088423016c25e81e882e305c4230414d829a08444e981bb13b508460ae8210846727140cf89c08463064c5a6422d80622ca2108cab1037a084210ac54500b507de2c68d711ab6169a0d1c1f71662068c59041f783ee068c0ec821483ef07dc0c68193142508561198a048347068c0d4818f13f507de5918b450026281a0fac9e1156e064c56140c18182173404141ef8b3200042fd803e82ef06a44eb414d8422275a09dc0ef01e2209208bcb5f02ba2d4a089c113166a2d4c0de8a148227044c59781b51401044e0898013142103d64ed822d13b1039e0728ad6819f07cc25d81f703e9033637986251545016e02d80cd156205dc55e40cd8376067c55540bb894a2a7204dc44f054d02460848a6080b72ae4556818f158d005e00b82bb00b60b4c00c81b7055e08c46524017802a005c079801907ce0374243858d012217046b48e270d3602ec36281c51c420bfc2ad85130eca1f643198535128e0724067854f053a10e410a409199f2006406e87d712be2dc40668d70802f005c03fc22b0005005e00c83e7090e2f9403f846107ce121c5f2823900ca37ec01980e7002e024409d407f80320f9c243819917ca03742d785b1045208e403282d701ea0b1c04d807e81eb394c15682b30032133c1868f0d036208fc3578c4917ee042413689410afa278c3f94017890e0bc41fb8619002e134c26f897681e703cc40f811701ba1f8c15f8d5103de05343f740f3822e126c00c848701e61fbc0c28cf91ba606e440b82290b1e000412c841f084a18940f48d19098103ce06e87e3057e1bec07a808d0b6e03cc3598eb1102d08e61f3849d090e16240258347053908860498220846f039c41c423588ae078a0eaca1b03aa2802119c9f703aa281a116c1d513a508862a28200843b285450d81a31411084e786802e834f00040d385a30b422b42091c1230029084656381d91559080610089d313b6063c4ea42078262276a0ffcca903fd00d60f48045006908061008ab103262af2100c1a903b22aaa0ffca6d04e107d655881f515a107f650b8b5503422d2a0d5c0ef035505be0f2816e83b702cc3d341d387d20c2c0e941cd8a423c7a0d5c2430b6d05be05e812b0ae105a61f489ca809b014c026817307d20b5c263404d82e61514026816903b607345684169809a05a4029829102de355c67c828f04ee04ac0fe84990b5220c40d588a683fb208443381ab97361ae42ea81cd0b5901360b48053052233e4147808d009a21c46b188b6809b014c148804d093615141478131035610b42188c3715b506ae029804d08de0b5c6c0404d8a8a014c0b48cf9051e05cc00a8b6d035601342c68b5c809b06ac0ee812b0262013445b41f98256055a0f4c1e9157a2b440c68ab083ef07dc0dd81d5158907de5578133155907d60898ac683e72b5c55b81d515bd07a60f481a303aa2aaa0f4cabb031e2aba0f1cda907d20fe20eec131025621c2009c3390025076e29b801283b30cec00941d5866e004a03dc07b0025073e1e88012839b112c00941c987ba004a0dec335002506ee1998012836b0cfc00941b38886004a0d5c4410025) (q (ReplayFast.packedGroup 6 0xe6c6cc8187001200140a740d1857e1d62067cab902ee2b1a063c1cd018d02be500815d167502666f3808e80ff03bc412406b96fe06c201fc03f01ba3274035841d032900fe06e8c9d00d6107401f8137025e01fc06781ad1a3a034403d80ad03821db203fc5cd023209340228099015e01fa068c06b007e04d40d6811101d6034406d807901de02b43bc40db8ab601ac20e81ad03620062068c0d11cd21f92068c0791cd21e2a067c0f5019e296c0d08a5c80d7036c06e803f01a232740e68d1d0382161403540db81ba031c0d880da80ff366403f40db81ba031c64e818100d503460b38460819f03d406d815d14ad031e58d8c47058237841058c11020a0d4a035c1fd157e06a44ee403f81ba327401f841d019a033c06e80c7007e10740d680cf01ba327434c82d700d603440b64187872238020b6c58503f207f2068c58503a101ae0c280451a3a384c1228d4b05e605b201fc0dd01a201ac01f8379030105b61678aee807f033c06e803f16ca031a01fc0cf01ba00fc063c2f71b32031a01fc0dd02da03440358c9d000a0de468e82c105ea133c7238bcd13c600fa068c0dd193a041416082f705ea06040028b6509a6133c0b6859b179a0c1401f406b819e03740358b65074d01ae06e822902da065c64e8d1d1246278c0358bcd09b2133c6088c7b090a061c0f340cf81ba327468e839d008234a41a2839318f6134c2678c111e5208a40d7896918da061c723813d02da00fc06889e2807f00fc06741af92d2105206ecc1701b9029665680a481bb01d420e80150c4a163406e419f9bca27820cac9d70327276c0cf89d4819b065406681930342286a0cacb59168606a45084193833e0332071c1db03a9023e08a81b30b9a01141cc838f1a46023c269819301c606b41fb4193808a2f0478d406782e2019c1bc8105082e030a0c7c171030102fe0b886250b9a02fa019c4130065030e0638033008231ec26984cf01860fda0bcc019035a0b020b1cde50331051e08a81b3188e0eb4608808e82530d8467340f58466270a06dc1a9033e270a067cb4f01b62d9a066cb4d02ba2822065c0cb019a28240ca8a10819b06d40d28b4281972d4c50a81a11691004e07a801303b2057c557409d819603345af81d9166901ce5618073031e06a4500408f846a12147aa815a80e7286c0c98b3a804701cc011815d028d02266f28214802703d456880131561021e02a8089003e0bfc0d681cb035e10ac09481cb02b206bc1b681db086210a202ac01f05fe06b40e58369035e01542154053835a03b201ac1ad03d1007e0d681cb003e00d40b181af00a608fc1ab842902c22afa029c1ad003e00d40b181cb02b21514067401f82c606b402f8063010e014c00f81e8806b06b4026808f006e05e40448035084e15140d34035811215140268089035a00d2047c163035a023c1b4809c82c7058c120804d1531058e0df8241157a16940d682410076090c52c81631e1606bc1ae8c51168d090e0e581ad048200ec02680eb1cca083412b8b46848300ec0318ce2803f10bc28c801e80c3072c12080610141035627d80d4848304140c48b92847f06b404e4239884e00ba109c525042501fe121807e80cf019c03f4235847201fa0e9c1d300fd033e067807e846308d403f416982d201fa069c0d300fd06e60dc807e845730ac03f4033806601fa092c12500fd035606a807e82ff05fc03f41af835e01fa025c04b00fd08966c0807e838f071c03f41e583ca01fa087c10f00fd088e17d807e8443094c03f421985ba01fa10bc37b00fd06c60d8807e838b071403f420d841a01fa012c02500fd06660cc807e842336a403f420b9c4201fa104ce1700fd078e6bd807e83bb2f2403f41db899201fa0eacbe500fd073e30c807e8397126c03f41bb896601fa0d9c4b100fd06b622c807e8347115c03f418d893a01fa0c5c45d00fd061e24f807e83070fa403f417187ce01fa0b7c4c700fd056e261807e82b3130403f412d897e01fa08ec4bb00fd045625b807e8217122403f4105890e01fa076c4db00fd037606e80ed141e06ec50c40ed83b206f45ab40dd967227fc0ae8b2c81b7067c0d48a0e818f350c03f40bd818e01fa04ec09d00fd02b66ab807e814b30f403f405d839e02f4059404986e6017201ec6c3000a335200ec0e1001608ac5e48d57014a03ac02480dd01da007400a81b3007a04540ad8601012617c44e480db01be085c08281ce807b03b4024801d01ba00540d980e10016024c2a281dd08c2284a00ec0ed045601240498d57179200f424480e11242182c05681cf13ae00741d685cd0441007624d837f003a34a418b8220820b024c2a289db044227541cc819f13ad03f60ee89da81db03b400a822b1aae03ac06c40ed845612244d54049809208aa070c22b01c2012406e40e1891201e44d580e10b3202da070c07900ee05145e48d57007a002c0c182cd01da115c00a80fd01c2086c0c88043177e080c11f40e1807a042c0ac8c2f01c209ac79f8c5e81fb0514075828b0b0a30bc014811514e103b634580788053219c15e8028817b02f40e7815680c3061c00e405380a6116409480ed051a39c40bd80611b7503b6029845902520a3c0bd8dff00923c22066c15f00262cea065c1d5142902e620d80748037319c0ba400382ae0afc05985511c6a1acc5b880030b6a) (ReplayFast.packedGroup 6 0xd4007800500420062018c03102ae04ac0278de50a8a003c02e80b300b608b2027c031000a003c00d841f009e02b404a80df00d5013e0ab812b0a8a003c5b5804f0b1e00340014031801e001400c80b302ae0394018812b00b61514598405b801e088c0f08387009d00fe0c6820c801f00fc007404b834604dc189402180de11142c6802115a500fe01f801700de055c02585350c1602743bc404b807e005c037860b088a16340fb85a705921aa43bd86651b8900fe0ab80ed034608a4095804b1bca00fc03881a3000a1514049804f04360a2c57581030171013e002876d009d00fe6f281a30a8a00fa027c0050b0a0424531404b83460014027801b025e04dc03481090eda151453240239df6061402d400f80fe02a40028061001e06c4011804a801f063403f80a902ae00141bc81050616151418b822902560dfc0348075001e2574047400f82ae04ac209800f013e03945ae40618d3202841858317084608a403040a19d8a071204fc767125632dc3b2407f830a3bec02d80a880eb163c65889eb0edd016e0dc8229020a0de420a80ec809706340dc837902e203b402580071bf2085c12483bd00b5012e0c6817106f204141e0804b0826066c03f80b500c101260248de500e901860828060813b0afc0d54099800a0642047c1050141003e210800e81130014764408783462f1a03fc171193d01ce0d18c4080e30014069406b815a2dec0ee405981e2089c2c2800500b100961a8802480b705c40d180c28087010c03f40519dc607c2026c2cb024900f607680188047072c23f85af174210ca00dc0230036024c011c03d000a008c02680510a8a2b7a028c03d004604540028435045214ac0288073126e08ea028c1d90431013604c803302c60062019c1eb14e9008e01e804d0a5603344f080050a5608a40ec815d165e26c40198005004500ce0198460809b01342a28a1a809b2b3c2a281bd000a02bc026802380321734011404d807a001423089b5019a08a4019403d809a032c089803d00a2016c5ac81b51435016e0af8133142101460658113007a045c50a403d807a072c096810503c100f6104803c809b151404e805116be013450a81a9017e2d22028c54500a2016c10e815f034a2d3202dc0bf013901462a2809d009b063c08f4017800a005a001c0030efd00860108ad0808f00d40f4404381e203dc3eb4035800a1182017c2d702b500b6739801480570204527401f8056001400c8047005a22ac00f82890a6a07ec464402d800a041a015c835000a00644248283008e007c07c4027804e2de200fc14505ae007400f8da71d0600ac049816f06aa0d8416b817f159e28a456f8ab7158600b4298818d077e34c46078966805705146d381830125007e03b854503060b5c0b780ab13c1003e70f800f0af5006e00f8183003e05c4015801b005e04a4058402f84b607ca00dc01b00560674139802f19ce07ca017c4cf09b205cc58e402b9ec2007e0cc816f03160174567401b835a007c11282ff03ad001601a802f0316001400d802b010605ac77d80830a8a3a7402d819d0a420292015c01b000a00bc0c580431ec202c407a8005005e010c0b5818b006a29b41d983b503fe00ac0284043808603d4017818b006a006c1008a6d16e600146a48e0302a9006e017818b0a8a00bc0c5801b01ea001475481030b0a01ac16c82ab011e05d40a3804c80d700bc00d81710251006e017818b000a05140cc8070800b03d4017818b006a37940dd8229010e0224002801b02d6030a00dc035005e062c07a81bb0452021c0448005003601ac5ff401b806a00bc0c580f51bca06ec11480870112001400d80ce800b34740638bdb14da027c00282b103dd0226043802f037637940c58035010605ac77d8089033a0de40e7852104910226017818b0111021e01a802f1bca03d40c5814500ba01c404182151bca2a6c664827308022b1a041c545029901c608d812902f2033a036c58d03bd013656d8abf03522782021c02f03161512017c02f006a010c017804d006a2e940d38f0d1915010e6648f6109a208aa017c0350246010c076802f0422060c0b4847308ea020c05182d7061e05f40bd80df008a0994086814308ce0322017c18d006a010c0388a6d010e05640ad83b505ae2de40be817b01be18940368f1f028613642678aa30b0600ba043c03501da010c1608083023a021c0bd82131e3d021e021803505222db42c2811e80e300d4076804301460124038811d073a060417a81c702fa0a3c723811e80e303b40218049031a00d40ad82d702fa08bc68b80dc808701c401a80b70086060c2a24043806a15140218b6d06de05f402280e280e300d42a28349069e021c0218070810f00d405b405585ae05ba01ac0350a8a00d402a80ef03c9014e185818301b500d608880c100a6007c17f803480a7014c673835d010d030606080f585220402060c1350182041408c8224818306b40be817b024e04d407d818901ea044470980c1013904d60d6817b02fa014c2c281110b9a08e40244119835a03b40d6817d02f6049c07d818901ea0444060ce130182012408e83b0822306b40c180871de103d623980bd03c503be2a28bf709f6043a06ec043005d036e051836f008a0352067c009019d030e2a281c5036200245638177178900260c981a102ba2af2002c1050186))) (q (ReplayFast.packedGroup 5 0x4a01cc145027e015c2a28046806f002c018c1450211006e0a2801b02120084018401b8042006c018c06b13c1006e00d80310516051476d81651df600ea018c1451d5a006c76d8c33014e00ea014c54501f9006e01880291a2e039c010801b083a07d2018c02901ce00c42a28951083e006a018c02900b6008413b8545143600be02d80e5025604c4068883a805300840a28029041e043a014c021005201140874029828a3c6c0434025803a04ea010c1451dc6012c0368021006e00bc0148707007620e40d18024805300b4010804b006e02b4018806d007202ac0d1801515b614d4014402f8042012c01b80ad006200bc02880ab0086017c03182890a6a0b5c58b4063805a008401b80ad005e010c00a8029810200a202fc02d14ce2da429a80d6808700dc01780210096010a028c04b004200e4021c707007500e601680ad0042113c0258145007100be0168037015a0084227804b00da05140d1802f0073010c530402f828a3b8c010803700961c1c41c806d0346014401c80e9048a087c2cb83111e1611bc017405180420514771883900da068c01b808b00c63c2c237802f02a100de010814500da03fc57880370cfa338437982310075012e025806d00a205842ba8f1103a5014602585990aea16140288f3d0de5014602585850b3200840a2805f1a4e0a8c0e0404b8042051402580510042012c01d8aeb0b09012e025806d034601bc012c42f05c20092037c02100da051411b8072809701b4025858515d604bc1458145003a0a8c0448cda80db0514049403b85a200b40364031805a00844f5882a80430084005805880432de40a28021012619f4042806e80432de41678ea11df605140498af10cfa0a8c01d8efb028a007c0e08b6503a613440f2401f8016023400f8031004215444178d8716ee16ca03ac21b1db20482026c9e113ae37944ec402d80f200b4026807900ea03942a2812b15be04ac5688de500ed01e603a8017000a006402681710a8a01da03ac075000a03ca03ac075028a0074016804d00b620ec0498545040d01de0958069158d01d611089eb000a0062038c05b00ba275a037c2f1039d000e4ec83070005007e00f8002805f0634017406b81c2000a00ec01d000501a60e4800280c301ec001405b80f2000a027c9bb000500c6772800280430f5c001400f80ee000a006c19f0105000e00780050032113c010800f000a006405981570aa2013c2d986b90baa08f4001800d0b0a1db401880d9034601ba027c00f0166055c2a88021000a0064085800b015a025407585b30d72175402781a300de01f40f6404f84220082018c005012100860ab80310256) (q (ReplayFast.packedGroup 4 0x8a4041891f008203541cf807100ce033a007c00b007500360c183cb000610d4010805b0099001e006800300160024010800f05ae379401d804f0292068c003821700b9003e0068009004200ca006c02d0006002c0a2813d0346016c01080288007003422780210012002c0a58145015a03b409c8ec500050036010800d007e039402d89d8801b0084004814100aa00345bc802103060ed408e805b013500361678b79001605140ea80bd004e0ebc05d400b801600341668ea1001202b4008801305ae06640074013804203142c28009015a00aa008c00b001a0b347508efb1ba606140a2801104aa070a008c009015a00840a08035040608146758e3b001f016400f400d805a0024056802100160034008882b104214d400789c71dd22712008c02d001a113c0048021149626fc02d800f0346219c0db886c801b00b4012400b859a0024383828b0436025a004c00b00b60394010801104520034026891f18ce01146cc85cd00ce0022008c00b00b6039401089d88017008400d800b002200ec04c801d028a3b6c6198cd90de50046018806b004216144ee400b828a002c0848efb028a037c5bc8065002604fc1458015001601d478680108027004c010801b8346014a009cefb01be2de4032800b003600840a28037041e00e42a28049083a) (ReplayFast.packedGroup 2 0x400280170032008c0008005003205c40168001000a03cc00b8003034604ac03487e5012615140308a0c80070004002803c8003000c00081a3002a002c0a94001800600d40038efb0006107c00480ad0a8a000400685a1005d003602d802113b5001e00380030042003400781a300b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20466 : (runProg 6 (evenMask 217) (s20466,get4 s20466 0) p20466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h62 h63 h64 h80 h84 h86 h88 h96 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u86 Z1229 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1241 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1242 86) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u86 Z1528 86) 93) 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s20466 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4970 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1125 86) 88),(R Z6847 u64 64),(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,(R (R (R u42 Z2161 42) u46 46) u58 58),Z3436⟩,⟨⟨Z165,(R Z5243 u120 120),Z165,Z165⟩,⟨(R u60 Z1423 60),(R (R Z7400 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2325 109),Z3759⟩,⟨⟨Z497,Z5667,Z497,Z497⟩,⟨(R Z1786 u39 39),(R Z7566 u64 64),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2554 113),(R Z4134 u87 87)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6388,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1930,(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z4758 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5057 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2229,Z3498⟩,⟨⟨(R u65 Z233 65),(R (R Z5334 u84 84) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1475 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3830⟩,⟨⟨Z543,(R (R Z5972 u16 16) u80 80),Z543,Z543⟩,⟨Z1821,Z7734,Z1821,Z1821⟩,(R u113 Z2613 113),Z4220⟩,⟨⟨(R Z747 u16 16),Z6536,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1971,(R u60 Z3061 60),(R (R Z4790 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5109 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1356 u94 94),(R (R Z7173 u16 16) u80 80),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u60 Z2250 60),Z3633⟩,⟨⟨Z317,(R (R Z5386 u84 84) u120 120),Z317,Z317⟩,⟨(R u29 Z1564 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2483 u80 80),Z3880⟩,⟨⟨Z563,(R Z6224 u58 58),Z563,Z563⟩,⟨Z1837,Z7770,Z1837,Z1837⟩,(R (R Z2677 u84 84) u120 120),Z4495⟩,⟨⟨(R Z904 u22 22),Z6755,(R Z904 u22 22),(R Z904 u22 22)⟩,(R u103 Z2025 103),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4844 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5178,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1401,(R Z7275 u58 58),Z1401,Z1401⟩,(R (R Z2292 u106 106) u124 124),Z3691⟩,⟨⟨(R u65 Z440 65),(R Z5554 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7481 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2516 113),(R Z4029 u72 72)⟩,⟨⟨(R Z591 u16 16),(R (R Z6330 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1859,(R Z7830 u58 58),Z1859,Z1859⟩,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4679 u120 120)⟩,⟨⟨(R Z988 u87 87),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,(R Z2051 u39 39),Z3352,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4981,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u86 Z1146 86) u94 94),(R Z6855 u64 64),(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,Z2198,Z3455⟩,⟨⟨Z182,(R Z5254 u120 120),Z182,Z182⟩,⟨(R u60 Z1433 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2359 109),Z3763⟩,⟨⟨(R Z508 u106 106),Z5693,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1791 u39 39),(R Z7587 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u49 Z2576 49),Z4155⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6432,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1945 u46 46),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z4764 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5067,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1321,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1321,Z1321⟩,Z2236,Z3506⟩,⟨⟨Z265,(R Z5342 u84 84),Z265,Z265⟩,⟨(R u93 Z1490 93),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2456 u46 46) u64 64),Z3859⟩,⟨⟨Z548,Z5986,Z548,Z548⟩,⟨Z1825,Z7742,Z1825,Z1825⟩,(R u113 Z2617 113),(R Z4239 u120 120)⟩,⟨⟨(R Z772 u80 80),Z6572,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1975,(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R Z4814 u72 72) u87 87)⟩⟩,⟨⟨⟨Z88,Z5118,Z88,Z88⟩,⟨Z1362,(R (R Z7194 u16 16) u80 80),Z1362,Z1362⟩,(R u42 Z2255 42),Z3642⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5512 u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7463 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R Z2487 u80 80),Z3884⟩,⟨⟨Z568,(R (R Z6300 u16 16) u80 80),Z568,Z568⟩,⟨Z1847,(R Z7781 u64 64),Z1847,Z1847⟩,(R u49 Z2682 49),Z4556⟩,⟨⟨(R u86 Z926 86),(R (R Z6764 u16 16) u80 80),(R u86 Z926 86),(R u86 Z926 86)⟩,(R u103 Z2029 103),Z3318,(R (R Z4864 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5198 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1406,(R (R Z7296 u16 16) u80 80),Z1406,Z1406⟩,(R u45 Z2305 45),Z3712⟩,⟨⟨Z455,(R (R Z5577 u87 87) u120 120),Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7486 u16 16) u58 58) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2521 113),(R (R Z4035 u72 72) u120 120)⟩,⟨⟨Z599,(R (R (R Z6338 u16 16) u58 58) u80 80),Z599,Z599⟩,⟨Z1863,(R (R Z7841 u58 58) u64 64),Z1863,Z1863⟩,Z2852,(R (R Z4735 u72 72) u84 84)⟩,⟨⟨Z997,(R Z6805 u64 64),Z997,Z997⟩,(R u103 Z2061 103),Z3373,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4992,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1170 u24 24),(R Z6862 u64 64),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2215,Z3462⟩,⟨⟨(R Z191 u84 84),Z5279,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u96 Z1451 96),(R (R Z7416 u16 16) u80 80),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u63 (R u45 Z2385 45) 63),Z3794⟩,⟨⟨Z512,Z5756,Z512,Z512⟩,⟨Z1799,(R Z7632 u64 64),Z1799,Z1799⟩,(R u49 Z2587 49),(R Z4174 u120 120)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6496,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1956,(R u60 Z3009 60),(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5076 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1342,(R (R Z7053 u16 16) u80 80),Z1342,Z1342⟩,Z2240,Z3566⟩,⟨⟨(R u86 Z290 86),(R Z5353 u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u93 Z1494 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2466,Z3868⟩,⟨⟨Z555,Z6000,Z555,Z555⟩,⟨Z1829,Z7748,Z1829,Z1829⟩,Z2641,(R (R Z4298 u84 84) u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6626 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u103 Z2008 103),(R u109 (R u93 Z3151 93) 109),(R (R (R Z4822 u72 72) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5132,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1383,(R (R Z7200 u16 16) u80 80),Z1383,Z1383⟩,Z2260,Z3653⟩,⟨⟨Z366,(R Z5523 u87 87),Z366,Z366⟩,⟨(R u93 Z1591 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2507 113),(R Z3980 u72 72)⟩,⟨⟨Z575,(R (R Z6314 u16 16) u80 80),Z575,Z575⟩,⟨Z1851,Z7797,Z1851,Z1851⟩,(R u62 Z2748 62),(R Z4573 u120 120)⟩,⟨⟨Z954,(R (R Z6782 u16 16) u80 80),Z954,Z954⟩,Z2043,Z3323,(R Z4889 u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z5204 u84 84) u120 120),Z139,Z139⟩,⟨Z1410,(R (R (R Z7304 u16 16) u58 58) u80 80),Z1410,Z1410⟩,(R u109 Z2315 109),Z3719⟩,⟨⟨(R u42 Z475 42),Z5611,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1751,Z7495,Z1751,Z1751⟩,(R u49 Z2528 49),Z4083⟩,⟨⟨Z606,(R (R (R Z6346 u16 16) u64 64) u80 80),Z606,Z606⟩,Z1867,(R (R Z2866 u24 24) u64 64),(R Z4742 u72 72)⟩,⟨⟨Z1004,Z6831,Z1004,Z1004⟩,(R u45 (R u42 Z2084 42) 45),Z3395,(R (R Z4938 u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5023,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),Z6872,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2222,Z3467⟩,⟨⟨(R u1 Z195 1),(R Z5303 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1470 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u63 (R u45 Z2398 45) 63),Z3823⟩,⟨⟨Z536,(R Z5803 u120 120),Z536,Z536⟩,⟨Z1815,(R Z7722 u64 64),Z1815,Z1815⟩,(R u113 Z2603 113),(R Z4198 u87 87)⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z6518,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,Z1963,(R (R Z3048 u124 124) u127 127),(R Z4779 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5083 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1349,(R (R Z7075 u16 16) u80 80),Z1349,Z1349⟩,(R u60 (R u42 Z2245 42) 60),Z3591⟩,⟨⟨(R Z295 u72 72),(R Z5373 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z7453 u16 16) u80 80),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,Z2473,Z3876⟩,⟨⟨Z559,(R Z6028 u64 64),Z559,Z559⟩,⟨Z1833,Z7757,Z1833,Z1833⟩,(R u60 Z2648 60),(R (R Z4406 u87 87) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6704 u58 58),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u103 Z2016 103),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z4834 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5152,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1394,Z7258,Z1394,Z1394⟩,Z2275,Z3675⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5542 u87 87),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R (R Z7475 u16 16) u80 80),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,(R u113 Z2512 113),(R Z4002 u72 72)⟩,⟨⟨Z585,(R (R Z6322 u16 16) u80 80),Z585,Z585⟩,⟨Z1855,(R Z7807 u64 64),Z1855,Z1855⟩,(R (R Z2781 u120 120) u126 126),Z4600⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z6786 u16 16) u80 80),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,Z2047,Z3337,(R Z4905 u84 84)⟩⟩,⟨⟨⟨Z159,(R Z5229 u87 87),Z159,Z159⟩,⟨Z1416,(R Z7376 u64 64),Z1416,Z1416⟩,(R u109 Z2319 109),Z3737⟩,⟨⟨Z486,(R Z5639 u120 120),Z486,Z486⟩,⟨Z1761,Z7517,Z1761,Z1761⟩,(R u113 Z2550 113),Z4103⟩,⟨⟨(R Z614 u80 80),Z6360,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u109 (R u103 Z1899 103) 109),(R u113 Z2928 113),(R (R Z4752 u72 72) u84 84)⟩,⟨⟨(R u93 (R u86 Z1076 86) 93),Z6840,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,(R u42 Z2151 42),Z3427,(R Z4947 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4973 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1133 86) 88),Z6848,(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,(R (R (R u42 Z2162 42) u46 46) u58 58),Z3451⟩,⟨⟨Z166,Z5248,Z166,Z166⟩,⟨Z1427,(R (R Z7404 u16 16) u80 80),Z1427,Z1427⟩,(R u109 Z2326 109),Z3760⟩,⟨⟨Z499,(R Z5668 u120 120),Z499,Z499⟩,⟨(R Z1787 u39 39),Z7582,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2556 113),Z4143⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6392 u58 58),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1936,(R (R Z2994 u124 124) u126 126),(R Z4759 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5059 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2230,Z3500⟩,⟨⟨Z244,(R (R Z5335 u84 84) u87 87),Z244,Z244⟩,⟨(R u29 Z1477 29),(R (R Z7440 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2421 109),Z3832⟩,⟨⟨Z544,Z5974,Z544,Z544⟩,⟨Z1822,Z7735,Z1822,Z1822⟩,(R u113 Z2614 113),Z4231⟩,⟨⟨(R Z748 u16 16),Z6540,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1972,(R u60 Z3062 60),(R (R Z4794 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5110 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1358 u94 94),Z7180,(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2251,Z3635⟩,⟨⟨(R Z323 u39 39),(R Z5403 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1565 29),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2484 u80 80),Z3881⟩,⟨⟨Z564,(R (R Z6236 u16 16) u80 80),Z564,Z564⟩,⟨Z1838,(R Z7775 u64 64),Z1838,Z1838⟩,(R (R Z2678 u84 84) u124 124),(R Z4498 u120 120)⟩,⟨⟨(R Z906 u22 22),Z6756,(R Z906 u22 22),(R Z906 u22 22)⟩,(R u103 Z2026 103),(R u63 (R Z3237 u61 61) 63),(R (R Z4845 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5179 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1402,(R Z7280 u58 58),Z1402,Z1402⟩,(R (R Z2294 u106 106) u124 124),Z3707⟩,⟨⟨(R u65 Z441 65),(R (R Z5555 u87 87) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2517 113),(R Z4031 u72 72)⟩,⟨⟨Z593,(R (R Z6332 u16 16) u80 80),Z593,Z593⟩,⟨Z1860,(R (R Z7831 u58 58) u64 64),Z1860,Z1860⟩,Z2841,(R Z4694 u120 120)⟩,⟨⟨Z991,Z6793,Z991,Z991⟩,(R Z2053 u39 39),Z3357,(R Z4917 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4985,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,Z6856,Z1161,Z1161⟩,Z2199,Z3456⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z5268,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u96 Z1440 96),(R (R Z7412 u16 16) u80 80),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u109 Z2364 109),Z3764⟩,⟨⟨(R Z509 u106 106),(R Z5694 u120 120),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u103 Z1796 103),Z7618,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2578 49),Z4156⟩,⟨⟨Z671,Z6434,Z671,Z671⟩,(R Z1946 u46 46),Z2999,(R (R Z4768 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5069 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1330 u58 58),(R Z6968 u58 58),(R Z1330 u58 58),(R Z1330 u58 58)⟩,Z2237,Z3536⟩,⟨⟨(R Z270 u22 22),(R Z5343 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 Z1491 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3860⟩,⟨⟨Z550,Z5988,Z550,Z550⟩,⟨Z1826,(R Z7745 u58 58),Z1826,Z1826⟩,Z2628,(R (R Z4258 u84 84) u87 87)⟩,⟨⟨(R Z773 u80 80),Z6580,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1976,(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R Z4816 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5122,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1368,(R (R Z7195 u16 16) u80 80),Z1368,Z1368⟩,(R u60 (R u42 Z2256 42) 60),Z3644⟩,⟨⟨Z354,(R Z5516 u87 87),Z354,Z354⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z7465 u16 16) u58 58) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2490 49),Z3885⟩,⟨⟨Z569,(R (R Z6308 u16 16) u80 80),Z569,Z569⟩,⟨Z1848,(R Z7784 u58 58),Z1848,Z1848⟩,(R u113 Z2708 113),Z4567⟩,⟨⟨(R Z933 u84 84),Z6771,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2030,Z3319,(R Z4870 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5199 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1407,(R (R Z7298 u16 16) u80 80),Z1407,Z1407⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3715⟩,⟨⟨Z459,Z5593,Z459,Z459⟩,⟨(R u42 Z1723 42),(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u49 Z2523 49),Z4051⟩,⟨⟨Z600,(R (R (R Z6340 u16 16) u58 58) u80 80),Z600,Z600⟩,⟨Z1864,(R Z7842 u64 64),Z1864,Z1864⟩,(R (R Z2862 u24 24) u64 64),(R (R Z4737 u72 72) u87 87)⟩,⟨⟨Z998,Z6807,Z998,Z998⟩,Z2067,Z3385,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4993,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1171 u24 24),Z6863,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2217,Z3463⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z5281 u120 120),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z7417 u16 16) u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u45 Z2386 45),Z3799⟩,⟨⟨Z518,(R Z5757 u120 120),Z518,Z518⟩,⟨Z1800,(R Z7715 u58 58),Z1800,Z1800⟩,(R u49 Z2589 49),(R Z4175 u120 120)⟩,⟨⟨Z715,Z6504,Z715,Z715⟩,Z1957,(R u63 Z3018 63),(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5078 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1343,(R (R Z7069 u16 16) u80 80),Z1343,Z1343⟩,Z2241,Z3572⟩,⟨⟨Z291,(R Z5357 u84 84),Z291,Z291⟩,⟨(R u93 Z1495 93),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2467,Z3873⟩,⟨⟨Z556,Z6006,Z556,Z556⟩,⟨Z1830,(R Z7751 u58 58),Z1830,Z1830⟩,(R u60 Z2645 60),(R Z4374 u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6664 u58 58),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u103 Z2009 103),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z4829 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5133,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1388,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1388,Z1388⟩,(R u60 Z2261 60),Z3656⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5526 u87 87),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R (R (R Z7471 u16 16) u58 58) u80 80),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,(R u113 Z2508 113),(R Z3983 u72 72)⟩,⟨⟨Z579,(R (R Z6316 u16 16) u80 80),Z579,Z579⟩,⟨Z1852,(R Z7802 u64 64),Z1852,Z1852⟩,(R Z2757 u22 22),(R Z4575 u120 120)⟩,⟨⟨Z959,(R (R Z6783 u16 16) u80 80),Z959,Z959⟩,Z2044,Z3327,(R (R Z4890 u72 72) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5222 u87 87),Z141,Z141⟩,⟨Z1411,(R (R Z7305 u16 16) u80 80),Z1411,Z1411⟩,(R u109 Z2316 109),Z3722⟩,⟨⟨Z476,Z5612,Z476,Z476⟩,⟨Z1757,Z7496,Z1757,Z1757⟩,(R u49 Z2529 49),Z4084⟩,⟨⟨Z611,(R (R (R Z6348 u16 16) u64 64) u80 80),Z611,Z611⟩,Z1868,Z2893,(R Z4745 u72 72)⟩,⟨⟨Z1005,Z6833,Z1005,Z1005⟩,(R u109 Z2121 109),Z3399,(R Z4939 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5025 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1281 93),(R Z6873 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2223,Z3488⟩,⟨⟨(R u65 Z221 65),(R (R Z5327 u84 84) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1471 29),(R (R Z7436 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2409 109),Z3826⟩,⟨⟨Z539,(R Z5807 u120 120),Z539,Z539⟩,⟨Z1818,(R Z7730 u58 58),Z1818,Z1818⟩,(R u113 Z2604 113),Z4203⟩,⟨⟨(R Z722 u94 94),Z6520,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1967,(R Z3049 u124 124),(R (R Z4780 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5084 u84 84) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1353,(R (R Z7076 u16 16) u80 80),Z1353,Z1353⟩,(R u42 Z2246 42),Z3613⟩,⟨⟨Z300,(R Z5377 u84 84),Z300,Z300⟩,⟨(R u29 Z1506 29),(R (R Z7454 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2475,Z3877⟩,⟨⟨Z560,(R (R Z6110 u16 16) u80 80),Z560,Z560⟩,⟨Z1834,(R Z7758 u64 64),Z1834,Z1834⟩,Z2651,Z4451⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6716 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u103 Z2021 103),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4839 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5153 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1395,Z7259,Z1395,Z1395⟩,Z2277,Z3677⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5545 u87 87),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7476 u16 16) u58 58) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2513 113),(R Z4011 u72 72)⟩,⟨⟨(R Z587 u16 16),(R (R Z6324 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1856,(R Z7820 u58 58),Z1856,Z1856⟩,Z2787,(R Z4606 u120 120)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z6787 u16 16) u80 80),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,Z2048,Z3339,(R Z4907 u87 87)⟩⟩,⟨⟨⟨Z160,(R (R Z5231 u87 87) u120 120),Z160,Z160⟩,⟨(R u60 Z1417 60),Z7381,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2320 109),Z3738⟩,⟨⟨Z488,(R Z5643 u120 120),Z488,Z488⟩,⟨(R Z1762 u106 106),(R Z7521 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2551 113),(R Z4105 u120 120)⟩,⟨⟨(R Z616 u80 80),Z6378,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u109 Z1906 109),(R u113 Z2933 113),(R (R Z4754 u72 72) u87 87)⟩,⟨⟨(R u93 (R u86 Z1077 86) 93),Z6841,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,(R (R (R u42 Z2157 42) u46 46) u58 58),Z3432,(R (R Z4948 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4974 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1134 86) 88),Z6849,(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,Z2189,Z3452⟩,⟨⟨Z167,Z5252,Z167,Z167⟩,⟨(R u60 Z1428 60),(R (R Z7405 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2328 109),Z3761⟩,⟨⟨Z502,Z5674,Z502,Z502⟩,⟨(R Z1788 u39 39),Z7583,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2557 113),Z4151⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6400 u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1937,(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5060,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1304,(R (R (R Z6943 u16 16) u58 58) u80 80),Z1304,Z1304⟩,Z2231,Z3503⟩,⟨⟨Z247,(R (R (R Z5336 u84 84) u87 87) u120 120),Z247,Z247⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z7441 u16 16) u58 58) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 (R u103 Z2423 103) 109),Z3854⟩,⟨⟨Z545,Z5976,Z545,Z545⟩,⟨Z1823,(R Z7740 u64 64),Z1823,Z1823⟩,(R u113 Z2615 113),Z4235⟩,⟨⟨Z767,Z6548,Z767,Z767⟩,Z1973,(R u60 Z3072 60),(R (R (R Z4795 u72 72) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5111 u87 87) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1359 u94 94),(R (R Z7191 u16 16) u80 80),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u60 Z2252 60),Z3639⟩,⟨⟨(R u103 Z341 103),(R (R Z5404 u84 84) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7461 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R Z2485 u80 80),Z3882⟩,⟨⟨Z565,(R (R Z6296 u16 16) u80 80),Z565,Z565⟩,⟨Z1840,Z7776,Z1840,Z1840⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z4553⟩,⟨⟨Z907,Z6758,Z907,Z907⟩,(R u103 Z2027 103),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R Z4859 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5194 u84 84) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1403,(R Z7282 u64 64),Z1403,Z1403⟩,(R u45 Z2302 45),Z3708⟩,⟨⟨(R u65 Z446 65),(R Z5572 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7484 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2518 113),(R Z4032 u72 72)⟩,⟨⟨Z594,(R (R Z6334 u16 16) u80 80),Z594,Z594⟩,⟨Z1861,(R Z7839 u64 64),Z1861,Z1861⟩,Z2843,(R Z4733 u72 72)⟩,⟨⟨Z992,Z6795,Z992,Z992⟩,(R u103 Z2057 103),Z3359,(R Z4921 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4986,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z6857,Z1167,Z1167⟩,Z2210,Z3458⟩,⟨⟨(R Z189 u72 72),Z5271,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1442,(R (R Z7414 u16 16) u80 80),Z1442,Z1442⟩,Z2382,Z3767⟩,⟨⟨(R Z510 u106 106),(R Z5698 u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u103 Z1797 103),(R Z7622 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2579 49),Z4167⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z6436,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,(R Z1948 u46 46),(R u63 (R u60 Z3005 60) 63),(R (R Z4770 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5074 u84 84) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1335,(R Z6989 u58 58),Z1335,Z1335⟩,Z2238,Z3540⟩,⟨⟨(R u86 Z281 86),(R Z5346 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u93 Z1492 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3861⟩,⟨⟨Z551,Z5992,Z551,Z551⟩,⟨Z1827,Z7746,Z1827,Z1827⟩,(R u60 Z2633 60),(R Z4266 u84 84)⟩,⟨⟨(R Z774 u80 80),Z6608,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u103 Z2004 103),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R Z4820 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5123 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1369,(R (R Z7196 u16 16) u80 80),Z1369,Z1369⟩,(R u42 Z2257 42),Z3649⟩,⟨⟨Z357,(R (R Z5517 u87 87) u120 120),Z357,Z357⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z7466 u16 16) u80 80),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R u49 Z2505 49),(R Z3975 u72 72)⟩,⟨⟨Z573,(R (R Z6310 u16 16) u80 80),Z573,Z573⟩,⟨Z1849,(R Z7786 u64 64),Z1849,Z1849⟩,(R u113 Z2719 113),Z4568⟩,⟨⟨Z936,(R (R Z6779 u16 16) u80 80),Z936,Z936⟩,Z2041,Z3320,(R Z4871 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5202 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1408,(R (R Z7299 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2313 109),Z3716⟩,⟨⟨Z471,(R Z5594 u120 120),Z471,Z471⟩,⟨Z1735,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1735,Z1735⟩,(R u49 Z2525 49),Z4055⟩,⟨⟨Z601,(R (R Z6342 u16 16) u80 80),Z601,Z601⟩,⟨Z1865,(R Z7851 u64 64),Z1865,Z1865⟩,(R (R Z2864 u24 24) u64 64),(R Z4738 u72 72)⟩,⟨⟨Z999,Z6812,Z999,Z999⟩,(R (R Z2082 u72 72) u120 120),Z3392,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4996,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1172 u24 24),(R Z6868 u64 64),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2219,Z3464⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z5298,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u29 Z1468 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u63 (R u45 Z2394 45) 63),Z3813⟩,⟨⟨Z519,(R Z5775 u120 120),Z519,Z519⟩,⟨(R u103 Z1808 103),Z7718,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2591 49),(R Z4176 u120 120)⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z6510,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,Z1961,(R (R Z3046 u124 124) u127 127),(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5079 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1347,(R (R Z7071 u16 16) u80 80),Z1347,Z1347⟩,Z2242,Z3575⟩,⟨⟨(R u86 Z292 86),(R Z5358 u84 84),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u93 Z1497 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2469,Z3874⟩,⟨⟨Z557,Z6024,Z557,Z557⟩,⟨Z1831,(R Z7753 u64 64),Z1831,Z1831⟩,(R u60 Z2646 60),(R Z4386 u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6670 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u103 Z2010 103),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z4832 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5134 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1389,Z7240,Z1389,Z1389⟩,(R u60 Z2262 60),Z3671⟩,⟨⟨(R Z375 u16 16),(R Z5527 u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u96 (R u88 Z1641 88) 96),(R (R Z7472 u16 16) u80 80),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,(R u113 Z2509 113),(R (R Z3986 u72 72) u84 84)⟩,⟨⟨Z580,(R (R Z6318 u16 16) u80 80),Z580,Z580⟩,⟨Z1853,(R Z7805 u58 58),Z1853,Z1853⟩,(R u86 Z2770 86),(R Z4576 u120 120)⟩,⟨⟨Z960,(R (R Z6784 u16 16) u80 80),Z960,Z960⟩,Z2045,Z3333,(R (R Z4894 u72 72) u120 120)⟩⟩,⟨⟨⟨Z152,(R Z5225 u87 87),Z152,Z152⟩,⟨Z1412,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1412,Z1412⟩,(R u109 Z2317 109),Z3733⟩,⟨⟨(R u42 Z477 42),(R Z5613 u120 120),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R Z1759 u106 106),(R Z7500 u64 64),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2532 49),Z4087⟩,⟨⟨(R Z612 u80 80),Z6352,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1869,(R u113 Z2921 113),(R Z4746 u72 72)⟩,⟨⟨Z1009,(R Z6838 u64 64),Z1009,Z1009⟩,(R u109 Z2122 109),Z3422,(R Z4942 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5042,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2224,Z3489⟩,⟨⟨(R u65 Z227 65),(R (R Z5330 u84 84) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1473 29),(R (R Z7437 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3827⟩,⟨⟨Z541,(R Z5853 u120 120),Z541,Z541⟩,⟨Z1819,(R (R Z7731 u58 58) u64 64),Z1819,Z1819⟩,(R u113 Z2605 113),Z4215⟩,⟨⟨Z724,(R Z6524 u58 58),Z724,Z724⟩,Z1968,(R (R Z3050 u124 124) u127 127),(R (R (R Z4785 u72 72) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5103 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1354 u94 94),(R (R Z7080 u16 16) u80 80),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u60 Z2248 60),Z3620⟩,⟨⟨Z308,(R (R Z5378 u84 84) u120 120),Z308,Z308⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7455 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2478,Z3878⟩,⟨⟨Z561,(R (R Z6112 u16 16) u80 80),Z561,Z561⟩,⟨Z1835,(R (R Z7767 u58 58) u64 64),Z1835,Z1835⟩,(R (R Z2675 u120 120) u124 124),Z4452⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6733 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u103 Z2022 103),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4840 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5159,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1396,Z7266,Z1396,Z1396⟩,Z2286,Z3689⟩,⟨⟨(R u1 Z408 1),(R (R Z5547 u87 87) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7477 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2514 113),(R Z4025 u72 72)⟩,⟨⟨(R Z588 u16 16),(R (R Z6326 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1857,Z7821,Z1857,Z1857⟩,(R u63 Z2796 63),(R Z4607 u120 120)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (R Z6790 u16 16) u58 58) u80 80),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,Z2049,Z3341,Z4911⟩⟩,⟨⟨⟨Z163,Z5237,Z163,Z163⟩,⟨Z1421,(R Z7387 u64 64),Z1421,Z1421⟩,(R u109 Z2322 109),Z3756⟩,⟨⟨Z491,Z5663,Z491,Z491⟩,⟨(R Z1763 u106 106),Z7552,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2552 113),(R Z4107 u120 120)⟩,⟨⟨(R Z617 u80 80),Z6384,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u109 (R u103 Z1912 103) 109),(R u113 Z2934 113),(R Z4755 u72 72)⟩,⟨⟨(R u88 (R u86 Z1122 86) 88),Z6842,(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,(R (R u42 Z2158 42) u46 46),Z3433,(R Z4966 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4975 u87 87) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1137 86) 88),Z6850,(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,Z2197,Z3454⟩,⟨⟨Z176,Z5253,Z176,Z176⟩,⟨(R u60 Z1429 60),(R (R Z7409 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2357 109),Z3762⟩,⟨⟨(R Z507 u106 106),(R Z5676 u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1789,Z7586,Z1789,Z1789⟩,(R u113 Z2558 113),Z4152⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6408,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1943,(R (R Z2996 u106 106) u124 124),(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5063,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,(R (R Z6944 u16 16) u80 80),Z1307,Z1307⟩,Z2235,Z3505⟩,⟨⟨Z262,(R Z5340 u84 84),Z262,Z262⟩,⟨(R u93 Z1489 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2435,Z3858⟩,⟨⟨Z547,Z5980,Z547,Z547⟩,⟨Z1824,Z7741,Z1824,Z1824⟩,(R u113 Z2616 113),(R Z4238 u120 120)⟩,⟨⟨(R Z771 u80 80),Z6564,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1974,(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R Z4813 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5117,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1360,(R (R Z7193 u16 16) u80 80),Z1360,Z1360⟩,(R u60 (R u42 Z2254 42) 60),Z3641⟩,⟨⟨(R u103 Z344 103),(R (R Z5408 u84 84) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1567 29),(R (R Z7462 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2486 u80 80),Z3883⟩,⟨⟨Z567,(R (R Z6298 u16 16) u80 80),Z567,Z567⟩,⟨Z1846,(R Z7779 u58 58),Z1846,Z1846⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z4555⟩,⟨⟨(R Z908 u22 22),(R Z6761 u58 58),(R Z908 u22 22),(R Z908 u22 22)⟩,(R u103 Z2028 103),Z3317,(R Z4863 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5195 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1404,(R (R Z7291 u58 58) u64 64),Z1404,Z1404⟩,(R u45 Z2303 45),Z3710⟩,⟨⟨(R u65 Z447 65),(R (R Z5573 u87 87) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2519 113),(R (R Z4034 u72 72) u120 120)⟩,⟨⟨Z595,(R (R Z6336 u16 16) u80 80),Z595,Z595⟩,⟨Z1862,(R Z7840 u58 58),Z1862,Z1862⟩,Z2846,(R Z4734 u72 72)⟩,⟨⟨Z993,Z6800,Z993,Z993⟩,(R u103 Z2058 103),Z3372,(R Z4923 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4987 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1169 u24 24),Z6861,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2212,Z3460⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z5273 u120 120),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u96 Z1445 96),(R (R Z7415 u16 16) u80 80),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u45 Z2383 45),Z3793⟩,⟨⟨(R Z511 u106 106),Z5755,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u103 Z1798 103),(R Z7629 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u49 Z2586 49),Z4171⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z6448 u64 64),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1951,(R u63 (R u60 Z3006 60) 63),(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5075 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1341,(R Z7034 u58 58),Z1341,Z1341⟩,Z2239,Z3564⟩,⟨⟨Z282,(R (R Z5348 u84 84) u120 120),Z282,Z282⟩,⟨(R u93 Z1493 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3866⟩,⟨⟨Z554,Z5996,Z554,Z554⟩,⟨Z1828,(R Z7747 u64 64),Z1828,Z1828⟩,(R u60 Z2637 60),(R Z4275 u84 84)⟩,⟨⟨Z776,Z6624,Z776,Z776⟩,(R u103 Z2007 103),(R u109 (R u93 Z3150 93) 109),(R (R Z4821 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5128,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1382,(R (R (R Z7199 u16 16) u58 58) u80 80),Z1382,Z1382⟩,(R u60 (R u42 Z2258 42) 60),Z3651⟩,⟨⟨Z360,(R Z5522 u87 87),Z360,Z360⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R u113 Z2506 113),(R Z3979 u72 72)⟩,⟨⟨Z574,(R (R Z6312 u16 16) u80 80),Z574,Z574⟩,⟨Z1850,(R Z7794 u58 58),Z1850,Z1850⟩,Z2734,Z4572⟩,⟨⟨Z941,(R (R Z6780 u16 16) u80 80),Z941,Z941⟩,Z2042,Z3321,(R (R Z4872 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5203 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1409,(R (R Z7300 u16 16) u80 80),Z1409,Z1409⟩,(R u109 Z2314 109),Z3718⟩,⟨⟨(R u42 Z472 42),Z5608,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1750,Z7490,Z1750,Z1750⟩,(R u49 Z2526 49),(R Z4065 u87 87)⟩,⟨⟨Z605,(R (R Z6344 u16 16) u80 80),Z605,Z605⟩,⟨Z1866,(R (R Z7852 u58 58) u64 64),Z1866,Z1866⟩,(R (R Z2865 u24 24) u64 64),(R Z4739 u72 72)⟩,⟨⟨Z1003,(R Z6817 u64 64),Z1003,Z1003⟩,Z2083,Z3393,(R Z4933 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4998 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1173 u24 24),(R Z6871 u58 58),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2220,Z3465⟩,⟨⟨Z194,(R Z5299 u120 120),Z194,Z194⟩,⟨(R u29 Z1469 29),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2395 45),Z3818⟩,⟨⟨Z531,Z5802,Z531,Z531⟩,⟨(R u103 Z1809 103),(R Z7720 u58 58),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2602 113),(R Z4190 u84 84)⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z6516,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,Z1962,(R (R Z3047 u124 124) u127 127),(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5082 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1348,(R (R Z7074 u16 16) u80 80),Z1348,Z1348⟩,(R u42 Z2243 42),Z3589⟩,⟨⟨(R u86 Z293 86),(R (R Z5359 u84 84) u120 120),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u93 Z1498 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2472,Z3875⟩,⟨⟨Z558,(R Z6026 u64 64),Z558,Z558⟩,⟨Z1832,(R Z7756 u58 58),Z1832,Z1832⟩,Z2647,(R Z4402 u87 87)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6672 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u103 Z2013 103),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z4833 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5151,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1391,Z7257,Z1391,Z1391⟩,Z2273,Z3672⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5528 u87 87) u120 120),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u113 Z2510 113),(R (R Z3994 u72 72) u87 87)⟩,⟨⟨Z581,(R (R Z6320 u16 16) u80 80),Z581,Z581⟩,⟨Z1854,Z7806,Z1854,Z1854⟩,(R u86 Z2779 86),Z4599⟩,⟨⟨Z962,(R (R Z6785 u16 16) u80 80),Z962,Z962⟩,Z2046,Z3335,Z4904⟩⟩,⟨⟨⟨Z158,(R Z5226 u87 87),Z158,Z158⟩,⟨Z1413,Z7345,Z1413,Z1413⟩,(R u109 Z2318 109),Z3735⟩,⟨⟨(R u42 Z478 42),Z5638,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R Z1760 u106 106),Z7516,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2549 113),Z4088⟩,⟨⟨(R Z613 u80 80),Z6358,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1870,(R u113 Z2927 113),(R (R Z4747 u72 72) u120 120)⟩,⟨⟨Z1042,Z6839,Z1042,Z1042⟩,(R Z2133 u106 106),Z3424,(R Z4943 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5043 u120 120),Z35,Z35⟩,⟨(R u93 Z1287 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2225,Z3495⟩,⟨⟨(R u65 Z232 65),(R (R Z5331 u84 84) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1474 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2412 109),Z3829⟩,⟨⟨Z542,(R (R Z5970 u16 16) u80 80),Z542,Z542⟩,⟨Z1820,Z7733,Z1820,Z1820⟩,(R u113 Z2612 113),Z4219⟩,⟨⟨(R Z745 u16 16),(R Z6532 u64 64),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1969,(R u60 Z3060 60),(R (R Z4789 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5105 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1355 u94 94),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2249,Z3632⟩,⟨⟨Z314,(R Z5384 u84 84),Z314,Z314⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z7458 u16 16) u58 58) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2482,Z3879⟩,⟨⟨Z562,(R (R Z6176 u16 16) u80 80),Z562,Z562⟩,⟨Z1836,Z7769,Z1836,Z1836⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4454 u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6749 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u103 Z2024 103),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4843 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5161 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1400,(R Z7271 u64 64),Z1400,Z1400⟩,(R (R Z2291 u106 106) u124 124),Z3690⟩,⟨⟨(R u65 Z434 65),(R Z5553 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2515 113),(R Z4027 u72 72)⟩,⟨⟨(R Z590 u16 16),(R (R Z6328 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1858,(R Z7822 u64 64),Z1858,Z1858⟩,(R Z2810 u39 39),Z4675⟩,⟨⟨(R Z986 u84 84),(R (R Z6791 u16 16) u80 80),(R Z986 u84 84),(R Z986 u84 84)⟩,Z2050,Z3351,Z4915⟩⟩,⟨⟨⟨Z164,Z5242,Z164,Z164⟩,⟨(R u60 Z1422 60),(R (R Z7398 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2323 109),Z3758⟩,⟨⟨Z496,Z5666,Z496,Z496⟩,⟨Z1765,(R Z7556 u64 64),Z1765,Z1765⟩,(R u113 Z2553 113),Z4123⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6386,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1924,(R u113 Z2939 113),(R Z4756 u72 72)⟩,⟨⟨(R u88 (R u86 Z1124 86) 88),Z6846,(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,(R (R (R u42 Z2159 42) u46 46) u58 58),Z3434,(R Z4967 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20466 ok20466)
