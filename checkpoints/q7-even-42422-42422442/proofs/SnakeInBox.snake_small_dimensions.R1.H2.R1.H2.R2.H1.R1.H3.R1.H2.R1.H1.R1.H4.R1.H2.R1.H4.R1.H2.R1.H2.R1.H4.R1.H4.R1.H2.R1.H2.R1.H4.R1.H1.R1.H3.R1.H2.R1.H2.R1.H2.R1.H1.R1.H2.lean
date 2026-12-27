import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 891794095449096212) (lf 57349)) (node (lf 101716168335525) (lf 774706002963824670) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026932878649893058) (lf 8265060178308352278580) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6912794663) (lf 1130511269750145062) (lf 6912794663) (lf 6912794663))) (node (node (lf 4899282953) (lf 3539325) (lf 101166210285606) (lf 4899282953)) (node (lf 7583686697) (lf 783718699776720936) (lf 7583686697) (lf 7583686697)) (node (lf 100344827939107644646129676) (lf 9371864829330008408128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 138004682096720) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 696341) (lf 107213927120940) (lf 1062977069904658536) (lf 696341)) (node (lf 93696104730989123407757334) (lf 9297942734051098345516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 1130480481410842632) (lf 135804250415255) (lf 135804250415255)) (node (lf 138554908639412) (lf 7305649318299359805448) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 352291) (lf 1135012667535679552) (lf 352291) (lf 352291)) (node (lf 2056363) (lf 7379517380278345973806) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 747682759824424974) (lf 1827031) (lf 1827031)) (node (lf 3514795) (lf 7231952416195958210572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 134150351650836) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9297969747952281223198) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 9298239976024551850036) (lf 14430036103) (lf 14430036103)) (node (lf 108807456308923179341512744) (lf 882806692436803640) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624500363) (lf 89620801552414) (lf 118759604486200) (lf 13624500363)) (node (lf 3557187603) (lf 7896026211044618059816) (lf 3557187603) (lf 3557187603)) (node (lf 16040681615) (lf 8855355999663247949896) (lf 16040681615) (lf 16040681615)) (node (lf 16175194287) (lf 1071984265065775208) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615985488019) (lf 878307492130979886) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 8264961094718503436332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 85221278613512) (lf 778333) (lf 778333)) (node (lf 1144050111280365750) (lf 7305793433487435923464) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99517413499013) (lf 1080976068271767619) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980123837) (lf 900815588623450158) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 16845488142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 1098955282677628940) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 1044917583902015510) (lf 10000375941)) (node (lf 130303739125901) (lf 900806792530427934) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101532530700077006856) (lf 7896125297933001785398) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906726059) (lf 138001863278660) (lf 15906726059) (lf 15906726059))) (node (node (lf 112161729912964) (lf 783718705078321192) (lf 118760409792580) (lf 112161729912964)) (node (lf 101716973740197) (lf 8855337967672552390696) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965257) (lf 1080976068271833164) (lf 7583965257) (lf 7583965257)) (node (lf 7584194641) (lf 5239505895649074839560) (lf 7584194641) (lf 7584194641))) (node (node (lf 3825377289) (lf 98961684193332) (lf 3825377289) (lf 3825377289)) (node (lf 466997) (lf 9371846803936382615596) (lf 466997) (lf 466997)) (node (lf 1728715) (lf 16845438984) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 1107960283043332104) (lf 2072827) (lf 2072827))) (node (node (lf 100617059377319) (lf 139648916504660) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 8265105211006091182126) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 10403086356) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 7305739393590442262542) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3244399) (lf 91270471270436) (lf 4765048839)) (node (lf 61026049777679) (lf 9298239963929923944478) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 1044943975603830854) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 663567) (lf 783720904101576748) (lf 1044953874094161990) (lf 663567)) (node (lf 9002857885867424759956) (lf 9371909852132142661672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 1080987063388209236) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16309182643) (lf 5534689829625983565832) (lf 16309182643) (lf 16309182643))) (node (node (lf 1288081172555022350) (lf 1008906383028650038) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1007679) (lf 9298167914032467279916) (lf 1007679) (lf 1007679)) (node (lf 1024093) (lf 85221547048972) (lf 1024093) (lf 1024093)) (node (lf 14093884496544902398014) (lf 78074720927756) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825541159) (lf 1135039055815114819) (lf 3825541159) (lf 3825541159)) (node (lf 565315) (lf 7379562419573154644020) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 16845553686) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 135249460641806) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3539273) (lf 1044916484390387732) (lf 1204357)) (node (lf 128105521160359) (lf 6715398556030482104350) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026932878448541828) (lf 963869282075836468) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 137999850012710) (lf 15638257831) (lf 15638257831))) (node (node (lf 92368171745412) (lf 3441023) (lf 108862791794726) (lf 92368171745412)) (node (lf 368681) (lf 9297942731852075089960) (lf 368681) (lf 368681)) (node (lf 130306960629957) (lf 1135012667535818816) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 1269840) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10000416900) (lf 1080958476085461027) (lf 16510550134) (lf 10000416900)) (node (lf 135802505339063) (lf 7527082324569524437036) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 698140414741495816) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 6789149491433807593480) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400995) (lf 109956800512067) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 8264961095818015064110) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 891797947900542990) (lf 1826975) (lf 1826975)) (node (lf 3457297) (lf 8560117989505461846028) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 7305658333195195957270) (lf 2483101701)) (node (lf 15772000427) (lf 819741999237611550) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 7527136373262611120182) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 138001057972280) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 106501) (lf 963877533244899358) (lf 1107986671322398776) (lf 106501)) (node (lf 12282388627) (lf 7379562412976084877352) (lf 12282388627) (lf 12282388627)) (node (lf 122059348295822) (lf 1135017065582329928) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203773452463) (lf 16846225512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532423) (lf 95663149309998) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 7527136367765052981292) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 138003205914632) (lf 778323) (lf 778323)) (node (lf 9372058511608756486326) (lf 8707745983091911983112) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8412490009117514285188) (lf 1144026463994478659) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1135012671898681516) (lf 9371846805035894243374) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876163) (lf 1130494775867523092) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 14496661516) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 1108004265656238102) (lf 13221666949)) (node (lf 846771849111306380) (lf 918821191039942686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906183) (lf 9371864823832450269238) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 900812295390167080) (lf 13153992772) (lf 10671480971)) (node (lf 134702322573477) (lf 7896125290236420390952) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 8855401037858544992332) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990184) (lf 7305541231908302716936) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 153935386165256) (lf 1008913530995081268) (lf 153935386165256) (lf 153935386165256)) (node (lf 106115288719541) (lf 8855355984270085161004) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 1130484879725854732) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 1098997065461956616) (lf 2072701) (lf 2072701))) (node (node (lf 100617059360903) (lf 1080981571400237142) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 8855446057362144362542) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1130494776001740822) (lf 7047258149) (lf 7047258149)) (node (lf 3391797) (lf 9076626824669780443150) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 101166076067876) (lf 13355786375)) (node (lf 131404458745999) (lf 7379472340983537303592) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772262603) (lf 7527172407557188288576) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 1130534361642156102) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 663561) (lf 819749701120606252) (lf 129755660517446) (lf 663561)) (node (lf 1499191) (lf 9298239969427482083368) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 1144046255204073556) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852679253) (lf 666607517010395144) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671546511) (lf 1144014371850010678) (lf 10671546511) (lf 10671546511)) (node (lf 1548467) (lf 9372080991117006307372) (lf 1548467) (lf 1548467)) (node (lf 138553499295948) (lf 1130531059214909452) (lf 138553499295948) (lf 138553499295948)) (node (lf 1148555360443678910) (lf 7231790286609372577804) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 57728185999399) (lf 1144052854756982908) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 8855301945472603127860) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 882795697320525860) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 82473304375316) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1098997066267262996) (lf 1204359)) (node (lf 128104447385737) (lf 7895990176750040891422) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 1144013269855010868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1130531060959739942) (lf 16577781959) (lf 16577781959))) (node (node (lf 109962438189190) (lf 774708756708950046) (lf 14496874534) (lf 109962438189190)) (node (lf 925741) (lf 810740297540993064) (lf 925741) (lf 925741)) (node (lf 1062970472097464516) (lf 9371909865326282195008) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735787) (lf 130856380489838) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12080816260) (lf 1135001675037114412) (lf 135255500439656) (lf 12080816260)) (node (lf 100617327796375) (lf 8855247897879028072492) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 747682759421771784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 8560036922513145774088) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274378863047984037892) (lf 1080973874818842696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074925) (lf 7527136368864564609070) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 138003205963790) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375385) (lf 882782498147827724) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3539287) (lf 972878684648570902) (lf 4630618117)) (node (lf 1417261) (lf 9297978755151535980574) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 9298023804341949300790) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 1071957876786708536) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5167751181) (lf 1080950779504255006) (lf 129754720993336) (lf 5167751181)) (node (lf 1482805) (lf 8265006128515753967656) (lf 1482805) (lf 1482805)) (node (lf 1071978770662473870) (lf 9371909869724328706120) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974385) (lf 16846258284) (lf 1974385) (lf 1974385))) (node (node (lf 963857191810515078) (lf 1080971124630487086) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543159) (lf 8855301941074556616748) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1130533257969762312) (lf 1810643) (lf 1810643)) (node (lf 7852597305) (lf 972886380290555912) (lf 7852597305) (lf 7852597305))) (node (node (lf 30239724216359) (lf 123156241842260) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 8855355985369596788782) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 137998642053140) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 135249326424076) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 129752439291926) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 1008893184392724510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 1135007169977679926) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 1130534361507938372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 92364614426664) (lf 14497120324) (lf 11745222791)) (node (lf 101716973625493) (lf 9371864816135868874792) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 9298167931624653324364) (lf 16309215443) (lf 16309215443)) (node (lf 16175169768) (lf 9076428662987640897544) (lf 16175169768) (lf 16175169768))) (node (node (lf 1269899) (lf 1144013272338382900) (lf 1269899) (lf 1269899)) (node (lf 864792845495992488) (lf 1008900880974118956) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321741) (lf 1130493675819008012) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703836) (lf 127552476479496) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8486285992611741450374) (lf 1144031961552699459) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325167) (lf 9372026949020989390894) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 85222218137622) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 108861181181966) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 108862657576996) (lf 11208417415)) (node (lf 1071961176664260750) (lf 8264916056523206393896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1679437) (lf 8855337980866691924032) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 16845946950) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161191059) (lf 878307491996762156) (lf 129756868477008) (lf 14161191059)) (node (lf 30239992635415) (lf 6715398563727063498796) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 9298239994716249522262) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329169461) (lf 6124994647185017716744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15101075615) (lf 918841539252813888) (lf 15101075615) (lf 15101075615)) (node (lf 1564851) (lf 7527082325669036064814) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1130534357749841932) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 9076464693983683182604) (lf 3187075) (lf 3187075))) (node (node (lf 7046766629) (lf 7084306415907579953182) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 900818887158333492) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1130531060825522212) (lf 7986815079) (lf 7986815079)) (node (lf 3227973) (lf 7305739396888977145876) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335435) (lf 3211601) (lf 9003056024455457079316) (lf 1335435)) (node (lf 1044928033423917192) (lf 810734799982854174) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490512007) (lf 9371909858729212428340) (lf 13490512007) (lf 13490512007)) (node (lf 7584161865) (lf 1130534359494672422) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476770955) (lf 878301993499017246) (lf 8781532985775163473976) (lf 11476770955)) (node (lf 925761) (lf 9297969753449839362088) (lf 925761) (lf 925761)) (node (lf 8707854107422429315212) (lf 9372081002112122585152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 1769595) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838725143) (lf 1144021519279570988) (lf 5838725143) (lf 5838725143)) (node (lf 135801968320663) (lf 7379517379178834346028) (lf 135801968320663) (lf 135801968320663)) (node (lf 15034163414) (lf 882790748243132424) (lf 15034163414) (lf 15034163414)) (node (lf 140204310323383) (lf 828737103596027912) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 95119098552453) (lf 112155823800387) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107757) (lf 8855301942174068244526) (lf 8389107757) (lf 8389107757)) (node (lf 193520556802128) (lf 1071941932995690510) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522841) (lf 972886380558991372) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 107762206408726) (lf 9463472261)) (node (lf 7315234829) (lf 864777995511398430) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992018976014504) (lf 16845832248) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112159649513604) (lf 1135014319085289502) (lf 891820483728162884) (lf 112159649513604)) (node (lf 93089501971846011145191444) (lf 7527172394363048755240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 9372026963314640552008) (lf 6510223437) (lf 6510223437)) (node (lf 62129856913489) (lf 1130538762775740532) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026205551422750854) (lf 819754099167117364) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 466999) (lf 900814489111822380) (lf 466999) (lf 466999)) (node (lf 1827027) (lf 1130537656016338952) (lf 1827027) (lf 1827027)) (node (lf 206716105719864) (lf 118756383260680) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 88859811120685952419553314) (lf 131954482479188) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341879) (lf 1008901980485746734) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1071941933398343700) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 6789149494732342476814) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 6789149506826970382372) (lf 2617368583)) (node (lf 3154436111) (lf 8855401012569777553438) (lf 3154436111) (lf 3154436111)) (node (lf 972888033719779464) (lf 9298122883533751631926) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091627) (lf 16845930564) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 122893) (lf 1080956280485314600) (lf 1044943972181082182) (lf 122893)) (node (lf 134702859460757) (lf 1144006672785244200) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 9372081008709192351820) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 639585919246123016) (lf 16443662547) (lf 16443662547))) (node (node (lf 156136825651212) (lf 100066497560630) (lf 156136825651212) (lf 156136825651212)) (node (lf 105565532881064) (lf 8855401020266358947884) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389369941) (lf 882790748511567884) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 5460875833932270125068) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2751782949) (lf 1135030264486920288) (lf 2751782949) (lf 2751782949)) (node (lf 1441187619047702584) (lf 7896026217641687826484) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 1130534358420930582) (lf 16443580645) (lf 16443580645)) (node (lf 3440955) (lf 1107963581578215438) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73735) (lf 3391869) (lf 127554355527716) (lf 73735)) (node (lf 4362461229) (lf 6715398561528040243240) (lf 4362461229) (lf 4362461229)) (node (lf 59928551661581) (lf 7896125303430559924288) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 138004279394384) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7748434236364146507923) (lf 918828887084392492) (lf 15838576720) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 783720898799976492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881991) (lf 9372026976508780085344) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980596) (lf 972859992011096072) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 15033958558) (lf 1008913531800387648) (lf 15033958558) (lf 15033958558)) (node (lf 1466539) (lf 8855247898978539700270) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 10403020812) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 82472767504396) (lf 3326211) (lf 3326211))) (node (node (lf 3825541129) (lf 8855193846986918133790) (lf 3825541129) (lf 3825541129)) (node (lf 97926681115943859833552900) (lf 9298059832039456702516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 11007123492) (lf 7449927751) (lf 7449927751)) (node (lf 3211591) (lf 9002839851673342902292) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 972886381095862292) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 7895981169550786134046) (lf 92919941079177) (lf 92919941079177)) (node (lf 918844288368394372) (lf 8855355988668131672116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040927463) (lf 891803996086911014) (lf 16040927463) (lf 16040927463))) (node (node (lf 4899282953) (lf 3359103) (lf 882796791798988838) (lf 4899282953)) (node (lf 532527) (lf 7895990182247599030312) (lf 532527) (lf 532527)) (node (lf 100344827939109294114897932) (lf 963875879145603136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007367613317292) (lf 138005084799056) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704687637) (lf 963864889196724268) (lf 15571026024) (lf 5704687637)) (node (lf 101717107957927) (lf 9371729710346070769708) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 698136016694919176) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 972867688592605192) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 1135014321366990912) (lf 417827) (lf 417827)) (node (lf 2056347) (lf 7527091332868290822190) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 1130494775464869902) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 7305739392490930634764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3424597) (lf 135249863294996) (lf 1089541)) (node (lf 3154485291) (lf 9371756724247253647390) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 9372026952319524274228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1130511270958104632) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 86867056287774) (lf 1044936275599687736) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 8264961092519480180776) (lf 12282405043) (lf 12282405043)) (node (lf 14966907023) (lf 9298077857433082495048) (lf 14966907023) (lf 14966907023)) (node (lf 17114718443) (lf 1130534363923857512) (lf 17114718443) (lf 17114718443))) (node (node (lf 118208171532435) (lf 900827139535339566) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 8855256905078282829868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 137997836746760) (lf 761939) (lf 761939)) (node (lf 1144050111280234678) (lf 882780299124572168) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 125906229502117) (lf 1080976073842098252) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 7896107279136445759534) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1130485979774369812) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1107962482066587660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 1062931982679932950) (lf 11074117765)) (node (lf 130304812884133) (lf 7896107270340352737310) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125765) (lf 8265060179407863906358) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 118760410406980) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 810740302842593320) (lf 1044942872669454404) (lf 1171471)) (node (lf 101716973740181) (lf 9298059825442386935848) (lf 101716973740181) (lf 101716973740181)) (node (lf 7584096337) (lf 1135019264605585484) (lf 7584096337) (lf 7584096337)) (node (lf 7584161873) (lf 5460866824533992112136) (lf 7584161873) (lf 7584161873))) (node (node (lf 1261038683465875464) (lf 963869287243235380) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362543145) (lf 918828887621337132) (lf 4362543145) (lf 4362543145)) (node (lf 2056403) (lf 698136016963354636) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 9127460872) (lf 2089211) (lf 2089211))) (node (node (lf 127005338443943) (lf 139646433132611) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575599) (lf 8855401021365870575662) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 16845537300) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 828740402130911246) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 7231952429390097743908) (lf 9597689991)) (node (lf 96218744414351) (lf 9372080983420424912926) (lf 96218744414351) (lf 96218744414351)) (node (lf 7181279307) (lf 9298239977124063477814) (lf 7181279307) (lf 7181279307)) (node (lf 130307900154029) (lf 1130531063107223622) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 106505) (lf 878297596391964716) (lf 1098997069622706246) (lf 106505)) (node (lf 9002839869819446395028) (lf 8855446054063609479208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509764628) (lf 1135030259721961556) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9224480056519836713138) (lf 6051198663690790535176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1288081174635470870) (lf 1008913531129298998) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 417835) (lf 9371954890327439704108) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 137998105182220) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 6051198665889813790732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2751782921) (lf 1135039060579942512) (lf 2751782921) (lf 2751782921)) (node (lf 581699) (lf 7527136372163099492404) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 747687708499165220) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 675621313334919188) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1062930883168305172) (lf 1335429)) (node (lf 128104447402121) (lf 7084333437505344225310) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 1008905279020630068) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 118758397141030) (lf 16577847527) (lf 16577847527))) (node (node (lf 109960357789828) (lf 3506559) (lf 1044926379995037734) (lf 109960357789828)) (node (lf 7583670313) (lf 7084360464600666636328) (lf 7583670313) (lf 7583670313)) (node (lf 121509793800333) (lf 1144019866924777536) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 2056272) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12080816274) (lf 1080958479508570156) (lf 129757942218856) (lf 12080816274)) (node (lf 101717107859607) (lf 810742496564248620) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 1130485978969063432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 7305658325498614562824) (lf 7986667575) (lf 7986667575))) (node (node (lf 1466531) (lf 109964249694280) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 9297978763947629002798) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 1130512367651176462) (lf 17114587295) (lf 17114587295)) (node (lf 3162391) (lf 9076626823570268815372) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 9076545764274534137878) (lf 4630585349)) (node (lf 11745452171) (lf 7896026205547059920926) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 864791189650931766) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388457) (lf 138003206307896) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 368653) (lf 1008895937332641822) (lf 12348686392) (lf 368653)) (node (lf 16308953267) (lf 7527136365566029725736) (lf 16308953267) (lf 16308953267)) (node (lf 130855441318030) (lf 1144024264971288648) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040911023) (lf 1071986464089030764) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 1008901984982138926) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 864785692092792876) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 1044920334828765192) (lf 680011) (lf 680011)) (node (lf 7986913385) (lf 9002893888271801679880) (lf 7986913385) (lf 7986913385))) (node (node (lf 8412526037914533249156) (lf 1144026468625399884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 918829987132964910) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 828747553519894548) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 127552744914956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 14496743446) (lf 13221798021)) (node (lf 1062952877763674276) (lf 7896125284738862252062) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502125705) (lf 963870381587464246) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 1062957274601717828) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 900827139132686376) (lf 1044953873959944260) (lf 11745222795)) (node (lf 134702322573461) (lf 8265060171711282511912) (lf 134702322573461) (lf 134702322573461)) (node (lf 7718215763) (lf 9298122895628379537484) (lf 7718215763) (lf 7718215763)) (node (lf 132507124990184) (lf 630578719991365640) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 153935386148872) (lf 1080962877555081268) (lf 153935386148872) (lf 153935386148872)) (node (lf 101717107974313) (lf 9298077842039919706156) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956932425629850) (lf 698140415009931276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675216444) (lf 1108004264716713992) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127005875364007) (lf 1135024764781297750) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 9298167915131978907694) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 1130504671606538262) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 101164599672846) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3408249) (lf 7305793448880598712356) (lf 10134610055)) (node (lf 855780147877691534) (lf 7527046293573482151976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758980235) (lf 900825484228100160) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 1130537660177088582) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1225023080049508360) (lf 878301994438541356) (lf 134153707094086) (lf 1225023080049508360)) (node (lf 31339772698647) (lf 9372026945722454507560) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617996332616565440534) (lf 1144052852273938516) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389566549) (lf 972858892499451912) (lf 8389566549) (lf 8389566549))) (node (node (lf 12819095703) (lf 1144021519950659638) (lf 12819095703) (lf 12819095703)) (node (lf 1548459) (lf 6715425586424339398702) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1062934733606715404) (lf 1826911) (lf 1826911)) (node (lf 1148555360443547838) (lf 666609716033650700) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727112241161) (lf 1144052852273938499) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 9298023803242437673012) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 891802896575283236) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 9002749779680795328532) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1108004265522020372) (lf 1335431)) (node (lf 128105521160329) (lf 8264925058224903012382) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736550504384708614) (lf 8265105214304626065460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 1062940781927301158) (lf 16577781927) (lf 16577781927))) (node (node (lf 109962438189188) (lf 878296495940796446) (lf 127554489745446) (lf 109962438189188)) (node (lf 532521) (lf 7896017203845363302440) (lf 532521) (lf 532521)) (node (lf 990904631520952460) (lf 9298167925027583557696) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194347) (lf 138004682965102) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 1135001672419401772) (lf 130857722298476) (lf 1237015)) (node (lf 135801968418983) (lf 9297969755648862617644) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 1130494775062216712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 91268592222216) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414891845003001860) (lf 1135017065582231619) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 499765) (lf 864786791604420654) (lf 499765) (lf 499765)) (node (lf 193520556818524) (lf 1044920335231418382) (lf 193520556818524) (lf 193520556818524)) (node (lf 3408153) (lf 972885281047347212) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 8560117995003019984918) (lf 2483200005)) (node (lf 3020251173) (lf 9371765731446508404766) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874309) (lf 9371810780636921724982) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461608) (lf 1130534360702631992) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112711552835723) (lf 1080971123556745246) (lf 130854232637496) (lf 112711552835723)) (node (lf 31339638464533) (lf 8855301938875533361192) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 9298167929425630068808) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 1130537662861443182) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851410) (lf 1135002774548742190) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543159) (lf 9298023798844391161900) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 1071941932593037320) (lf 1810635) (lf 1810635)) (node (lf 206716105818216) (lf 8560181037701221892104) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 30239724199943) (lf 123151745450051) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523358271) (lf 9298077843139431333934) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 138003206012948) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 666610815545278478) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 130851950936086) (lf 1543577607)) (node (lf 1062952877763625100) (lf 1080950779504394270) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595131529) (lf 1144014369366638646) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 1130537660042870852) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745353871) (lf 107213658685480) (lf 127556503011396) (lf 11745353871)) (node (lf 134702591025317) (lf 1008898681950863400) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 76974940848136) (lf 1990771) (lf 1990771))) (node (node (lf 156134677839884) (lf 864791194952532022) (lf 156134677839884) (lf 156134677839884)) (node (lf 105565532897460) (lf 1080958476085788716) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389402717) (lf 747682759690207244) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703804) (lf 129751499767816) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8486322021408760414342) (lf 1080987066810892384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325151) (lf 9372080992216517935150) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 138003206029334) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 118756785913870) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 11006509092) (lf 13355901063)) (node (lf 1071961176664227982) (lf 8855211866882985787432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162629) (lf 9298059838636526469184) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 14496784464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 900814488306475052) (lf 134154915053648) (lf 12013723795)) (node (lf 65424633258007) (lf 7084333445201925619756) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 9372026971011221946454) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 6789077433839769534472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1573022) (lf 105564055699520) (lf 1573022) (lf 1573022)) (node (lf 1564843) (lf 810743596075876398) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1098963530625744908) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 81373255860236) (lf 3195139) (lf 3195139))) (node (node (lf 31338833158153) (lf 7379454321087469649950) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 7896107282434980642868) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 1062939682415673380) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 828743700665794580) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597579) (lf 3244369) (lf 127553281785876) (lf 1597579)) (node (lf 8560118005452542083208) (lf 7896017198347805163550) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127008023060679) (lf 8855446060660679245876) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161833) (lf 1130537658029604902) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624254603) (lf 900806791724818462) (lf 107764488110136) (lf 13624254603)) (node (lf 11216124835161132335144) (lf 7084369471799921393704) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1062970472097415308) (lf 918844280784126024) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058031) (lf 2056408) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838921751) (lf 810743601377476654) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 7527091331768779194412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564376776) (lf 1130511267736879112) (lf 14564376776) (lf 14564376776)) (node (lf 140204310192311) (lf 972878683709046792) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125905692598437) (lf 112163272949836) (lf 125905692598437) (lf 125905692598437)) (node (lf 1024061) (lf 9298023799943902789678) (lf 1024061) (lf 1024061)) (node (lf 15101321433) (lf 1130534357884059662) (lf 15101321433) (lf 15101321433)) (node (lf 3375389) (lf 8560181039900245147660) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 891795194960723990) (lf 10000343173)) (node (lf 59926403915789) (lf 8855301933377975222302) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532530700077023300) (lf 8855337975369133785142) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449976939) (lf 891820488761327684) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 1144001175226966046) (lf 972886384317087812) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 900812290088566824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965261) (lf 9372081006510169096264) (lf 7583965261) (lf 7583965261)) (node (lf 7584211049) (lf 16375832692) (lf 7584211049) (lf 7584211049))) (node (node (lf 1543675913) (lf 864790095440904244) (lf 1543675913) (lf 1543675913)) (node (lf 4362543157) (lf 7896107278036934131756) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 1107970729612066824) (lf 1827019) (lf 1827019)) (node (lf 206715971502136) (lf 1044909887320621064) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 88859811084653856798556166) (lf 138549404860500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 1080959575597416494) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1130537656821645332) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 747675608838094862) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3309933) (lf 7305658340891777351716) (lf 4764852231)) (node (lf 7449468967) (lf 9298122870339612098590) (lf 7449468967) (lf 7449468967)) (node (lf 1044945627757707400) (lf 9371909859828724056118) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057873101) (lf 108862053679174) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5435940877) (lf 1134999476013858856) (lf 1062958370958999622) (lf 5435940877)) (node (lf 134702322458773) (lf 8265105207707556298792) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879364) (lf 1008923970718318676) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662515) (lf 972855593964519432) (lf 16443662515) (lf 16443662515))) (node (node (lf 1279072875734794252) (lf 100061195821110) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 516157) (lf 9298122878036193493036) (lf 516157) (lf 516157)) (node (lf 761941) (lf 1130511268005314572) (lf 761941) (lf 761941)) (node (lf 2089087) (lf 6789041407241773760524) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174565) (lf 1144037461594194016) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575609) (lf 8264961099116549947444) (lf 12953575609) (lf 12953575609)) (node (lf 15638241477) (lf 1130537656955863062) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 9530114062) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899020807) (lf 3416479) (lf 7231952430489609371686) (lf 4899020807)) (node (lf 385069) (lf 7084333443002902364200) (lf 385069) (lf 385069)) (node (lf 100344827939109294114947140) (lf 8265060184905422045248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167084) (lf 129752774836304) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1220629) (lf 918841537910636588) (lf 15972810832) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7895990184446622285868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 9372081019704308629600) (lf 122610110881943) (lf 122610110881943)) (node (lf 138554908754100) (lf 82472499068936) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1835200) (lf 1080969474624847936) (lf 1835200) (lf 1835200)) (node (lf 1466523) (lf 9297969756748374245422) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 16845471756) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 6789140486433576091660) (lf 3350935) (lf 3350935))) (node (node (lf 7046897705) (lf 6420241643651337650206) (lf 7046897705) (lf 7046897705)) (node (lf 125907840344261) (lf 9371846808334429126708) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 16845668388) (lf 7449927719) (lf 7449927719)) (node (lf 3260743) (lf 101165002326036) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1106053) (lf 3424585) (lf 108861583835156) (lf 1106053)) (node (lf 128104447402149) (lf 8264916051025648255006) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 9298077846437966217268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1130512369261789222) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111943) (lf 3383707) (lf 891803991053746214) (lf 110512261111943)) (node (lf 7583834159) (lf 8264925063722461151272) (lf 7583834159) (lf 7583834159)) (node (lf 130305886871749) (lf 1008911876090396736) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 135250333057104) (lf 1957999) (lf 1957999))) (node (node (lf 5704687637) (lf 1008900885470511148) (lf 15839461484) (lf 5704687637)) (node (lf 135802102669491) (lf 7084360466799689891884) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 698139315229851656) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800691) (lf 8560027915313891016712) (lf 8523800691) (lf 8523800691))) (node (node (lf 1351843) (lf 918844280247222339) (lf 1351843) (lf 1351843)) (node (lf 9224227824150015983770) (lf 819750795330633774) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 1130504671069667342) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 828739302619283468) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3473749) (lf 9076536757075279380502) (lf 872488965)) (node (lf 11745468587) (lf 7379517371482252951582) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 9372080995515052818484) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 1130512370469748792) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 107212987596830) (lf 1062950674377605176) (lf 1155085)) (node (lf 12148170899) (lf 9297978760649094119464) (lf 12148170899) (lf 12148170899)) (node (lf 16040648847) (lf 9371864833728054919240) (lf 16040648847) (lf 16040648847)) (node (lf 16040943791) (lf 1130537662458789992) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145171) (lf 918841538044854318) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 9297978762848117375020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 118757658787848) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 972885280778911752) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125905692565637) (lf 1135019264605519939) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980091061) (lf 8855337970971087274030) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 738671711003901972) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 9395896332) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 1098960780235767830) (lf 13221601413)) (node (lf 130303739076749) (lf 9298059819944828796958) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 8855355989767643299894) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 138003206406212) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154370575) (lf 819747502097350696) (lf 1062957271447371844) (lf 3154370575)) (node (lf 134702591025331) (lf 9371846801737359360040) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716473473078755400) (lf 1144026463994544204) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107241) (lf 6124949611188743929864) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 153933104447496) (lf 1008905283517022260) (lf 153933104447496) (lf 153933104447496)) (node (lf 532537) (lf 7896125292435443646508) (lf 532537) (lf 532537)) (node (lf 1728667) (lf 698139315498287116) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 1044953869933412360) (lf 2056435) (lf 2056435))) (node (node (lf 100616656707719) (lf 139651063988308) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575583) (lf 9298122879135705120814) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 738675561106538518) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 972878684111699982) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3342703) (lf 8560118002699601379364) (lf 10134560903)) (node (lf 131403384971407) (lf 6420241649148895789096) (lf 131403384971407) (lf 131403384971407)) (node (lf 12175328511995280900106) (lf 9372026953419035902006) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104396091621) (lf 1062958374113345606) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435924489) (lf 810742501865848876) (lf 14497136710) (lf 5435924489)) (node (lf 9002857884217955877012) (lf 9298167911833444024360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1144037459110920276) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 6124985639985762959368) (lf 2007157) (lf 2007157))) (node (node (lf 1288081174635470862) (lf 1080963977066709046) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11585104751533025017898) (lf 9298239971626505338924) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980386013) (lf 118757658820620) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 6124985642184786214924) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046766631) (lf 1144046255204073539) (lf 7046766631) (lf 7046766631)) (node (lf 614467) (lf 864790090139303988) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1130494776941264932) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 972859992816402452) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1098959680724140052) (lf 1597573)) (node (lf 101716168319113) (lf 7379481342685233922078) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736550504451858498) (lf 1080962874132299828) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 138003206160422) (lf 16040911047) (lf 16040911047))) (node (node (lf 900812293645844612) (lf 3539327) (lf 1071947978161913894) (lf 900812293645844612)) (node (lf 532525) (lf 7379508369780556333096) (lf 532525) (lf 532525)) (node (lf 130305886822541) (lf 8855401031261475225664) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332567834670) (lf 138004280311912) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 98966046916740) (lf 1080958476085649452) (lf 130857453863016) (lf 98966046916740)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 738675560167014408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260727) (lf 747672310303211528) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351717) (lf 963880284506996808) (lf 1351717) (lf 1351717)) (node (lf 532541) (lf 9371765740242601426990) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 85221681266702) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 101164465455116) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 91269531746326) (lf 1409392645)) (node (lf 15772016811) (lf 8264961087021922041886) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 7896071254737473241142) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 1130531062167699512) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 630797) (lf 1008893184392585246) (lf 14497022008) (lf 630797)) (node (lf 16308920467) (lf 864783493069537320) (lf 16308920467) (lf 16308920467)) (node (lf 130856783528078) (lf 8855401035659521736776) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718383) (lf 1130534364192292972) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145159) (lf 1008913530592428078) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655861) (lf 7896071249239915102252) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844770111562) (lf 1130531058946473992) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 7986913337) (lf 107761266884616) (lf 7986913337) (lf 7986913337))) (node (node (lf 8412526040113556504708) (lf 117658683621460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 7896125293534955274286) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 882790749048438804) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 129751768203276) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 8707908120375079010326) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 8855355976573503766558) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147913) (lf 1008906378532257846) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 1130533261996294212) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 96217938911367) (lf 918826688060915747) (lf 1062968272469459012) (lf 96217938911367)) (node (lf 103916265447589) (lf 8855355982071061905448) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 9371909871923351961676) (lf 5704933395) (lf 5704933395)) (node (lf 16175186156) (lf 972854494452875272) (lf 16175186156) (lf 16175186156))) (node (node (lf 1302683) (lf 1135006073083625524) (lf 1302683) (lf 1302683)) (node (lf 106115288719529) (lf 9371864818334892130348) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 1130485979237498892) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 14496628744) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6715398561535624495238) (lf 1135024762163740739) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114325175) (lf 9371954891426951331886) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 882790749182656534) (lf 7315693637) (lf 7315693637)) (node (lf 3506485) (lf 882783597659455502) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 8560172045895129923620) (lf 11208351879)) (node (lf 1071961176664260774) (lf 774711500521963560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1925323) (lf 7896107289032050409536) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 1130538759688732742) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 135253218738246) (lf 1543675923)) (node (lf 65424767508519) (lf 9372080988917983051816) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 8855446079352376918102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566517) (lf 8559955857719852957704) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819095695) (lf 900825483422752832) (lf 12819095695) (lf 12819095695)) (node (lf 1548443) (lf 7084360467899201519662) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 1130533258238197772) (lf 6510338135) (lf 6510338135)) (node (lf 1148555359906676926) (lf 972858892767887372) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3825541157) (lf 1144052856904466556) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 9371810779537410097204) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1130512369127571492) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 9002758786880050085908) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 14496727060) (lf 1597575)) (node (lf 828755251310133384) (lf 7084360459103108497438) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430052551) (lf 8855401024664405458996) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 1130533259983028262) (lf 15503777959) (lf 15503777959))) (node (node (lf 9814001136676590682123) (lf 783715955963707422) (lf 882806687403638840) (lf 9814001136676590682123)) (node (lf 7583834153) (lf 8264952085320225423400) (lf 7583834153) (lf 7583834153)) (node (lf 1062962225558880396) (lf 9298239982621621616704) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090799) (lf 138005085618292) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3691175955) (lf 1135014320024813612) (lf 135256305746036) (lf 3691175955)) (node (lf 135801968418967) (lf 9371756731943835041836) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 828747552714588168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 7231952413996934955016) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88255274414894044026257412) (lf 1144024267454660680) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107765) (lf 7896071250339426730030) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1130531059349127182) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424537) (lf 107761535320076) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 101165136543766) (lf 4630683653)) (node (lf 3020201997) (lf 7379562407478526738462) (lf 3020201997) (lf 3020201997)) (node (lf 44535120437257) (lf 7527172402059630149686) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 1130537659237564472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835717) (lf 1134996726899245086) (lf 134152767569976) (lf 112711552835717)) (node (lf 64325255864357) (lf 9298023796645367906344) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 9371954905720602493000) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946257) (lf 1130538762373087342) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870385950048390) (lf 1135014320159031342) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655849) (lf 9371810775139363586092) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 1130534357481406472) (lf 2056413) (lf 2056413)) (node (lf 206716105818168) (lf 9002902895471056437256) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 56628540203047) (lf 123158389325908) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 9371864819434403758126) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1044920335634071572) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 82472901722126) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 134150485868566) (lf 2617319431)) (node (lf 1433647) (lf 1134993975838146590) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 8265105215404137693238) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 1130538759554515012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 1008898686447255592) (lf 129755526299716) (lf 783713206178758790)) (node (lf 134702591025301) (lf 1080956277062533160) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 9298239989218691383372) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 5460875831733246869512) (lf 7986913395) (lf 7986913395))) (node (node (lf 156136825323532) (lf 864791188510081078) (lf 156136825323532) (lf 156136825323532)) (node (lf 101717040857256) (lf 1144008871808499756) (lf 101717040857256) (lf 101717040857256)) (node (lf 794717) (lf 828747552983023628) (lf 794717) (lf 794717)) (node (lf 1139548161054572732) (lf 134149546344456) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8486322024707295297670) (lf 1080987068958376032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588483047582) (lf 7084369478396991160372) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778560549) (lf 1130531059885998102) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 1044913185855504398) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 1062968270321975332) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 9371720700947792756776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 9371846814931498893376) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 16846094416) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 918828887084204067) (lf 1769552) (lf 14161207443)) (node (lf 34638307581975) (lf 7379481350381815316524) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415315) (lf 9372081014206750490710) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461493) (lf 7305586267904576503816) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1835166) (lf 105558753960000) (lf 1835166) (lf 1835166)) (node (lf 1564827) (lf 7896017207143898185774) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1130537656284774412) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 675616915288408076) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999397) (lf 756691604454309918) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 8265042163909842763828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1130533259848810532) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 972878684514353172) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335443) (lf 3162451) (lf 129752305074196) (lf 1335443)) (node (lf 1044936279962468488) (lf 8264952079822667284510) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118210990497927) (lf 9298167918430513791028) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 1130538757541249062) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 918821190502998046) (lf 8560181064089500958776) (lf 11476787339)) (node (lf 1466419) (lf 7527091329569755938856) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 7896125307828606435400) (lf 16040681671) (lf 16040681671)) (node (lf 17114734831) (lf 1062977065811017832) (lf 17114734831) (lf 17114734831))) (node (node (lf 47832447049751) (lf 819750800632234030) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 819749695819005996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687688) (lf 891797947497889800) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805189939383) (lf 8560117987306438590472) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99517145063557) (lf 963882481382768716) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559221) (lf 9371810776238875213870) (lf 12953559221) (lf 12953559221)) (node (lf 15101305049) (lf 1130537656418992142) (lf 15101305049) (lf 15101305049)) (node (lf 3391773) (lf 118756651696140) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 108861718052886) (lf 11074084997)) (node (lf 95119232770189) (lf 9298023791147809767454) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101424440460528091144) (lf 9298059833138968330294) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040960235) (lf 1130512371275055172) (lf 16040960235) (lf 16040960235))) (node (node (lf 112161729912970) (lf 774711505823563816) (lf 8560181070686570725444) (lf 112161729912970)) (node (lf 93091568025198314593337364) (lf 7896107275837910876200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 963882476215369804) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 16846323828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825393685) (lf 900818886352986164) (lf 3825393685) (lf 3825393685)) (node (lf 4362543157) (lf 8855337969871575646252) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 1130538755527983112) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 1062924286098538504) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120682653817520134) (lf 138546787287107) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341871) (lf 1135002771931168814) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1107970730417373204) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 91268994875406) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3342701) (lf 972868789983297572) (lf 2617434119)) (node (lf 7449468943) (lf 9371909846634584522782) (lf 7449468943) (lf 7449468943)) (node (lf 1044953874296258696) (lf 8855446061760190873654) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057873069) (lf 138001997496390) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122889) (lf 1134999473396146216) (lf 1098987168514834502) (lf 122889)) (node (lf 6936804533563976614036) (lf 8855401018067335692328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200348022960848916) (lf 1080981565829988436) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880275) (lf 9076437670186895654920) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302559) (lf 963870386754863158) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 9371909854331165917228) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 891797947766325260) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529118) (lf 639588118269378572) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 22542605918217) (lf 1144037463741677664) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559225) (lf 8855256909476329340980) (lf 12953559225) (lf 12953559225)) (node (lf 15638241445) (lf 1130538756467507222) (lf 15638241445) (lf 15638241445)) (node (lf 3522875) (lf 14496677902) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335881) (lf 3441021) (lf 8560118003799113007142) (lf 335881)) (node (lf 7583686701) (lf 7379481348182792060968) (lf 7583686701) (lf 7583686701)) (node (lf 100344237589254090412032012) (lf 8855355995265201438784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855504637150434525356) (lf 138004547862608) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 172051) (lf 94568939421740) (lf 16375513168) (lf 172051)) (node (lf 93696104730989123407855638) (lf 8264925065921484406828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 9372081028500401651824) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615604) (lf 6125057697579801018376) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 303139) (lf 1080969471201927232) (lf 303139) (lf 303139)) (node (lf 2056371) (lf 9371756733043346669614) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1130485979371716622) (lf 17114603743) (lf 17114603743)) (node (lf 3416479) (lf 972867688861040652) (lf 3416479) (lf 3416479))) (node (node (lf 7046766601) (lf 7084324430306089467934) (lf 7046766601) (lf 7046766601)) (node (lf 112713432342661) (lf 918833285667848244) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 1130504672680280102) (lf 7986798663) (lf 7986798663)) (node (lf 3293511) (lf 882786896194338836) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1138821) (lf 3457353) (lf 118757188567060) (lf 1138821)) (node (lf 101716168335497) (lf 9297933719155262193694) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026930679425286276) (lf 9371864822732938641460) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 91269867634726) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111941) (lf 3408255) (lf 8560181054193896308774) (lf 110512261111941)) (node (lf 925743) (lf 8855220874082240544808) (lf 925743) (lf 925743)) (node (lf 112713566560397) (lf 1080969471202066496) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 138005219033168) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 98966046916740) (lf 1008913530458210348) (lf 16376332404) (lf 98966046916740)) (node (lf 105015777091751) (lf 7379508371979579588652) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 1130484879457419272) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800663) (lf 90169080578056) (lf 8523800663) (lf 8523800663))) (node (node (lf 1368227) (lf 918844288233209928) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 882790748645785614) (lf 2089183) (lf 2089183)) (node (lf 3490059) (lf 972878683977482252) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 90170020102166) (lf 1409359877)) (node (lf 11611234443) (lf 7527091324072197799966) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 7379562420672666271798) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608430249) (lf 101165472284728) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 106507) (lf 963857187447791646) (lf 1098979471933440056) (lf 106507)) (node (lf 16308936883) (lf 9371765736944066543656) (lf 16308936883) (lf 16308936883)) (node (lf 130856783528134) (lf 1080973869248577608) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718439) (lf 1130538761970434152) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615985488007) (lf 95668451049518) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 7379562415175108132908) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 118756383612936) (lf 1007709) (lf 1007709)) (node (lf 1144050110474928310) (lf 8560172030501967134728) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8412526040113757855906) (lf 1135019269370642508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091053) (lf 9298059828740921819182) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 747682760227078164) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 1062968268711362572) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 10066984982) (lf 11074183301)) (node (lf 130304812884109) (lf 9371846796239801221150) (lf 130304812884109) (lf 130304812884109)) (node (lf 110514274869385) (lf 9298077847537477845046) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 1044942876092203076) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911371) (lf 864783498371137576) (lf 1098986069003206724) (lf 96217938911371)) (node (lf 99517816152213) (lf 918826688598081576) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 132507124990184) (lf 6789032397843495747592) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 153935386165268) (lf 1008905279020490804) (lf 153935386165268) (lf 153935386165268)) (node (lf 466985) (lf 8265060173910305767468) (lf 466985) (lf 466985)) (node (lf 2056395) (lf 666609718919331852) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 1071975467697684488) (lf 2056427) (lf 2056427))) (node (node (lf 127005875314855) (lf 1080981569252753494) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114341567) (lf 9371909855430677545006) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 747682760361295894) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 8560117990604973473806) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 9076626836764408348708) (lf 11208302727)) (node (lf 131403384938639) (lf 7084324435803647606824) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679563) (lf 9372080996614564446262) (lf 1679563) (lf 1679563)) (node (lf 132507057823949) (lf 1130533262130511942) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 663565) (lf 810742495423397932) (lf 127556637229126) (lf 663565)) (node (lf 9002857885867424645268) (lf 9371954888128416448552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 1135039055815114836) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566579) (lf 6789068426640514777096) (lf 8389566579) (lf 8389566579))) (node (node (lf 10551960982613777367054) (lf 1135007172595253302) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564861) (lf 9372026947921477763116) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1044920335097200652) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 6789068428839538032652) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 31338833174537) (lf 1144046259834699888) (lf 31338833174537) (lf 31338833174537)) (node (lf 680003) (lf 8265006135112823734324) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 828752501791981604) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 9002686729286012026900) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 9932767252) (lf 1138823)) (node (lf 128105521160357) (lf 783713202218582046) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736542807803314182) (lf 1135006070466052148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 1044926383417786406) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 756694358199435294) (lf 11140726822) (lf 900812293645844612)) (node (lf 7583834157) (lf 7527082322370501181480) (lf 7583834157) (lf 7583834157)) (node (lf 130306960629901) (lf 9298122889031309770816) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503521126143666995246) (lf 138004548747372) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 98966046916740) (lf 1080971124496269356) (lf 134155988795496) (lf 98966046916740)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 1130493675550572552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 972868788104249352) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078370853) (lf 1080973869248479299) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389140541) (lf 7379562416274619760686) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 137998239399950) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293463) (lf 7305793435686459179020) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 828744800177422358) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 8855256897381701435422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 8855301946572114755638) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 1130533261190987832) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5167751181) (lf 1080953531370700830) (lf 127555697705016) (lf 5167751181)) (node (lf 8929043885775664726162) (lf 7896071247040891846696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130856783495310) (lf 9298122893429356281928) (lf 130856783495310) (lf 130856783495310)) (node (lf 9372026984762366017710) (lf 1130537662727225452) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 819742003734659206) (lf 1080959579020197934) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558569) (lf 8265006130714777223212) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 1062934733338279944) (lf 1827037) (lf 1827037)) (node (lf 7986815033) (lf 891787498379329544) (lf 7986815033) (lf 7986815033))) (node (node (lf 1368103) (lf 117653516222531) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 8265060175009817395246) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 85222083919892) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 134149814779916) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3342691) (lf 127553416003606) (lf 1105927)) (node (lf 1062952877763674252) (lf 963857187447930910) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906181) (lf 1080963973643927606) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 1071964473856475204) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480967) (lf 918841537642201128) (lf 1098997069488488516) (lf 10671480967)) (node (lf 103916265447573) (lf 9298077839840896450600) (lf 103916265447573) (lf 103916265447573)) (node (lf 102158438002440724053245970) (lf 8855446073854818779212) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175186152) (lf 9002641686692668473352) (lf 16175186152) (lf 16175186152))) (node (node (lf 1269907) (lf 1135006070465912884) (lf 1269907) (lf 1269907)) (node (lf 106115288703145) (lf 963864884029325356) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 738675560435449868) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 8707908112678497615880) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486322024707362447522) (lf 1135024766928781398) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819226783) (lf 9298239972726016966702) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1130512368188047382) (lf 7315693605) (lf 7315693605)) (node (lf 3522869) (lf 891790796914212878) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 8560181053094384680996) (lf 13355835527)) (node (lf 1071952929991475342) (lf 7895981175048344272936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663115) (lf 8265042170506912530496) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 13288562758) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 864785690951942188) (lf 127557845188688) (lf 10134659219)) (node (lf 65424767508503) (lf 6641611587432091074604) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104419007622332438) (lf 9298167937122211463254) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852433461) (lf 81372987424776) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140077751713934) (lf 918839882200670272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056381) (lf 7379508373079091216430) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 1071941932861472780) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 9002677717688710758412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2751766537) (lf 6641584558137745408030) (lf 2751766537) (lf 2751766537)) (node (lf 1728707) (lf 7527172400960118521908) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1044925283906158628) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 7231952420594004721684) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 8707908119275567382548) (lf 1204363)) (node (lf 1044936279962468516) (lf 7379508364282998194206) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15503794375) (lf 9298122882434240004148) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1071947981182058534) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 810737553727979550) (lf 8560172056890246201400) (lf 9597722763)) (node (lf 925737) (lf 8855247895680004816936) (lf 925737) (lf 925737)) (node (lf 1062970472097464460) (lf 9372026958916594040896) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735783) (lf 138005219836022) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691241495) (lf 1144008874291871788) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 7084369473998944649260) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 1130504670667014152) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323415) (lf 7305739390291907379208) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99517413531813) (lf 1144024269602144328) (lf 99517413531813) (lf 99517413531813)) (node (lf 499757) (lf 8265006131814288850990) (lf 499757) (lf 499757)) (node (lf 193520556818512) (lf 1062934733740933134) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490073) (lf 891789697402585100) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 882787995705966614) (lf 4630814725)) (node (lf 7315234853) (lf 7527136360068471586846) (lf 7315234853) (lf 7315234853)) (node (lf 57729259970569) (lf 900819986669961270) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110232232) (lf 1130538758749208632) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 94567463469188) (lf 1134993975838007326) (lf 135252279214136) (lf 94567463469188)) (node (lf 64324987297813) (lf 9371810772940340330536) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192781) (lf 9298239987019668127816) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211053) (lf 16846274670) (lf 7584211053) (lf 7584211053))) (node (node (lf 963870386419851398) (lf 1144009973803499566) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825655849) (lf 7527172396562072010796) (lf 3825655849) (lf 3825655849)) (node (lf 1810587) (lf 1098963530357309448) (lf 1810587) (lf 1810587)) (node (lf 1693418338862825528) (lf 108860778528776) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 88858040197222780681601030) (lf 131948912214083) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 963865983540953134) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1130533258775068692) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 90169483231246) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 135249997512726) (lf 4764803079)) (node (lf 3154468903) (lf 1144001175227105310) (lf 3154468903) (lf 3154468903)) (node (lf 1044953874296258756) (lf 8855401025763917086774) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110016382146554406048989228) (lf 13154345028) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1006739465) (lf 1008913530189774888) (lf 118760544010310) (lf 1006739465)) (node (lf 103915996881045) (lf 1134999473396285480) (lf 103915996881045) (lf 103915996881045)) (node (lf 1089988771729391762) (lf 9372026965513663807564) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 6789041405042750504968) (lf 16577896691) (lf 16577896691))) (node (node (lf 156136825651220) (lf 900827140072210486) (lf 156136825651220) (lf 156136825651220)) (node (lf 105565532897448) (lf 8265105209906579554348) (lf 105565532897448) (lf 105565532897448)) (node (lf 6241820749) (lf 1130504670935449612) (lf 6241820749) (lf 6241820749)) (node (lf 1139548160517701820) (lf 135249057988616) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1384489) (lf 1135030262339436640) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 7379517383576880857140) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1130533258909286422) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 1071934784022380558) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3375485) (lf 14496858148) (lf 1122313)) (node (lf 3154485289) (lf 6641611585233067819048) (lf 3154485289) (lf 3154485289)) (node (lf 59928820162573) (lf 918839882737614912) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 127553751547984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161436819) (lf 918828892922937388) (lf 15570108496) (lf 14161436819)) (node (lf 65424633159703) (lf 7527055302971760164908) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 9298240000213807661152) (lf 119311441748119) (lf 119311441748119)) (node (lf 138554908754148) (lf 675614716265152520) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 15033958558) (lf 963875879145463872) (lf 15033958558) (lf 15033958558)) (node (lf 2056383) (lf 8264952088618760306734) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 1107970729880502284) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 972859992279531532) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 8264898036627138740254) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 8855337974269622157364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 1071946881670430756) (lf 7986864231) (lf 7986864231)) (node (lf 3162439) (lf 8560117993903508357140) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 130851816718356) (lf 1597587)) (node (lf 1044936279962452104) (lf 8855247890182446678046) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15503909063) (lf 9371954894725486215220) (lf 15503909063) (lf 15503909063)) (node (lf 7047028777) (lf 16845684774) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624270987) (lf 918841536971112478) (lf 108863999754296) (lf 13624270987)) (node (lf 3691421747) (lf 819747496795750440) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 8265060189303468556360) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735727) (lf 1130533264412213352) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84023517546408279781031942) (lf 864786796906020910) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 7896026213243641315372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034163400) (lf 1130512367248523272) (lf 15034163400) (lf 15034163400)) (node (lf 1144050111280365782) (lf 101164197019656) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 125906229469349) (lf 1008918479804039244) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559213) (lf 7527172397661583638574) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095064) (lf 1130538755930636302) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440925) (lf 1044912086343876620) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 118757322784790) (lf 13221568645)) (node (lf 130303739125925) (lf 7527172388865490616350) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532530700077023240) (lf 9371846809433940754486) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906726091) (lf 107762542051396) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 878296496611885096) (lf 108864805060676) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 8265042157312772997160) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223433) (lf 1008918473160163404) (lf 6510223433) (lf 6510223433)) (node (lf 7584194665) (lf 16846340214) (lf 7584194665) (lf 7584194665))) (node (node (lf 3825393673) (lf 98966985932852) (lf 3825393673) (lf 3825393673)) (node (lf 3825639465) (lf 9298059827641410191404) (lf 3825639465) (lf 3825639465)) (node (lf 1826971) (lf 10402988040) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 1098953083654373384) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120685952352403462) (lf 138551552344148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341855) (lf 1144009971320127534) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 1130538756333289492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 7231952417295469838350) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3162479) (lf 8560036937906308562980) (lf 4764917767)) (node (lf 61026049810471) (lf 9298167906335885885470) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296242312) (lf 9298167919530025418806) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127639757) (lf 138003206422598) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5435940873) (lf 1144006675268616232) (lf 13288210502) (lf 5435940873)) (node (lf 9002857885867424759972) (lf 9298122875837170237480) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 1144031961552699476) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880243) (lf 78074452492296) (lf 16577880243) (lf 16577880243))) (node (node (lf 1288063580368977934) (lf 963877534855512118) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 516147) (lf 8855446056262632734764) (lf 516147) (lf 516147)) (node (lf 761933) (lf 1130512367516958732) (lf 761933) (lf 761933)) (node (lf 14093884496544902529086) (lf 9076437672385918910476) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57727112241189) (lf 1135039058432458864) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624304824) (lf 9297978767246163886132) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 10403102742) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 127552879132686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598025) (lf 3506557) (lf 9076626837863919976486) (lf 598025)) (node (lf 385065) (lf 7527055300772736909352) (lf 385065) (lf 385065)) (node (lf 100344827885064449117683724) (lf 9298077853035035983936) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368015970476) (lf 130852286480464) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 434197) (lf 94563637682220) (lf 16509747280) (lf 434197)) (node (lf 93696104703966975552176150) (lf 8855220876281263800364) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 698134917183275016) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980596) (lf 6789140484234552836104) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 319523) (lf 1135012670153392192) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 7084369475098456277038) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 738675560569667598) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 90169349013516) (lf 3449251) (lf 3449251))) (node (node (lf 57728185999369) (lf 7379472335485979164702) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840311429) (lf 7896125296833490157620) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798631) (lf 882796796832153638) (lf 7986798631) (lf 7986798631)) (node (lf 3342663) (lf 107762072190996) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p34273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49da941c5810a95499693287c28a3b166c28e51bf87d6181422491bea503010405c51f3a3e61f0a18bc6db07090c4e1898317070949fe272851a83a7061c0e9527d8c0e111493dc5db0c6949e63fc9212a4cf176c933521782fe01542ffc5ff242d49de2228630a4eb0c340e9527387c200ac1fb526787d2499a938d2510cf149be3ce87a8a4db08b41c252678092499a935c17f0c0206f28e1c609238549a643d883d0b211a3631d86b70d19499e2278406a4cb1f7c3ff9212a4c701048ec5261a3021fe292fc00524bb0044084525b8e461c943058482a4b320e43e044fb8b6a1aba27bc4fb09ee152a92bc40f24ab47a4428525384b606ea928c5b50ded47ce3ef87ff081d144e1f5844723e5144628885390a25493e2f291f4a25b0fa4896524d80824872431c2f710c517f62fe84e70821492e032808e86471844034842286430c841b88322817700e405d52498bb218d28eec17d23b9491e37b82a70d05218e0bf8862a48b00f4034808ea48713fc211524180120014097523f800a04c2431c5f500ba06f23c6c8630f1948f610982e788aa0242171c2e706d20b8a8c8c581082a142a8bfc07522fd1c062c3869d0ecd04de1e89190826704dc00881328df7119c25446838e02169c37d467f8d06169433f523b8ac6126a91cc6ed0dde322291bc4af094e027c06a5235812e02da919c5e50df10c261848305070948c61e4831aa45f03bc098522d8b4648ae2d286aea2d317848b447f790e61fdc20752298be617d4842419182fa00bc11d8190a44f03bc08652258c7a1a0282bc09701a902ee04b80ba8e4f046c82b47238e4616bc3935223830e075630981d4a32b0f0c8ca488d87d2158c20447dd911a0d943f587dc8fa721bc3e9522187d217a4204521f8496094c11380b8a43b025c05c521b82a202e290cc189044e008290bc2ed0379485600985bea4271804207c3e3081d48461f180610821483e1518384a41b0124084520b830e183c2df520981ea13dc26b52078af612a2902c06323b51f1643487c4a40718840dd87bb10a1205e8f488169107220c442881ea4031cac74351ff844a09aa8fec6eb1b7547ee3758a90a3f3136c43e882390de208a8fbc6ad01aa12a28fac3e908a247ce01f8406a3e316fc3a286dd0a9547be2278630a3db180c31951eb86720d14613487982fa45dc0ca477d90f21df441e859290db21f439a877f8efe21b21fac3e107e93da601780371ed110361f1840ca3d321cc3fb51e782fa06428f2c0650115477e3a291dea3c70b141c251e187c2171c21983f4a3bf1b642a551dd856617240198192a3b7089404e80d4a3b303bc08440c18b160f4c3b640bd817a001c06051d78e86160c38d876aa3ab0edc08b81628ebb1cfc383875c8fcf0e6432a874c8eaf210c42287e68a4b1d0c1e3857d0ed6182c1d085650eae18f408844838afa474a23fc47f0a4a120a8e9c743078e1db28e8c4ed22f21eaa8e7c5670ead04463a087550eae1b5c2ef85be8217042c00481108127061401e85e705a608340d540918126001404851cd80ca02423bac04908051dce00187750ee5472e2ca87632393448441d479590de1e528e3c3d10edd47162ed8400a387061c185820903a547062e48190a37f13f421147b986321ee28dec2ab070946ee151831ca37305a406a8017026146de1d283a703591dbe3a1876ea36b0fa40c2804b004146ce2f084890811217e439885e9b37366c6cc854aa3631ecc42951af8bd2012c20247f390721fca8d6c169025e005c06a47b390ea1eca3dcc6d70e491dee3bd87b88147054405151ab8c1a185413651a98ac6469e2338492a34b066401047a78d0a09c23c2c7a70f0a20ec2ca51a38e86075430786130edd468630981d2a33f061c0ea519d81e604ba8cdc0d304e146661c286df0e49465e0699195844a09c28c9d17b0b2946463a185870d5a1db28c7c1870c2a07528c6c66f092921664348858a3171b5c37b5189a31233dc3378b60a31319ac33b8b5e8f9f158c24947838f061f3a8c3c565230b0e948c1c7410ead460643a87eea2ff18540e94829910a20a28bec79d107945ee894883c905f211441751798efe20b28bbc7f310721eda8bac567093145ce1cf9154a2e31f2c437879e8ed31d0c3b4516f8fde21d4429516d850e2e3a8b5c6ed072a1d2a8b4c63d0cf5459e3e5886f10f9459644188850f8d458e112826ca2c31814318515f844a19d40cd824a8c73168c39046378c6e168c31c515d8f0221fa8adc0a50c9645528acc60b0e4144ee1cb913aa29b0e4c8a64275864a0de413a51578312062c1c25155844a093a8a9c299051a2cf28a8c46b0a95453e3a083a70cee1d62897c73d225d453639e85610dda1d2a8a5d13307b145263f1879d90f61e728a3c197228b0e8c124438b871e0e2c59f47c990f61f228a1c3ed07de152a8a0c4c909bd44fe26484eca27b0b0489b513b8ac219443a65139854644de11283a3070944d62b08156a26744a43f151318f0a20a4276512f8ac21d2a896c5e5080d21263d887bb90e61eea3f4c7830fd11dc63b888490b4144ae0ce821aa25321ec43c51278fc2449644287a6a247222c3d6c8450f5944864428882a23f0e8c125511d910622143f047818f021e8a88dc555071a055a2ccc5710762058a2cbc5990a42165a88cc64906fe152a88bc46d094d) (ReplayFast.packedGroup 6 0x1254299849aa6b71804030825b23454d6613393578c1e467a8b5c26722d541b68368030a6ab0f2c18f52f789aa1b7c07c4fb7a5ee3eda3dcc6130f714d4e120864126814d461e083dea69f164c3ec883ca69b1234204534b85460b72116c22d0b7d4d2629c854109594d1e29f854909514d162d68678a68716240b75341813208ba99fc39d244d4cf62c68176a677180c2eb86c50c654ce60348088a66f11cc8f0533588ce1242999c3cd07094cc62c68174a65f0194044532d8aca1d42995c87b25494ca62f08408a64f171c361862110a21eec9625255881e1ae492a5325a3d2484a991c6dd09ad480e2b18490806300c490153218ba20fda98fc1bd24b2104298ec11b08214c6e2c483cb02dd4c6612c81baa62f00fc98ac5db08094c4e35084aaa6230a8c16f530f842e0242986c6050c694c2e08c8412a61300fc034808aa60f12b42339305813602e2981c6052545498601885f324064984208481b90361fc2980c5e125b14bfe0348884a5fb0ab407c52fb8b1605ba97cc46b014537ae6f58ded0a9509d61e48274a5ef0384839506da2de4ada835d06d20de10cc83552f5a56e171c01a885323020fda979c46f09594b1602c82590bea06ea95bc5c70c414ab63068422a53b484c910d25924d5480e23a91e0a0db10b4213906ca3df016c8d651a3a346484a8e0c5390a8212a28dcc5db080d46b6909860104b2468e3ff87c3037545ae30781d090f714bc43d513b8af61bea88cc61508452216303842290f714cc25448738aaa164a437d143258921a62fa920290cf170c95b484f80964882426c06b2359212e03591b8908b061c8d148438e8e446241cc6b7255917f603085fc906f018494e483582fa47023f3c73d0fcd149629284828ebb15cc3ae48338bb647ba3a7c73d0e9d06560be8194832705f40c943f987c20fe20dfc17f037d06de0bf81b688230f8c20841bb82fe06ea0dcc17f03711d7e39f875e8ecb1cfc3b247618e7e1d8240ec73d22751fae39e916a8e971cf43a5441387c6104a3a6c73d0e991d8e39f87628f5f1fac3d747a58fd61e923ccc7eb0f3102564228094902b211442147df908a20523cbc8450f2d1de63ef87788faf20e43eb40039072000a3fec8390ff91e3e41c878e9027219c409480790ce201a3c4c8670f11201643788048f9721bc3e547d990f61f623bbc87b0eed203e43d880e8fb722143ed47d1910a1f4240dc8691035133e43984ce88cb21cc23245a1909e1682406c84d0b41202e42585a08a5b20dc29647db906614b23ecc8350a59133e40e84ce88cb202c23247d7901a11921b2c7db06c91e1e3ec83648eef1f5c1b240958f0e0252001c77700051de63bc8002a5e316d433d52ef80ca4a52935c06124d506462e78190a4130fbc90447018e861c02909c06124253da60198f68a39f1d048e751dd83ea47723bac3e90ee946de0c291b6a3670fa48d951c587d2471207cc14f01f11b8e3a286e2845f062411747678e861d9a3b5c7430ed51db63a1876c83a3061c0e841cf830e073a0d6c185035906ae0c281aa834f06140d341a9830a06a20e6c1870399100e1f4840288130fa420446498e8e19223aac7410ea91d4e3a087528ea31d043a8442387d6108a157c18b055d135e1f784d682df05340b747598e821d62897c39b225d10161f4840488030fa420051a180e246828e3c587238d4ad630892b4a38701c48e151d7879a475a060c7430181463e03a918ea35f0fa48d7514f8ace453a165c37906e60c72129c2cb07090936126836b04a54bb62258090a5d700fc223808ea5d31a8436752e7802e02da901c1e524054b9610380908647112c1f584fd06454b8e31e8678a5c3075c04452858bc24a1289cc3c922711e8e3d18365108a1f6a96fc067040e49d23e1c7df0f854ade0fd92b6a5bb00ec8f252db86060e1296cc467092d4b5e031808aa40705fc12d86bb2405492e01f845124954b5631e9116a3e717cc8f952d3826a002404452d18c1618f42df51a1830e0c648d05255a4aa1882967c5410a294b362c0850ea597061c1868613039d4b262c492c788ce129a93ac18724e9208643d8820a58b477c2a580f509ad4b0e0bf826103750fde1f083f6859f0b3c08541bd82fe06f20eac071030e0c640ea52c18be6103a95fc0cb0041494e0bf9252905b13a4296882d10de20da95ec5c70bde1aec3105269a4d2208295dc5f324ad49d63099274a57301248ec51c78d5a471a95bc6bf0c41490e03992428947128c2a552b587d601cc2848422a39715bc8e552b387820c7a958c15d255f0f5c0b944af88ce152a255c4ab0a7612ba430c86910c14ab611c85cd08f24a2a955c03b011d219634787c30fbe2192954c16902611f5644287d506c949de3039276a54f0e8c17252a58af6167a951c6d70e3d4a860eb8090a53f175c31e86c50cf94a76175926aa2ff061c8bf529b8076022a932c06124ca17fa94cc39f04914a5e1098090880f0fa420352798076022243ac5410a76142a3f7c7ef10ea018493c529580720222949c03901151e2e439878aa50b0fa40229284a5230d3c0b9528f8a020c3c09942c3859e0b0c1c2528d88ce12b22ffc17f0bfd4a2e31d8656a513176c31952438c0e0fac2249242a50f16c42d980208bfb0f8c17b85fd24d6496692c87fca50b123420244878916121c2a552778bb6)) (q (ReplayFast.packedGroup 6 0x544a4d823911ee399423b83e9236a381c72d802120e6180403085ab032210143d884250fed526e0a78151029a3584360949d1a9e08dc47b8e6507d20084a4d890aa93b053c0a8814d030a46d40108e651346526e35080d4a71f06a40c285a900414e2e1d883d891ef053c0a888f711f60082732ce6508ee11cc6ac4e659ac211e471f4e4b86da0dfc127814f02a2392c0108d6b030a37cc11a8e651d3b02b447b4e658a9214dc24b44458a9214dc22284970809111622384450431392e1b6837f049e525c6b585490a6e0fa424c8e4b1cca37cc11a88fb08ea39ea732c5a90352399474e8211293939960eb8e1307d63994030860107d2392c214938b00c218040a8814d0f824b140dd938f1b2d525e2a4814f0a6e05440c3802107d216a424c949b1ad6525c6f981a9293f080ca4ec0e31a5d525e11a9496a93714dc2a483e90932526ca4a5373a6e620d2a4dc5370a920fa424c823711f6526c6ac84731ac1526e1f4847908ee38faa4cc0e31a3152562d494950472525e05688faa92b053c6a781a90402080c6aa8cff028204246a254939ade35ac2e1836d06fe093c0a7837502a2354c136825b292208dc6a78185236a00846ac83eb1aba01842148868a923053c0a888e311c20082a47c2371a9d52360a8814f236a356401e804719fe351421b92f509b235cc2f381411aaa08040d34161823205829dbc61500ea4eda0d3c2d3034d522e05881588cb7196c33385bea627105406993128c871d1c321854aa91315549f85487824604a401054858a3e1442a41c3e907da1242a40c6650cb216faa3fc6f30dea16faa3ec56f27b647242c9547b8b5e168c37e54798aaa51b29edc3b927b551de2aa946d28eb45f42c954738aaa51b48be8594a8e3106c22b450f8a8214ec287546fa24244941df944b02ca1a1406184b0a59f160496784b0a8db0e5c0558158a187430c79d842b21b151ae0e0826ea8d34e742545247a48e0b72a33c06f0a2951962f381ac84e7160c3b5426f84e60dcc13754638cd61242a2fc69f28bd0b2e165826ca8c31c1c89f545f87a21db2a2ec8890ec1516e37686ef195151662b29182839f184c0e7545789a603e2a2ac3a12305514e298850ea8a301b40e6544fa2fe12aaa26d2b522320c72a1cd43910f9512e1df85770ec551262c191d2a88f11bc051540581f650129ddc7552306177c9dd867c89f716bc27d455d8aba1d323eec73f0e120a7c3ee8760a88b4e7428d486d90da44baa21c73527ca1d820b3c7652246059a3d3c0c30f4d51062c391d2a87f178c0d3543d8d0e1d7aa1dd2b509554f6e2b793da8fcf15743f342bb86c608cc15d51678de2459aa1cc82309bd50de001880ca86b19a432e85bea82315cca08543387661d82a18c88127cd0e561ca86f10e9550be41784ec9107132438384df11061d82a0cc565074e15f41e691830ed61db43309418a7ff0e9c9ff542d832e0b72a15c6090c6150a63438762a84f0a8c17054258bc2101a3c1c783104d07160e2831aa7bb15dc9ee53d78ab21cd49eb874aa84715943aa47df8fbe11ea8b3c39522ce1d2aa10c3b70aea0474385816705fa507e3e987aaa7ff15949ff541d8c1e073aa0dc69f07a209b40368270a833182c0885417a2421d8aa0ac7a5104d504e3f48870a8231c1c3b0540f849250362f181aaa8170e6c2b0864b0e9950260cb82dea80f107c2df54058dca0b829e3c5a7278d500e37586ed17e1500612b82faa7ff19b48c1458f902a163a9fec3bd077e28329fdc3bf0ec24fe68918164a7ef182c38f53f5a3be1bf29f9c0a50c96093a9f8c0ff02ad459e8b382bca7df0b949f6c37904954fae1b9824aa7d31564375874aa7cf1bac89753e58efe22229f1c82309b54f863878760a7bf046c17e53dd87724f6e3848760a7a74f4c23e53d9820a056a9ebc77f10f94f569e78142a7a7204c3d0482f905e222a3efc7df10fd4f462f381a6a79f1e743c953cd8bc24f2e12493c9845219e29e3c5b50cf140a60898703063d3bd60e0826a9de340a477a806100be3bc277ad0291e16017477a502980a6015402b9028805f175401753c583da00ba97fc44d25fd4f0e020810ea78318040dd535980da4d629dfc6c30c41215642a8620a6431364990531f89ca0ba498f516b80da45aa9dec2b103254eee2da86fca737011c9cd53b9870a1b6c15753b78bd2012c9b353b580e20c2c0e953b3808e179c16d81aa905b132441653b1808a100a9d7c443080d4eb62218402a757172401753a98c8a08ba9d3c5b50b4a1bf29d2c5c90bde1aec9b9802ea747015492953a189fe110c88c539f8bd2012c203539d89f213cc2a552558bde4952251c49f0945494e2fd9252a737083c2ee939985a206aa9cac2b527294e5e2ea83f4a72b174c0c95393878205ca9c8c2a3063d4e3e12a80d4a71b01148dc538b8ffa103a9c4c607270f112431a53858c2a07429c1c6c3085a188298cc05910924c629c0c78b0f614dfe1fa916f0c4100be017823523cd4df62728412a6f7017417581bca6f3179c0d55377874645529bac5dd03514dce3d988530c414dc63fa877b03254dbe030860124a54db699287b0a6d700f404553698baa479c8bb83f6a6cf074c0e881ab227206a29b2c5e903554d8e2f481a8a6c31134048535f8b02142a9aec03d01114c9e2fa9326893717d40f581ba892b) (ReplayFast.packedGroup 6 0x35de42481ba9ae700342df4d538c0618c26a5cd1d0852346267fccff086e10e471f4cff9a4210cc68c47c58f8a35da498c2671bc5210e421813b1b99239e2da868090cb152429f84a690bf07c49d5485d80ae104242dc63d2415210e0a7814d09fe04c241cc14f02a24a1a3dac5ad0d011ade2eb86c50c6118ee3e087fd08251116227863482fb05f46b580e71cf5069e0568b3682fb0db41bf824f088a05f43e281a71aa6069c31d803f01ce38fa31dc5370a9200fc24c803b047211e431d80e71b5d1a3e01d803d06da0dec0a680ff16124a4416e463b82022d0a0d3c0230a920db429b837b19fe00fc01e803b093235646f98d4f034e359c301863b1cca359422a92490426355416e8341161118ee6a28d4f1ab20db41bd868e834f07c441a87b70fe64cdc6b0417d888a002c006836d06fe093c2a4853f06ea14dc2a2884302fa09b43da81d70c7607bc0fe81f90d6e0dec2a28d4f1ace35542ee860924ea069a35bc0e30c75069e2df81a70dc518ee6bb8445007e1ed4432863b107207c40f68e471c4248f4721463b86fe0dd40be8445007a37cc01f803b0f6a09b412a802312621adc0eb81ed1cca18ea347cd7305ca136415b8b0a8c77173431d865710ae216c42e885f0fe61dec34783f9032a17b42fb810503a636ac1868dbc90cb34cc47381f103da3a84718923d1d211ed622280230f8a219441c82370b9e479c3da88591a9634cc01f8e4e9a9720e42e782370c761adc32b8d77007e3992432c8651a9635de67f8d5381ce34826a5c03d1263353c073907291cf34cc01e8df690cb1734011823723ce1ed43db88590fe621946b78d3308f200ec6da83f890cb17341f8863b0d6e399432b48399072012c01f8d0c9073346401e8de88f8b03a40718d608da73734710829b861649020c8c14f029a050409d8de71b8a0c2c097417d82fa06440a8814d01b20a6c06a8d028537038c0bec19106da0dfc127844510ca24c46f985370a7e15242a288430046353c67f85cf03de479c3d887bb053605f49d18d5282fb18ec35b8d4f0b9e008c0f791e70f66214c3d8817d001600341b6837b0f8a359c3048209233e355441c8d5907c2239c3b886d30b7e17643158d7305be0ad458848e78bee17e46bb8d5d237e359241ccd551a9e05f4005800d06da0dec02485db1a8a0b742df82b30da6239c57787710bee1a2c6bb871316291f162f78621086e10c46ac8d5d1aca01249d08d450276352a14dc36d06fe093c0a8814d291e29920c8c36d06fe093c2228865126237cc0c88d4f0536075c0f881d91ace23dc6a9429b8b9e1adc011814d23ce1ed43e287f71a860974957829a832314dc2a48445007e12641b6837f049e21944988df302a205346dc8e1303221ed442c883901b203546c34e13807e05440a68de908f22bdc12e80d51afd36e601f8e131bd211e46dc4e1383ae00fc0f881d91b7211e472388f71bfd36e613f8af6926337cc2a485371ade37dc6dc8e131a6600fc24c8e4f08f229ac0f881d91261384e0718d6e9b73173c6b781d703221edc3f98db9007e038c6994db99ade008c727847907f2038c699803b1b6b04046dc4865888a0db41bf824f0a92053c29b8151236a00f4023849910ca393c6b78d331b7211e411c8db5033a03fc5844db594d6078c0fe89319c2e3a8447bc60903a1219629b854902a2053c8da8499088a00f41b6837f049e18ec35b88f7126233fc4328d5303a217b43048d6703fa5232432c1e310c924c611c949908f22bdc13f8a6a91ef011c01e8151029e46d4011819d11ee526411c84790b9a20e457b8b0910b6096c3f983f507f204146d38d05040a10dc6da48f783ae1adc31d803d19fe21946a982051ace17bca46486584b617ec02a8865037511161b6837f049e15240a783750a6e054422291ad030a06348da938f004212641f588f71c2608e4a4a8d6f1ab235746a9949304da1adc12d8d67126208443178cff0856248a709c5370a9212641bf83751ad63aaca4f826d1c26096c058892491ef0db41bf824f235a05440a785370a9246d424c88f7292e0db41bf824f0a6e15240a8814f235a46d424c8185004206342228375292a09b472551ad888a0db41bf824f029e0dd40a891ad1be623dca48826d030e00841f4949b9cca525e0568d6aa92337cc725d4910fee15240a7853f02a2392c0c3802107d612c2a47c25d01aa350a6f9cdf3291e35aa8d6c44506da0dfc1278549029e0dd429b815109320fa4010818704da1fdc72594911be652746b54df3846a08e46f94e4b9c96097412c8e169c97152429f85370a8a360412d8d9a8fef05440a680d4888b0db41bf824f0a92053c1ba853702a2525c72587f704d6526c2228185236a4e3c010849907d652846a98d431ab2357402c91ad085210ac6b3821119fd528611c94a1292111161ba836d06fe093ca4b87f704d6392c2a4814f0a6e0544a4e8239088a524401083e90932528647b84791bfe09646c3549d9aa6350c6a78259046e5242222ce4b04720db41bf824f1c961fdca4b949b117a16ac2a4853f0a6e125c25488f7088a3992a4dd4970a9214dca4e849729354e3e0a78151271d52760eb949c8fef392c1b6837f049e525c2a48537092e1fdc0eb949b293b354c0ec81e51a9e4dd46b3549b829e054411c88f71cca11dc8da8e0703b241ca3fbc4a5029e))) (q (q (ReplayFast.packedGroup 6 0x1442eb853f0c7a1b146d386790cf611c41228e030df636b40748e071cca4a426d6c151029a099c03680d49b1b03a46c64da78d6e1f140be8151017219dc05b4d99802a4852421c3f522ee479a3fbc48d24351dee12a8bd68d6f1adc432817d00a21dec304853f0a920014046884304ce1adc254477b8ef603a4703477b80aa1adc002808d02fa01446fc87f70ef6180c421825517ae36260748e5a97af18048d1477b835e00143bd80dd1b124d6c6cc47f7800a023402287f7085610d472d47f79c7610bc71f477b86fe0dd413687f68d6f0014028817d0a9214fc303877b035e369c22486b71be612b2421c00b001a175c1b685370c7a1b1435792870cf202d433d477b90861dec0288005011a010c020817d17ae369e0748e7297af00142eb836d06f646fc92184490fea0b746da80e91b5e41cc7428dd11c4e0ace15982ef17ad360607f815290870144002808d0082369a3bdc77b00a200140468041008a10d46e38db91b5d1fd610493888ef700140468041008a36b44218e4280a301dc0be87c500a210949428cff00a21f140be8425250a391c21a8e768da70614021802080a301440748e7683231784022934c80a31f140be815101d20144011802b00521dea028c0e900a247743e2805103220fac6fc87f51ad6011402080431c9e1aec36947f58f8a014407481911b02053c0a89257236a41cc73f8e070b921fd292bcdf301ba361a6c0c17d2522001490d419181d201440c8806f1b190646074805123ba06442e380e900a237cc06e8d811cfe1fd602a8868832303a402883eb0f8a35ac0208daf23ba0fac6b5804300ea171c6fc8e7f0fea17bc35d885325ea1ecc0c851dd894a363606e8d8c8feb4af473f41919c960642369c14d1bd236b42e48e4f0bde188442987b323ba04ec36940518f8a495c0288023005600a4074817d02a21dee94880bf048a4ca46f440519bf205f40a8805101d202e405b92e1046209143fa877b20e54b8623891ad252101460be800525c202f42388051230246b40749290a5c3010c0028df9046201443d988351c0703a4839405180a21fe407492c11cb501460a8814d00ae01540288e031b12099c06a477b8ef620d292bc7c501d2396c73f85f31bf205f435d92572522486c05e8023008a010c1188de90b924dca92bc5f300ae37e492b92bca523123471f5287822214fc1ba876aa35b171c1fa5193a3261d326fcc17d1bf2075c3e28e7b808646b26fcce7b1a7e07bc6fc471b8e360c928d6c5e3048a06a273dce7b1d5700e4002808c9cf74b846aec5490a7e018c6ae47738076042208ac1150ee505f60be8e7a9d4321248f34e9186fe0db40a880b9017a010c1254e658fde4e5a6b5c14f02a2061c03a80209a5f35dc8f3417d9a5e05f46b5837f06da38c61258d978a9214dc0a880bd016e01142484d2f82fa35ac2a4814f0a6e05440218e311b2e152429f84a900c603a46974d9780d201bc69780df1b2d38c68da8491243505f60be80e51a5d05f606d8d97014a018c0be4e21815629aa70bc57702c9382e2e181eb0c4137de2b0839b0e9935e603a93849adf05340b94d678c160c926aec069095135662bb93dd224647526aac14d02e91f166a187c49a9f18042094d43811a018c6a78d4301ce36326a7c0d901c23582347c0370baa3564017408d8f8a05f40468d4f1aaa1a3c73b820b26751a3e6aa8d61011a353c347916b1bed1a3e3e2808d030e385c6aa8e3f0b8e35840be8d4f0c7a152429b849306fe053c1b6815103ae081c1018e270492388483993c50f66214c347802107d616a472d867d085217cc35892b68d1f00ec6d780ad0d1d35560738d549ab345dc1fa4d55811a353c6aa916b1af135563e2808d06da0dd40a6820707be05ca6a7c7c5011a061c70b814f1c6235740eb82070406382c7328d4f1ace35bc6ac8d55006e172421992bd10a61ecc0c991dd0562351401d810e9ccb1f1404681871c2e38c46ae81d7040e080c0738e0b9ac238fc73f8e771c4e41cc9d284291ce6396c191872f1d09357671885490a6e1f1404681871c2e124c1bf814f06da05446ae8e0b1ac239dc43283eb004200f4124907303e202b45354e0b8f8a02340c38549029e14fc0a88e65007a382a732c7c5011a38c40c38e171d22008c01d80e71ace35642198e649d2315240a7853f02a2382e0108def87d6129a6aec2311bde35747104def807a4e3a6aec1871c2e382c6ae84331ace08d46f74d5d830e385c705814f02a237346ae83eb0042008c01d80e71ccb353c6b38d6f1a8a17540f886c30bde4bd495e88530f66392e08281929c6315243e2808d0a7e082c9b084a69c43358411a90729c17382c6ac4d5d8a9214fc29b85451aba08d46f54e17829e05441f4803f004135e60708d42811b02340738d789c271a841364e0b846a37a2046c08d1cb635846f98df781b236326f9c37f06ea05440a680d51bcf1294136408d9c0e35843e2817d02a20534030860101b2363406a8255011a41cc0ec81bb0f7a1f043d987fd005e484c71f8425007e5092046c60100c2053c0a891b5007a38fc97081bb0f821ff49098425085202341088e769b9b102c4324d538bae1b146a94dc79c8610d47394177829a05da6e2c57727f536e6921813b1ba136d61ba837b237e490c18f4da79b4e04ec6e392431c1536ae012802b1ab1) (ReplayFast.packedGroup 6 0x4d5600b8134a69b0a4c1418a84a6531b742df53278b0e1d9a89ec2250746009489e8248a6430274117531784964c061608384a5f7162c1e9876ea5c31c4c2df52d1875a452a962c57502c94aa63ce8842a5230314682528787960e1208ec11d24e315d40b152618746065c69282e4a4af1504248455d8c9e157292ac0a525b148c62b0946ca45f20742b0915d28d948561bc8250a3df1a4c34c85bea3bb0a8c9aa51d18746068c8e5c22504951a6e20a85108d2b1a5434d85bea393109c95d51bf8e7e472a6a9c57b1aa514fe216853e9c1717d470542bb87220aea8dac5f3270541b6219906ca34710cc9935177885a49826c9c3bd285117c62338d928ba7174c2f841618aea0582222c5db088944661c993f09deb0e8ca044eab83e24e92742c06b255139fe01b9368899f0f9c26747d787ca1f5a232c3e508c939de1cb8dfe9bc715dc6f14db9877236e2739c57b251939962bd8d7e9a1b0e6c6864e618ac64b6272dc037272d393e03093c0872b15641ca4e4b806a4c82723c065245d1ee628087b89c8701249d74e3f83ca4b126d6c5891b5912262f184889ad70fac6b54e3b80964d8a713c3a128b1383e22993169c0f01d488c4e03878e474c968876a8d530f4435481c322c537fe2af948a9be715546f5c3930b2645f4a444de984ba512a6f1c3bf0ec137461cd85610f3a44a40ab9405225d37362ac81010736055a6e3c1c1246136e62b993e09b6b15f41e6876a9b5f156ca3648438abe210a6d6c3cf01a605ba6d5c56f0b25364e98084929b1b36342df8745054e44da6c6c1c30d36458a6c4c56d10e5361e095931a9aff158c2cf4d5da3a2058a6a9c4ad0a66167a6a5c5750232058a6a2c4670ace19dc24b4d438b2647243b04d3b87923bd269bc58b07a61daa699c69d018134961bc8369032e092a68ac3a327da0b7a688c38f27d134362b081589a1302b46344d05822e057a681c15919ff1e94440874c926301b49114839907212b2432c677239d1e163c28164908702b40ac4839a0ae01bc25347f78fee0a0c1438c708fef2e9414c8b8e8feb0f4c97d4489808609140d64301890a12242a542ff86020d7c17f449b80aa126a369c14f02a21b4a3bdc5df24e117c615b81928a7f018492a42b3a30246b2028c4d9056e2a42012c02500a234947558df902fa053c0a882b3084a14fc046921b016e371c238848d04621dec0c3802107d6350c2f8477b9d56054429f808d016e08c40be921b091a11c46e382b3084a37e40a6877b20ae37cc12a8d45027236323bdc53f011a3aac0be8dc70566109490d848d02a202dc11884711bf217c66c481391afd14fe15984251d5605f4034806700c61f1490d8dc7091a3edc0a880b70462486c2388df90272361a159ceab1aba022a09cc5d510850146028877b00d2112c41c40518ef60fac0128df902fa1f1402884250892110c6908d2b1a321b0c2e381391ad6008c02080431a0a34344328d370bbe0acc42992bd0c4234cc2f8863d24161b5c69d42b3a3021ecc8f08d6508e208c405e4139888634642248d2b0b8e348436184251a2217d499392b71a0621443dd84a500de34442fa8425029e0534699886904b601740dc84151a120ba409c4051856600943e2817d250a1dec0288cff1a5501463e285d70c0e14fc02886308a7f175c3e280051aa6010468292431a12152429f84ad1be61fd409e8d14856700943e2877b07d605f41b6837b0fee34ac2eb92431a1224c403791bf1be634ec6b587f51b5e010468a8db51a1a341416e82b29263152429f8d5309591fde012817d0f8a34849428d190ef637e430b86c30fee171c0028dab10a64af43108d330be24ab427e8d3a8fef1f141f58df902fa35ac6c9477b926200943bd87f702fa1f149428d4b1a32171c68e85f31bf2152429f8d21270621448f484a70952484c6d68d109b571ecc8c085c70046010402183f71a0a392c6864d9380a2371c10c8ac08fef1fdc0128d2b12631dec2a4853f1b4e20e6949808c8ef71fdc6fc85490a7e109441c84511d5624c4730877b1c1e12a46a1c5490a7e36b4253477b9a8605440a6806123de364c3bd80d49a87019c0318e0f23de364a498c93102fa05446dc8d429263350c2128df90a9214fc4988da780c612a26c3ce3b1bfe47bc6c3493182a202e423880b70462152429f85370a8a05346d385c7108637ac83985f3270621446bf9057264a24c42534da78a9214fc0a68e3b1c7e37a42f986c30b9218844288d89264a415c6ff8267094d363671d8bd71bfd35162a4853f0a6e15146f58de317af01845eb4843806e210a432d321056e4dc241cc7f70f8a05f40c8845a8fef1fdc22a80251a7d1fde0be85d710ca50ac0be8d530a9214fc41c8d450fed362671f80e11b0d35fe83980e11afd1fde0128df902fa1f1494287f69acb00dc2ea91e6907337e4012817d011a4a1441c80390fed20e60be88650bae20e43184d4580c612c2432c17d0d8a21923fbcd1d1a4234cc68c8d11084e4d6a028c151016e009e33780b8804b05f40288025084a354c01388648d6f01bc6f94025804a3624013c6b707d635ac0138df31b19009e0378d8c804b01446d38025004e1fdc6d58d4524ce35923fbc17d0d6e369c014802b1b9a1fdc6f44dcd82fa1adc6e3c1511b73091405b4da79b4e37326d7c2051cf5369e3e2840b02fa)) (q (ReplayFast.packedGroup 6 0xe1411e807d1da6039c7a1472780ca018c0b787f50b0a2f345e087230e121c9aa5ec3a306f20b04a5e4ee1a9ce3b840718d0d0f4a22049f38ad29fcf378409d8dc29dc32a14067954c90e34e8c1a493a11dc2551c9d093a31dc221c413f8a13052e2f24a588d5917993b861a7834910e22a1455189f7076a4a443d6888b27ba2b9c1a794b12a7921c61a4834f10e23f9c770807d04fe0a5c5e4954b2a9f3c4c0ec8f06aa9715841cd83a324f24a54172824d0dca192c337874f22ba528a770c87107463b82aa3c27f171152f612480a5049652e63258d03873615846814fe790e20c9c1d18a8515463f9c77094bd2972552c17286e52a7a52c457395198e1221b2a5cc3a3064e3b8454288d511ae0534a9e954f02362b6c2c2816f2972551c1c29457243152e62b0839b150a0ed439e83a301f6055c3cd94b904421f541799518a973092ca5c8248aa9f235446b814d0746553caa38385243203e4269851915a604047f2554f8ac20e6c07d81572a8b1e7ca85c795028d52f62b0839b074649e494a82e5049a1b94325950b0e9d3f9e551814d064e0e8c0b48ee11fce55141c28227297a552c17286e52a9a038ca538d0caa9b3b7c12c8f12aa9715841cd80fb0082055c1268ad30f4a192c375954991021d3aa5ec8d511ae0c9c010948701de2b6c172870b0dca21b27f3c11300ee4f540808ad29dc315841cd8379049652f41244871829a0c9c1d1818503420b4c16082d1011221c47f3827f125a2e2403e8d41070a486407c84d317722f04080811b1dc13f9e04488d71546551c1c2921901f2134c5698adb02021bac08d8fe6aa8f235c2a1954501f2008404b8d4101c635ea438c185029a044c0b49547125a2a145c4807d1a820e14113948717821c2c0a487910f321f4443882ff03ca1ce2aa3c27f022606140a688d7154655141c28227047a521c56d870b2a8e038c06e8f60aa8f05243c887d105fe096476f55459a8203746d04027804e09229d1d50702f52e5e9d18b96aa87524c9a155419a2e07ec696553f852e2f22a9ec28704fe2b8aa5ec64b297954ee032812eaa730d1c0a455378c0a1dbaa9ad3e915a554ce8ed9057049d54c63848dc4aa5f1054a96c581094d539e03294e6aa570de412454d38b02534aa94c5611b9a0404a8e55278c2601b40e8552580c6547c04455238c0a1c82a90c39b226a50c63d29430aa3f001c06a54fb877653eaa8ed4152281546e1de9410a7ab0e6c9ea9134858f0b1c1c25519a7ae2b4aa85cad310fe1e046e65505839a51440389342a837019409a53f387364fca9d0d4f3192654141ed950b29e6324ca82834f0692317c57283272a32297c08b83b7052e33dca0d8cfb29f2539438481af27415466a85822529e6324ca82834f15ca0a5ca8bd19b19ed545601c8248aa27034c135550ba9e6324ca82834f2a15544603591daa9f30894135916301861a14a7c8e16aa1f0f0c1ef4d1583463452969c06525a5543603381d2aa172b94a84c27f1795541e1d183deaa0b54140ba53fb8e8a4feaa82d4f319260e8ca81c3c507bd540600780b8a447087c10b806724454d5e0339356a9ff034c8ca54fd80760b8aa7dc687270653e6891944a838b049c0e254f78e121d7aa7ac6850ebd53ce1eb817aa9e3521c6d6408181023502a77c5731b2553b6920932ea9d708948cd5137879e44da8e8c66923a1466e1e7919aa9d3045c17e54e780c64d0aa72c57723a9538e8e0850ca9c30eb419883d8a7db44d489780fb27d921162c583d31089537e1c7874aa9bb28149c18afca9b70b4c125519b8d42466aa1ec7092879097e12f875ea9b3065c12654d7832e5356337824c998f12ec66354d3a78a1432a68c41508b1533e8a18110a923471c9e0861304d92116422949125f5506e112941aa9631a74a5854cd8cd6473aa65c38d108535de02e8d76a9932a1406289f6a8371a84a0d83d1238e49d48b154c7882a12aaa5ad4b51641107620e8510a98b378ca61d12302c540a66f1902902c553062c486a101a64a32a5fc18b28091a7e34f80c08f4f512c3d38e16a97b029468154298d5a50a2a5dc37105b952e6337924ca7e744a43ce83a30ac23744686874d06f24fcaa5bc74704520e12a5ad3dd14094e0e2bb9382a9671a1436554b18b0e1db2a57d23115f9524e0679492a95b15843a642fb853a1f5212fc36304be0beaa55c3bb02c94afe06892bea953053c1529136a91715841cd94a702ad0336066948aa7af1bac9eb52c5818a0eec96254a7a2ba44baa52c8431885528e4218baea9431bdc16f549f80e20742a4ec6f705c1526637b82e2a92f18f4125549589ae152aa49c0c9004121160ea884500da1fd2a48d359108a01c40b7548f8236051aa46c37906d60b7aa45c0c70041516615386e2a857241448385be93a7274c4ea85bea8530f448cb540988da1922a02c2a500414fee1d1913722ae0a9c2df4cff8732158467f9230a7e30a2455853ed8dca0b929f0c79502914b8638c92e0a78b150425353c184da4eac1384d978a6e15246cb8496a75f011422f422da2ae08b41c253ab80da074a9d2c293051a29c29d1c27f15614e86a0f82fea72f065c10c538fa0ae451a9c2c2a707094e0e0628164a6e7210c65f53718b4e168c3925369854e0b9290ad21505c937be1f68deea62f0e8c98b536390862b2a9b0c08908b5) (q (ReplayFast.packedGroup 6 0x15dc1df81629c2f0efc70b41b5836a0f0c9f883a507be0d3c1a48175289e06d2ae3c101279e36baaabc1010ab6555aa27c0d30d42513aae2c623082e116aae1d241011557061ec912729c956fe350928cab7b161420a80d30df556ee2c580d308ce1ab425655a580fa2b8aa8cc41529c71604a7153f1847a5694a8c834906964fc2adbc0d32b6d5466a8c817aa7e34e94597d3f1165d56e634280c304dd56de350826ea89f513c1375519ab4a0d3c0ba823d2a3256d6ada8b60aa3306d411e8b5f2a320a24a608acb2b43195467f5519836a08f45af869f2b425462adac28915c956ce1159446ab6306240c3826cab5f0a4467b541fa83e0be29fcd44b077e15dc9fc55ad85ba564c0d455ab8e1e1d92936c74724d91a9635286ab0b7d56a62d6867a85e744849fd873f076e44948908e1705e6030c3ea822104e1048609381210041569e0698dad03a601c413555a5ab4605eaab6c3c32ad90bce1dc85771bc60bcc0b155a3873a543c0da53858e8a4e12a8cc23d2a3229c4a538ae4aa330a241a38b6116c654645904b5f96be29c41488ae296bf0a2414b8b5e83a709c4135860f03a556863758b50a75302749d4559fa52a00e400780b68edf0f4c2c5876f0fea1424255559d8ace473c32f94daaacb18bc36741b5836a08f40bd834f2ac9566e36b86390ded4f7e38593deab3320bc274559789a6152aa85d50b0f55501e37280fb228111b625684ab08da501aacac5730e1e36e4264811b285d40a62bb83bf224a4484814559385ba179c17055918e061452ac7c3cb063956362368680ab1701cc09a556788ce12b43499566838b0f2c0e2558985464a1aac3c88b0ec9561610b821f00ce467aac1c0f1021106d60da817aab03005c084557da822222c3d68d4aa86f44846f141b5836a0e94a7c4a1382562f020daca1302f506ce0da81b3286d52be035812e942752bc11e8a132af709ec5b04a13a95e09ec1ce8a132af60a8cabe82e0aaff0d1c03e814aaafb03ec11e952116a155ee11e839d164255eca5a8b62aaf70ce411e839b0e124f5c5a8425f876a44843e8825f0fa955d60318088a95f08f45e594af0f4a2204aba5579a5b21244abbc045246955d611e8afd07324fa45dc4a13942605eaab9d057000a48d2ab8d133225d4ace2ad92b29cb711cc72d52b38202138a509d2b314260f14ab6c39d07bd2f261488bc8a9930404a9052b3aada09ec372823d16c244bc43f87811b9a2d42891c3b5077a3182509d12304f6448c495892d1772284ca649440942736bc3cd9121224a284c5e68577077e058c0898de30e061c245c482a32565448e11e8afd29ba55ac11e839d15fa28141dd83df0782448aab7c6130e415376143827b16bd529ea539230a96b0f1c1ef512396c6537489194b4aadb1b9411e956caa931e94aa4556d9796529ca57556b878e52c2ab4c0ab16c107d67848efd03ea3c42ab3c4ad0d3216fc32d85e509215596ab2827b04fe29c2ab2ca8505122bf2ab1d447290d55862c59142aabf14a441084deaa6f180ca9b555da2920f62aadc70b2ab313246aec5751ab9532635194c8aaaf52f49e7d3cf029554162ad9504aaab415c002921caa034a5401c9500a65f4cbc94a80670649554e2ad838d2a0b04040ab423d847a05eaa7fc3790592092aa6dc7411a6e03042c5860b299d4d363848734972f4d345cb423d874608f49f5c34f29f1409e1438c5c9ae719b4364d3eb07bd08f6a8286c904791da63a083a3262e092c29b82d30eb11b260ba83c3069253fc3b4860f204d08f6a6d823d15a60e8c4328acb0aae54141a48aa3150a23541938175020202b40aa879f0f2a052c0a3807f0226046c55f8adb0b0a54f433686c928aa35cc298860d0c161452a1ec3b528791b2633686c90c4635caa6dd553284135cea6283a30ea6536caaa86f3045235caaaac3a310ca1d4c169921eaaa754141a4823d074619b4a66875305a6093490f8039000a0734aa7c07d2a9d55460809140aa9b102442780450491536e1d194db0ea5552e17e9547822636b2a9fc3a303425452a9ac00d003e0422a83d27924bb00ec92e5505874653e6a818174a9cf161c3b6876b0d464b82a64c6a728fd53161d186f50ce61d4aa61c70302265312364c66d0d9152f60568154a84309fca9f54098736210a9fdc68528954f869f087aaa7db1c1c6e253dd873644d29e0c417095508f60bd823d078a05d29d1c66f0d994e86a1a94090b7d08f611e817aa0ab0efc2bb94c3289521c603e8f5103e23c1a11ec175047a21c4a83834f0692409c30794fea04f053411293b52756074c9e0816f002a409c82a853d0c7a4c5a82ad3fb241521c64388174a05b10a47975027800a003c1d181a30496092433a80b89eab0efca7c4ee19e2607947a84bc185460c6a438c23d0ed30894a89423da74608f40bd834f06924b2ca0e950510e22e245098d590ed22f32438c8710ed209fc573487184fe27dc6ac8aa28e4f1eac03f93e0847b08f40bd427387364fb211ed3a327420d3c1a48871047a09ccaa3807d04fe284c08b872705a62ee4375905500ca3d52393d54f00ca40b40ec902684e70c9c5428aa3299227dc1da811725221ea43d587ad22521f4c44593dd15ce09cc1ae953484e7508417e8adb0e0609ca11ec349069e3b84aa38ee1297a01f413f87272a9e05341d1807d1a82) (ReplayFast.packedGroup 6 0xd041c982311886317405680ff09760ae415e818d0dde472c325847f1b5a39fc0898dfea9e30ee4b02515fa3961d4c0cd8bc8a26b0e7c0a683c3044a1d041c2915f229e2f2636d86fc8abb08940da94f117923074600839b28121e94440855d2c012f26a7883c30e7e0e4c89a879b2b5e0d045e483b9053e581289ac393108644d466854f1873e08940da95b5183a25244a295e3224256bca788bdb049236e40cc8c131b5a034cab154f1816602d44a289492b5e2f6c6dc94f1182556d6b1195b4ac4b0e4c6c056238f3e1f2c1c9839f044a582c1a08bc9053e03fc590961f857a58663778ce2abab0cac15c55af844a034c69d5373872657c49b955ab8ae656aa12fc25f02e955ee20a845caa1357c48ae8394a9470cecaae9118979b06140c3821684bf05ec0a181b5073e097c5e69421878a0d541ef4bcd84be2f34572815d05d2528c0da8a9501fe0c9c1c98143073e08c44328acb26c6157c3cf87950f96208ca10866d0ea61b9456982bd057e4acc8a082a1028e052c6b280790f171ec43c5811ea947587c0a14bcdaa12097e0a1825f179a586c0da8c1f17b61c241cf96190cda1d4c605810b28f6040467c90132c26147a5e6c1432c3a097c1a083932c462f346698c6110860a7c07f8ce58f3e1f2c15e86ef19c92f36b118393179a56bca514bcd836a0e7cb118393179a19b4a2a87530a9a1b94a3d80ff22321e7c3e58823057a0afc14f818d18863134126921f2566001401c83f3233e08643178c38a8030414aea4bcd8e7e0e4c5e6828718ba333c14f8709108602b43cd957b0fa25002b11c39f10c958860cc80b50499587e1e2839f07bd58760a1961b873e582a12fc1b504be57ee60e81b52bf5586660d828716ed585e01c80b8ac2b168c35755eb85520c7a89ac0ff226956d6af895f319c52c861c985612bd644d212fc143073e582c1e283df064e2c841c98bc9053e56d412f879b10ee57c48a68ce2964303fc590425f8e7e1c2412f55b5abee2f2a5e4d5f718bd2c861c98cfb2b6a45c489a4143979204dc0a14a0582163daa0a1c14302f50c2e19e83d885f319ac3a8414382ea06d41858b0f179229c45028b21065603fc5b183b9053e0f0c39f83931b5a034c08982f90f221e6c0a180e302a528165b181b5161e07041658a0501fe0d046d680d3022604ac1378b570d0a1d740a387971115584e31786d0a8cb085ca32821c86170c2c0bd5611910e50429d4c32d18c133e636b8720861705d49d48bc919f20e84a8796111b5a56dc185944eac230e84a8786a12b6e08243674dff80fe050a67cc39717920f0c9d483a1036a33e41488b5f2c160f7c60d8ccf18ba0c9c6ff829f0f3e03fc3e582bd0dde338217cc7d10faa0be411081af04d533e61e18741074205348ab80ab072e06d42b3959d0eaa1b941488b5f2c160f7c60d8cf918ba0c9c39f83b92af603fc15d960fa2e2054ab06d5d502a5582e1e0834d07bd582608296078dde0af2af4c6070b7d2f265e48174abcb159c33592d8aaf3159c33584672af1537626484dc979305ecaf28d3317925372af2d3a907420f140da8bc914e22c3c57e8b6307261cfc1de94dd299a0f7c5a38327069a210c590879b053e1c243e894010fa95376a6e8afca2471b5ca3d872097934ea41d08bc9299a06d41cb9123064e09ec5428b7729460d34ad7c79f01fe2e243e58bb9853e0af43778bb8aa0704046055123a7520e84a8147878f961e1a5e6d12317120ee45e6557b98ba03fc14f95698f46054a5e4c27b179109d60e0827485970f240e0834d2ad21eb44458de328961c0c34282caaad30d341df85771c2e058c061811328d734ec1bc8dc6a7ab1a84a3553a9a7aa05d2132c26527514f569ea95e52ad257a462f95af036a3074196829f07262d8407f81530f361e7c3e582b92af62f2c34f8cfb0e7e08ce1dc8232abd356bcabd95e9179556bead78b60846708cc3ea55e9838256daaf2d5e9036a48c43d288812bca581aa32c03d28c957a60da8b0f2be61e9444095e8ac0f4f9c60556058fa21f541108dad01a6044c13581af05f1580e1198364abcb57d491855b598c20a7c37680ff05794f569ea951795ca54262b081b5152a44643d28881072a2b4a9ead3d52b6a4f54afb95e4a7ab05d4a8493d5052e0894a8b53d5aa1205d414b93d4aa8f0c4413553d5ac060cfcaa393d4ac0708940da9601a336306aaffc5dd035557f6112915b110e1ea43d353d580fa03fc9ea55fba992302aafcc5dd049957d63d2888122995426a8495f52bef1584ae9914cabeb06d413f8b76abe7158488c55e5836a5792af8c3930ab604140ab51678ac204148b355ef875a0f628adc39b0ac21e74894915a8f4f0efc3d355ed8442466aaf5c79f0f4a1f2c44082b90e9a0634325824aabd30e545a855e7a81245742ae411d876e0472af2c289161d578e1cd85610f3621dc8adcd0d22b61d32af0c2252bbf0f3cad3536580964d92aeec79f0f960ae2aedc011020d57662ec86f8abaf08843ea553d815a54f2aead1710579574e43f8781223155260048011011154f62b0839b2a9234329bcc24f0496010c9bc5421aa7a508454255a38032002c05c543783e207bc78e423da86e1f820dac17b047a06d4ad1834f16bd57461ad8760ab9f3f4c7ce80d71e715736170804705bd572e01d8214ab93006c00680b6a7e3))))) (q (q (q (ReplayFast.packedGroup 6 0x239a82ec37d054e5252781d05d1e1e0764781505d83de078c82e5641830a5902b24c28d05062382b23c2a3079a0c6a3dac5a30f69001e003800501a938860568e20ac8b29f41418aa8ac87065c3405641830e0852b1fd0d721de10c479c53ef87464fba999c5e10801491e1d19246a6030dc482fc36705c907fe01d82e483eb0b3498041e98e860a8c99941e78ada164a0edc1db03d2079c0ef81f703e907a60ed81ff03d207d20f3ceff03d641620edc1e720be076c0f981f4a0bf41f40ee8f1c83cf419482f81e71e0958f62f286f694170e8c0228049242927ee4fd8a0aac770de41b582e4ac7300740058108ac6f108c2d784d69d573aac83945038a06128ab1ac58d02f558ce2a994deac5f09ec5ca4a6594ca58baa02d157280a0e12b18c0dd01c23ce2505c9fd04f6282ab17d62f04fe09ec533562f95e60a2453d562d8b5e168c37b54a1830a062ca50562b8a66129aa50c5bd0b565282b14cd11071e452a4fdc28d050627ea3c2c57107621e12b13c89f11261f9c45c5625897e12e45cf562389722ae2b0fc5530aa2153c661549d85c21b5ca4e561d902a165a532c28d05060a4c532561980fe12fc21e53d7871e4f5aa4ed59329394d560079354ac1b16ec2d88724ac0f16ec2d486fca83f0efc08b941ea45747b4301922aa95b051c3c887930fa21e7417e835d2a0936061cd879d22523434a5680a51b01581608c950b1a9558063778aa2abfb1e6c3e3839301fe446415e854d0dca1d52a0fd41f29c90c0e1c2830304d54f8608c93e0abf70ce40a44ab19562586460e4ab18dda2ac2af3d0ab1f1a039478f55e3869a0d3c157551f80c6547c04555dd8bce1bfaad2c5e30359567601c921caafb005c00880d4a653450c994854aa87f129422b53d1a7a250fc3a853e5829a1d0c8ab959ca7b31b7c157519d87264672131c263064946762ad93d896bf4f9439c4143aafa06d40a18c1b052e2a52571c0712339050e571829702852b8eabe8ae3067e56945af95dd10ca333c1c980ff279e210aaeed5f719ed576e0ef8f3aab570ee4ad55383877a4e0a5afd57d16bd5706aed9278a0a304f482855b582163dcaad7d3d1287e1d4aad3c641264155f60eb8142aa970e2415e5517879e5812a89c12b1b5953a6268854aa9b7134428551f18c2247c2a61c7030e6950063e99372a75353943d587d30e124dce14f832b29d14d8e2d185e32b0945c61df957ca04f0cac15e4e03879207041df85771b8e530c18e4865874e2192630c3a707092ee6124863d15b7178c33c4aa387265004af849f78e161cd2422c3d30e8605348ab93632305097e234854a828705ec0ba8143108a50a412f484582ea27dc12f8143036a4ea42a6884515a62a54af8810507261e7c3e5882315b62a8c14f832d2c0d2e2619582fc95b7475c56d88d58dde4502422c1b5108a2ddc1439170908b0e7c1e383df064e582c4228865036a0e4c9b980ff0f3e1f2c46a8e0317722e2246ac393073e0f1c1ef83272c1634dc432866d11aa1d4c11386e50dae318437e818d0c560934b0b82189c070e7cb059027076a0a1c70153a9873e0f1c3a1814d22ae51549b1c66129b5380e14f8393073e0f1c1ef83270e8605348ab8d370b1621944ea8ccf01fe210c3cd879f0fa21f2c9ef82bd19da1b9438887530ce6380a4fbd517028658744fb51719a66306a6c0c64b0499318607f82be91ab162c8e986911a6e1a5c1cf83c70e8605348ab838511aa36043348c6093ef06d44fb95fa95631bac60549f7873e0e4c1a089f72bee2f2c62f80ff076a0a7c55882212c3e33961c987c70f9a1f543c0852722312ac662f829f068209240c68ab10ab6338a630c58b1a6e1b7c7014b21a2e244623d1c29f0f452b9e1c2818d053a2ac61c980ff2bba44624fbc34107260294b12879f0f4a1f2c440914d18be03fc14f961e91ab455c1c2824b1b021b7c0cd85be88ff0e6caf3425f82f6097c0ba43298dc2134c157425f8652097c0a18ae7073e0f0c23f8741036a307c1c98225029a56bc1c293a9053a03fc46a8cd319ca210a46ac3930cee453c12786e5014a583223fc1b5183e05d467d839f044a03fcad78c61053e0cac59043298286097c11281b508fe2a541c9954b11aa27dcad38ab12a264d8c3cd879d0fc615741e48aa3065257baad3c8d513ee050c0da8a95072608941e1951326c615743cd48d5879e06d454a839302860894a8993632b4e0d0407f88d4aa270e9c33b9379229d23563a083cf074e08940a6838505560a741c988d711aa1e7c3e582b9031a092c33086730b7e072ca89556387860e7cafe554b88fe545aa81c3bf2b8153c60e083c922c5529626a86e2a2cb44d407380e91da5457e7ed80dd1e8544d67d280e31e8511fe23f817a9bff1d1415683849b0316ec00f82ae98bb005c00480b88f4f005c05c447f88fe05d22aed12522421e9a23fc25f02860e7c0a683c3044a06d42ae8741070a0a7489a95af08fe2f6c60083390abe1c2462e879b2a0652f262ec3b90fa2552a23fc1b50286097c2ae839f029a0f0c1128741070a56bc89a829d07260d0423f8d81294a1c2405283b901fe44641248521031a1d848b282b888ff06d40a1825f0aba0e7c0a683c3044a1d041c28c5d2b5e44d414e847e98bb0e7c336915e88ff1e6c1cf834107260f0c39f94f10f3e1f2c3ca87a11026) (ReplayFast.packedGroup 6 0x96c2528dd8833f0c8c9098dce817717d49bd88631c6e0c8c9098e2480b7080c018926523d2372402d96cf1c0a017c207405b840600f47068069033d00c60eb8203041a3a4c4299181006217b42fa80bb2d9d00c60eb92650f761d143a1803100b638fc0dd81bd04aa0ba41228d5f0c2214243944d5fa3d2075c3dd9253037a0ba40dd82551c7e151c3a2853d0a6a1d0c2a18d5f0e52182c4268d9a9abf1394208884d1b150916174820d048a21346c2424583ae49943dd85ff109a367a02dc031040649948f4805b081e381202dc203041a37f402d96c6833f112c04540bb84060fac01e87470e8a0614b6885bf1c02179c0cf8e1b1c96489c6d4405b86463832018c1d7040649943dd87450e86379c01886110646142439482e91c1a38fc0dc825510963642018cde70002075c101820d24ca3a4c42991810f76016c03096d32d9a5b5c12d8e690c165b4471e91ad2d9211c499b80311cce357c12280baadaf075c0dc82e910995b361c0874506ee1d0c12a826d0372182c17487290a02397a02dc2031bce084493291e907020ddcb66826d00ca00f4045860b2da2381402d8d830e8a1d0ca1f96d58a021c7ab66ce0500b6360cb6a884a9bcf080c106926523d21eec6f396cd2da6381402d8d82ada738fc0308d8aad9b5b4c0eb96cd04aa5b5c03081b905da39b2b6bc37d06ee0c74702816902665b56272840cad9b0df41bb96ccada738940308dfcad9338240308e5c9bcf080c10692650f76379cb648e3f1b3e1cbc6c24de786fa0ddc101820d063a0e046f3884cad9b0c74426526590a20834101821103ae3a4c7168e112d9a398c93282110406075c10688511d263844b668e6317ae084475396cd1cc6080c70881d70e8a1d0c12d8ea3253a0ba48ac56d18e8e1d140c283e90bd216fab66c2112d9a3a9c1918e8cad9b0844101820d07d638b43a3874506ee0df40c28703063a5b142df85e70e5a3a92b65c259094a3652b62ce1105da0e041bb860d04da3a8c12d8b81257b112c7464e938e8e151c1c1853d0a6a061474983eb257a17a48f896c4a57b4af46fe8e230bea4adc3618e28a57b0fac3a385470e8a0e0c29e8535030a5b2c8f885bf0c1a4af43978e54a57b4af43978eb4ad97178c2f396cb0bea1cc470d56cb90ce1cc47574e939d265b2cb6796cd04aa5b447028e010b8e46d470456d197ae38f495b86c31cb95b36b6796cd1c4a388c2e391b51c515b3e2f985f51c095b363a387432d9a182c35786b1256e3962b66c72f1caa39b42e391b51d0d5b2e3a38745030a0fa42f485bf0c165b12b64cdfd2d8f1cbc70e56c5ad8a38ac71b924f0e5638d2b62c7312d8a1cbc74b56c5a49e1cbc75c4e939d26389473492bd0e6238f4735924f1cbd3a4eb628e330e623accb638e51249e3a4ab63c5c7236a3a02b62c5f30d764af431085c52d8a4d6c70056c5a6b6386c9278e0cad87171c2e28e52ad830e843aa56bf846e479a7bec2371ef95af6301860f04315aee02f84e708255ae621384730b9a103c00083f4aa8f0de4aa356b782025514a8254df8766154ca6f56b58d0e46fa8c9c3990ca2464ab59c10127ba5ac68be8d88ad5f045c8ea832b2a150fe62ea83f8a42318049084195806e0652b56c067255550765a98655198114e629c859e994312fc25c8ca090f30e74a0e83de87f321e41fc56aba0e643f415a90aaad5301fc56046c9873e1b22b53c3a10ea549a62a7856d24d24502b52c3a3032e4852b51d3dd24de058aa6fc38f1b56350c41e884722521fa4a6f872d07b15a861d094ccad3f0efca08430b87120c2aa1cc3950de250e247bc39302ad01b603688f6ab6749f499a41cfaa4e073aa5ec3bd1a8552962af94bca32f0f3c8cb51a383ca468a2e9c0330ba552261c994888197032cad942ad855a5292b4ec37f004a192c1b6824ead3700a483953bb8aca4eeaa34c58128d151be2bb946e910715cc44147dd87721f728c9c55323255136039944c96ff0ee45bf5691871a5a426ffc14f1bfd34562ec8d14a34315bc8d08592ad3313fcb42569787660ebc1d68b8cad2b3c942198f44ad270d9c18f5691aaba0562b47c53d09515a361d88d4aad171e7468680a50746093c1bc8dd0a9570314a55568981ba03640708ecaad0f16042864ec181d2039c760568580e6108ab41c00f000a02dab40c6150b7d59fe0228404a11707dc0ee908aac6358c4b3f80e91db5282e5058402a74316fc11493a0acff58c47e9567d8b46108aa0bc3a50eb1163e2c7888aa343505c41d41cfa3424c6c0e7541d86e20d9c16f4127a83a07441e58127268559ee00c80b6acf307640f78f0cacd70614b35567788b60fa41fd85beaceb0ecc8df56738a7a151c2534af195e251f45815671886e4302ac4c14d2b115506aa081f903fa38b2b37c045080d59b61c68158a07f3ce481f813b200d59ae0c4824aacd315442a78baaaccf178c3405665808a125ab31c64b00494f169e28514ac4712fcb115661a35e10043ba85e505c549462ef92510d01596eb2d965f9e72038c7ce565d8bb2177416f565b81d2039c7665659a2f61d2a505c04b141553fe1d194feacaf15442a7899aacab22f414688c6aca7532466256519d963cf423c8f22ac9f0e94a3f8758ac5714bcb154d438ade350ab26cad128fa2a72b25c567092156b608495aca0bb0a9482e48e78b4e)) (q (ReplayFast.packedGroup 6 0xf416895c08dff1cac69c46e9820636ea2ffc04727311716754872b1d79118e0f18e1e85df29f41438ac0812b109423185c5235e06e423184250b8a46bc04a8d1f05de38f22e2c425273e170e01885470a6a124c73d849088c7109416dc0310121025616d8205084a02549cf8e48812b0b6c212939f0e8a1d0c7228463012a3952231c72f0e56388c41b8e52817734d4689838106ee09b40f280ba85b70b6c2198437084a00c49228d2285b700c410285ff1a5a10949224205830a177439440bb84b629e202bc7470e8a0facb404031817600c402b82051a5a080468b87450e820b6c39886f71a710b6e02b8205006202ec69682011a2e179c3988d3881770b6c02b820501750b6e02b82011c72118c02b82db1d2a04fc6ed872f1d72140424d42db80ae170c16d8141027e36cc6d187b90e5e36fa2e1c5e70e8a1d0437f446380ae0804231449b8e8a1d0c12b44638e6238e212bc6130e3d09163a287430129015e02b80311a2603a470441158852392a02bc03100ae350204ac61109fa1c7a02bc7c1012a015c218805523e5015e04a87bb10a21ef48c087c10bea015c0eb87450e82091408a85e910ba17a41f4818504ae171474a4115906e0452122c0950f7621443e085f500ae075c0c28837048a0fa42f482570b8617147358eaf01c6110c9428d7484af095c21c93be84af1d1c2a383830a7a14d472e8e8323e24802122c057106e02543dd88510f7a46043e081d7022b5b0c08a8439086e390208ac5f50c4204543618e40822b17d43108055005646b425d8e5d10d2037408a8e80812b01543e081d7012a10e42188e3f24a63a0472e8115894a363a04ac057106e075c02a87c10ffa494c71f85f5037a0ba424d8255131a02547598d9d094a39ac42682451bb5025602b87c10ffa01544c680e310a6460442896c30936095c0eb92531c7e17d40de82e9076a05fc19387410e861cac4b583e1005646b49398e4b0dde1bac37482830ee2118c04a888b0ebe255a04ac797012a04540a3498dad86075c2fa8621050e126a4b5c7450e8639548ac8e5092af32641a78c24906f1d143a0883690bb0b4c37f47fd80aa075c92987fd01d23a023fec7c12da2015c3a287410c16038c4ab885d0ffa1cac4b5898d091257746ba498d8e8a1d04aee8eae92d717a43a3874105a6065c7578d75091a1a0242ec7c100ae015495d885c92af03a4743485dada2182c30687450e8239b43958e6b106f0b4caee47fd8d7e382a3e0c057041e00c405d8d2c8bff10d473c40bb81d239e202bc03100ae087202ec7450e861c7c39084e505d2017202bce3900620dbc1bb837d00ae1814313831d01760f7c8f542eb8e0e3afa0ddc7091d7d02ee0c285dd0e524e7c0dc8e7080af06142ee8729037638e405d80310e8e1d14b6885bf00ae0baa177c4351cb90bae0748e5c80af0ddc1be805708560bac18e82ef06fa0ddc18e81d70e86387c176896b0e0e0172177c1d71c3a17fc31782ef26b63ad22ffc33912ad0bae02b842b03ae1d143a1871f0e42139428082e91c1a0176910921080af075c3a287431c02180402b8e550e3e1c84272850105d20174935925910b9015e700860103ae0ddc1be8703242e0bb418e87c10ffa1d0c4b580570e0e10442178e4083770bac71c80bb0062061469685dd0e52347c0dd96d1106e346a0ddcd130c0201840eb838106ee1d0c1be86050c060c7469e826d1a6a17fc176825b0f8206ec3fe937c906f0fc43948d1f1a261d143a188371a7a2634b6a805c931b180403081d70e8a1d0c38f931f0e4120de68f8d1303ae0bb494e8d1f084e348a394c7470e8a0facaf4450987d647c2207c7450e821bda177c7470e861abc12a8bd685d700c430b821c848b17d402a8851036f1eec8f4931d24d502ee1be8377063600c40eb853d0a86087402d80bb0bda189430186070a2a3afc778837706fa0c6c0db82eb07020ddc13687431c0a39a4176824485d70e041bb826d0e860bac6e48e1905de139c0dd8c5b0d0e315a175c7430bfe0bb43e087fd2d763764122c25b03772e1c3838b8c836f0e041bb826d06fa0c6c6fe8dcb1c4a38cc17b84e7036d06e672c842b1a8102ee0c2837d06ee0c6c018821d0bba016c3a387452da216fc29e854307d614541be8377063606e405d8245037634f4736842b1ca906ee3a181bb05da0bdc6e542459a2638142158e0083730fac1be83770636075c21281b91c3e14f42a183eb0a2a1d0c75f82ed037725ac383895e837337f46e58e250bfa38da05dc53d0a860fac28a837d06ee0c6c3a18957131a265c3878e371c3a0bac6ee405d9a52397c2158e4480b71d143a1952280630174018842500b64e7c05d41b784b62e1a0cfce390e5e3afa05dc0bb085a10cc71e40bb9cba10a4720405d80620174212803d23c9017610882031c2208347168dd505d60ddc1c081d7007a00c4212805b1cc60df418d883725ae09ac6ca82590a7a05bc50487c10ffa1804030930a80b701a4018842526d500c610682030422075c1bb837d24ca1eec0188e2d1c22016c6ea80bb1cc60174191844b1d4e0c74b629698817700c4108926504064c94708405d842200c4746405b80ba20dc17592531cc606dcb658ea2806349948f487bb041a075c018805b0bea02ec6e9937b1c5502ee71f85f50176372c6be819f1bba0bb493581b91b9e) (q (ReplayFast.packedGroup 6 0x3400d879701720fa44cd80ad0ffa3e52467c8692a1226d23cbc5630f2d21a60da894890bb34346fb80a50c9612546e6899a906f18bc04447fd88ea11cc68147f1a2ba37da3f7c6e501f6522a3f6c7430afa450a3e0c923050e26423cbc3ed07d2520c249875f8c961c360528d028dff00e49d74307860e4b6a347d581016d17feac092808b87040454844638b9218821ccc3990ca2154c3a6440f88ea1a3a1c1c4270fde396a176c5c903e246d216dc63d2c2a19e2102c03707ed02ee2b296c0812b012c0188d6b276d00c60188e8a806b0e6c8a58df68063103c0748031006a4d9405d82d3012a347c69c82050e1a34b205dc095006a5b442f483e900621d1c2a383830a7a0ddc29a837d030a03a468f8d17040a015c8f8860d1a5a344c18e8d3d05da02ea04ac40b0e8e00d41f487450bd2265c01a96d1012a03a420582db1a59025604a846301d2344c69a81e526b5118e07480352da2182c01893651a7a1cbc68b82d30dfd103e3cb80350062012c4b54035806a03a42074035806a118c1028e7088c700d401884631a3e00f44b54463881e170c018818508c61d7c3e08d311a3639ec2f185ff0fe2340402b86b10bde1fb468947f187d6103c2e180310e8e1d140c28e7b0bc617fc02b85bf0d6217b43068d711c321fb60f2906c8f831fb43e083eb0e8e151c1c1853d0a6a06147478e950bc61cac8f88e968fdb01a401e80310fd91d7e23183eb081e170c04a80310e8e0e043a28377030a3a7c7248d2d1cf6178c6b480570b7e11d4708860d1d4609b412d92bd173d118e018875f08c51fb6225808e88c7118c1f587470e8a06146968d350c1a16fc2f38d390e1b1cac69e82451a51118e20787971a3611cc69686b50d0a192c2e1803107020ddc23186cb17622b34386826d2a8201bc93a88370dfe34f23cbc0310ebf00f499c470d959a1a141c0837704e235e45d8825d0e19118e12a825b1af2344a207c0351cba081473c840f006a39741028e7907d61d1c2a38745070614f429a8741030a179c8f8885d1d0e1cbc714440f9d061cac74382451ce9024e0338088806b103c01a84631cf2024c74181fd03f607946918e291c124b7c900409383fa07ec69180931c51118e2059673081e177401a840b00621d1c3a281850c0616fc00687470e8a180c6cc85470a7a12a48b58e0903c60224691440f806a170c01887470e8a06144ab840f0bba180c6cc85bf001a4dd43af838106de093c0708da122d6118c94a8d408ebf1d1c3a086c50cf1103e4ab803500621d7c0708d9522d638440f1840f1a591d7e4ab840b0a8e14f42548035006245ac3af81fd081e344a3afc1e500691c366ca81e51b0517fe3a3874115b517362a3968e881f018c9ae42db8c0659ca01ace590b860f8c04a80310e8e1d143a08743030a0b6c01a85ff0b9a1c342ee840f08e62ae456788cf119a2b441fa85bf0fda17b430186050c462b3435a864d1d6a1c143b8440f8e1a17742ff82db0b8602540188185081e1d1c3a287411d061e5c26c87fd15ae234c32785bf0c462b52386c5ff05b600d42e1809500621d0438685e70ebe17cc3f88e8309b22b5c563864f25e91fc699b916f13191d7e73c8ea508e61364563470d8bfe173416d80350b860f8c04a80310e8e1d143a08743030a1d7c3f88e7908e62b3c46788cd15a20fd4566864d0b7e1fb435a85ed0f763a8c3b8920b0c163844753870d24d51fc63af85ff0b8600c43f884730d7a2b323f8c5f30bfe0b6c04a87450e821afc434475f8bfe173416d8035012a1d143a086b10fe217cc31092f510a613648c093370ebd1fc635885ff0b9a0b6c01a85c3081602540188745030a39e42398ab9119e0fd422d87f1007a21640d48231251647bc75145ff8bfe3a2a434d2f509b21d7e37b8e828bff0b6c2e1809500621f045048a7910d2136455d88d314fa3a7c3af85fe94fb00c43a387450e82061473d85e31ad216fc311867894f300c423a8101158d28262f98a090d8641b2504c2db0b861f042f98095006221a426c8ac709764bd24cbd20b2ce526362f986bd256d21a60188eaf1cf635d23fecacf0dd62b1a3cbc74115761bac56142db9d161ff42e1840b0e8e1d04434847308ea0b6c2ee85ff0ebe19e436296728ebf177404a80310e8e1d140c2875f0b7e18243018e1526b63ab23afc8cb08aa3a3a2ffc0310bfe39ec0748d308bff03a468042db88ea11cc01893b30bfe1e5c16d875f006239ec7178d31027e498c6eb47978062011c205845b2a9204223afcd571aea1cc46b445ff80624ecc20580950e8217fc16885e31d5e1d7c3cb48698ffa170c205809500622ae4563886927361d7e3af845a90d3170c0188741159e1bac434496b8a8e14f46d3808890d31ff401885c30e8202549d9874710d23a942f9896b1d5e39ec2f186791aea1ac4836496b8b8e17cc35e862110a621448c091e92d71255e205967290d338d401888cf0e8e1d141bb837d030a17742df86090c0a0c7470d8eb905da2a723fec5c3006236c443487fd158e00c43a08acf106e47f2434c03108e611d46db8e7b1a911ff62e18db10ffa1d143a086f71b6200c41b7837d05c206ac01e80431a0e03946a447fd80620dbc3a0837d0bc6179cac98db71b7611cc5638acf0de22a3a3e0c5e7081d1ee63a287430c260c34390479795862aec3788a8c8ebf) (ReplayFast.packedGroup 6 0x12f64c8898709762b6a259cd7d096a13044d141bf8b5216c4318851708aa3654006921d0b6216ec38f81bf0b3a450a0dfc01f002a04c41be83251132342c0718d4c835737742d885b70d5e1a140df815b0b6e16a433c8dd51b963a2c74485970fce05e411285a9001a0f0c1cf83df04964c5c10781aa837f056c6e584b31bba16dc2d886af07de0fac86f90f70be606fc25e90fe837f0fac86f82550b620fb42dd871f0e4213942c0850105d2103425490470ffe099c02f87c3037e423a25ec5a90b761cac37b90fc8967056c2598d2307d60fa486490df085243da259c4bd0966268a6eecddd0af6160428c83ee9bdf03ec05281549bcf18cc9b04ddd8b6216dc35787411b2a450c2b28dd502e9376e08094a49bb302b47d44d498f2e27b23f3c83b107a4484894962728961f9c4f647c180620e041b7824a87df37646ea83eb1a920fa41f784590f810fbe41b83eb002a00341f4808b0112115c105821302f637642d885b71baa0fbc3574d3d8f2e34f26ecc83702e9375e1ad95049bab0fac1f6858901a612a21f7c3eb07da0fbc6d28587078e34dc25483df02d20da4b43831b2c19374e33b964a9b9f16dc2d483ed07d2572424984950ace19ea44fd6570ade46fc2ca835b077e20f4954889e9b97130c6e549bf82823f924afc9bf223522a6b46912727152266454895f023222626e5c4b9134536de3cb89349b4b161c1f5801507da006c8fb84a69943130c6504d7d87d60fa46be90c30852363e2188f229afb0fac1f490b91a0e4362672d50502024f3a4eec6e50f4527663ab83d893ab581c3d147cd829a1f324e9c3d72c6926d62c8917d2a09267e1f5801507da006c2c3869d096234cc09b80d492f316444b1d17d2911252608d96b6925b1e5c45c490781fe051a46bc6af0955233e1ed838490d352ec1ef47d580624d9a3e6c7432ac11f1e2ad88d48f470e9c33687528f0f159c6c7418fabe2505426f415b82b625e46be818f0b6e16c42d4800d0b76006c141828d125a50ac1128865074e19b405c824e8e9f052c3ca87e507b1063e4ea815b053225e20adc14310d2007c00681070f46063c43489490e9e258c14f815a8e9f25246db85b10b520054006834d11ae06ac0e8899f2c0e3fb40ec8fea8a4f19b4a2a415b8f460c9c4348949072636dc0ad899f057906b61108ce482b71f2c43e87cd0f0221a44a48db7133e056c9ee911913b21534a2a415b82b621a44a483930c9619b44ec85610e9d056e3d18327031e24b44348949072636dc2d4801f001a241c0d68223119e0d340838963053e0ed43c3899f057a1f1c3e687d50f02149c11a815a933f1bbc4da47879b4a0ae63c382b8919f241c496827711ad1e8e46789d9074221a43d181430cda581c3a947a3831e24b42db85b10b5216ec48387a304fa274a3d1c18f125a088c46789d9074221a44a483932d4252d41ef899f13ba0eac1e08e770e7e1e8c4b1418f831e04dc4ee4dbf9ece3d8c15a82370e9d36f603e8ee503b23b8a0c7cd7d0eb61cfc1e1886912920e4c6db85b1003e16ec3a083a1031e235cb0583df12c60abc39083271b7e0a7c1dc87091b7a0e14aeb95fc831f0e8443489491b6e16a400f800d0036075c0d581432d42267c6e48907017e063c05881071ec5372633691ca9b7f007c006810690d30ac44344dbba2664e2a6dbc9b5020621a26d9c34926a1368e1ce8da29b631c2419b81b120fd36a66928ef49b4f45240ab4da385460d241704d9f871e53826cec2a306920f0418d499b8202266a4dfc797020226fa6cdc3bd234136663cb89be9b231c7c1754d1b87da0fbc75d8ebd0a95262e25c8594906f262c41b8d1a9b1f0fb41f494629a3715ec6c885b70b520fac00a800d07d2006c68d84591cca167c2b2867901720224108824d1b1e278c14889149a37346c6c84d698aca1d041f683ef1ad1365600a800d2436023248cc5650afa167a3f3c9ab0fce24626c8c3eb07d2115c4c5c57b0b3e3524006801b0ac6262ca9a8987017204040568f6c9ad305346b44d8fa20a23ee47d89a30caa243a47dc64f0ca223ea6c5c5790a1936163cb89829b070f0c8ff4d7d8f2e27622e7c5cf2d7d35d62b285790b3d35c611b8d649ad315fc2a54d49801a109400a808b1a91357e11a8fa69153045c08d88a89aaf160c2a543f9806e0fe26a4c3eb07d235247928f31084e3ce26a4c3eb07d235242178435217535261f583e9218210ac86b4d3d8986278a69cc6eb133534d62b194829a63158c05c4d298af637ba691c4251a3716c42d486309a0f10dc81647f18fe24f72680c2a3074650b25c4ca092811060e00a800d011506060c081830eed2ae62cb896b907a1e746e647df8ac21f7c6fb479792d6233c3cb8ab915b7166c2ce8e891d16450a55cc79721e920de1f58015001a0fa422c883708ad29f61ce8a7985460d246e8498d853e2e224b5c7970b2e25ac4c683e9107a1e748948d0d1bee0294325849492d725ac53c883d0f3a44a468684791bed29e63cb8596931b1e5c4c64a09815a4f4a4b5c79712d527163ce883d0b2d26364c68997ac3a21fa4c6c39b27d2266a4b5c3e92191255e07d93dc8f2f2174a648797136922963cf882309b9217625c856110ba20f4a6488a490bb0fa43ce912910b922961f585930ae215bc45289c513364b2434e84c31371234e1d983d88f2f)))) (q (q (ReplayFast.packedGroup 6 0xa41bb874306fa387c18e831b256a39c493587bd0f664e5475e8e9b07ea14040c993030b923aa23bdc13f1bc10c8e71c8e9b0646238c3bd80311bf607b41b7874106fa219c75e82df11d6082c8fd8a9891d71d141bb874306fa0c7418d86052da9219e3a2874110cd238e0188dfb0e8a1d0415882b52bb23af23bdc3230e8a1d043bd88678bb21bda3bdc05b1d7e38e43968ebc864738e419183f5806237ec3a082b1056a1a0c75e43239d523a6c47183231ce217cc0188dfb0b9238e40f6874111d6493c72c80370852064c3db87b30fe6214c1fa862110ce11c4358877b1d6123ae7548e390e623af2471c19f1d51234e2d1871e9197075c0188dfb03de07646a096ad1c3d22fea2d940317f122e6080815491670034127824b012e469244fc41f259d22661bc836b05b9224e835907290bb0d041a28a8a8b8703fc2e146d3801a1b4c0464477801248fa239c85d08ee3e742398f9288ef11dc23c90c090bb43c47d384752199211e1c694e0906f1c1ca1947ed904620423abc3450aaa36ac3ab87968f9b130c2cb4797871a234a3c3c3cd0ed91df62c591d283070f040c145b7869246ea2d4c56f1b25166e2b78df28b1f130c1f6c3bd2d690fae1e1916287d315bc4c543998b1e4f6a0dfc9970731060e1a49390803f0efc6a5400d87d600341f684a70b12007c0ba415b8efa1d3205fc42d08723c8200fc00d1a51006eb3c9072801b007c0ad800d0ac6060c69a866f07d20fb4ae48492801b02fc0068797134d00560f781d903e23c42006c0bf003e056c41b85b70b5200341f4801b0b3a166c05c80150d02526c8a180ad07d206fc6b684731ab5005600a808d228616ee1b78381093300c412440bf803e056c41b859b0b3a060c00a800d00361d049ff9143017e0232248d05903c63bfa134c3b3068a5a420dfc8371ac2358c2ce859b2285007e00f81bf04d215443f6897084d309a400fc4990f9a1e1c0df86852cae227c8df801f077a36da00fc3c5029a1f342c681830b6e007c2dd801b0e820e8442386c50cda53e411783852bc61242423c3a10e8206fc2c68183001a5a9c423921f29f20b4c4ea48478b1a16dc00d822f070a53e4162960684d31f343c3856f04d216523f6c7cd0f0e06fc34296572ce91f363428787097206fc0c186a1124a0ef4b2b91a08f0f060c4cf81bf135612e40df800d00361e1c05c8fa48f0f060c4cf81bf015a26aa3c2d0c921be10ac7a1426983061a1441d912104d11cce1ce8db28b6308dc7bf4599a0f2079483044b3938a522224cc6a10305124600a83eb001a0fa40448d7d08b6232c13f8922850b08dc09c41bf83060fb41f48787037e0a1424843ef81864fe2142c183133e35242a6879703061a143508d9b126909a63b183b3077a1a8449041bf830619bc3c387970306267c4f68915035715bca3b4183830609a40d585670f9a36920d5c1ab02b634f40df42698356056c6e581bf8e6606fc0c183ef001a006c1428269016e1fb2134c56504d20db48c1428591721ccc25981bf02b6165c41d8847224a1fa424c890f11e2224c2aa838d29c216649c58785050a0a544758113064e030c471946b117d12662cb883d0f2e21743ce800d07da0fa400d85b11166159c24c45b187da0fa444c83970aaa16c40ac485d9b0a2174147891491f723ec48091110e5a42ba480c72b0e6242da47dd0b5222a1cbc88748b9896606fc0c188fb02b6165c41e879d0f9a22e42b3879712be260a47dc1830f9a06fc1f7800d003635a469887ec9173165c41e879d113222e473b899b223522e64808101223522ce2cb883d0f3a39dc14789a2913323c473b8970893302dc24c4733837e16dc2d48732896706fc0c183ef0b6e16a444c84b31c4e1cce6e7867c896705d4399818307de06fc44c83a1078e16dc2d493e51a6e19f4a9a85190a3e5a9c28096072086402c259834f027a4292399c183078e0fbc0df88990c965154297876b0e065a9c372815b0b2e20f441f879d0efe51e448786bf0e652266ae488990fdb1d0c2be859d0b6e16a433d83ed07d2450c24c87ed02f922660ad8d990b2e20f43ce87971b5e245242ec79713c51fb647d89e3122a194c4d347e7a64a1ec46b845b1814a45d20dfc1830d5a1e5c006801b037e24d443280b9124a12f60568fa4837f0a1c0df44b38b6216a41f58015001a0fa46f342698aca1fb20dfc1830f2e278c006801b1b4a1f342b380b9134602b44dc953502023daa0d5c18307de36942ce87cc83071a142db85b107d60fb435782551baa060c0d58269096608c425e815b0af6158c69a84a90c96099c0df8025228512f645989e7077e15548df426984d212ce6e7818284d316c42db86af1baa06ac45989e7030612cc13482671ea912ce1f583ed07d221ec25484910af619dc0ad885d13c506ae0c185b10b6e1abc6ea85a907d60fb40d5857b0ac634d4254864b04d2099c01291430e8219ec4968f551a9106fe01883eb07d23824b648e411cba41cc30081d9006e175469741ab830616c42db86af1baa1a140ad81ab09860fb41f48dcf0b2e20ec890944b1ba624b20d5c3ed07d2373c6e98d48830716c42db86af1baa0fbc1f583ed1bba06ac2bd84a904d2099c0df81830a2e12cc2d485bb0dee12f44f688b922e2273a25ecadb0976167469c8d1a8967279c45991711391060e25e81830965) (ReplayFast.packedGroup 6 0xaf26cfc573286636044434d99853e459a6cac0ff127d364e1d382489b23002c00c80b710ca568a6c6c393294536161958331127535f62d981870b7a062c18d8321079a1c7a6bdc8e50dda24426b8c0ff11c91d9e1b3831a8c9302ac45e452f8cb21d9c3b6852f0a76460c1b586488ecf0d9c1b991830a66192238bc7170ecd35b60e091ba9ad35a247608ed901c63d7242dc85b1dee40bc0a08fe290b7216c774813f1fe5216e09e813b1e3109c6138885b04d5074e00781d283f735a46b681fb03f23c126b6cd6920ca07f477f4d6983da50da6b1c2712b6203326b0cb6929922d52007c00f000a02e26adc581082a1bea6a8d54527b9204e2af80ad2d2114ae2af810111720fcc3d0879f1026208c23e852b09b9353625f85969a93538c25581130d0a415269ec5d9231534e64cd876a9a6b1bbc26f4d318e2e1c442df4d2f87660d14694d411223a1e5a691d41b001247924d3d141134e352a68dc4152d0d344e1a296b69a1715f41e3876a95b70e346d387968ecf160c3b349ed8766279e1c485612945058ea85816293c70e943aa49d5882a12a24e7c57d0aca1dac4cd876c93930e341a289b9aaba54120c7c55b020a063a4d5c1192ab1269e41187aa837b1a9c35185be805300a40ee80551d4206f2121c23f04860e124d1c6050dbe16fa4cfd1c12321205e21684c5102e4b024cdc60b230618f408849978c7a18342df49958a9e164a4c3c577130d21de3cd88771321262e2b09691131600d24c8cd0d1bee262e052864b1cc1261e1df91252242385c3b180c30d0a39ca4c1c38f27d244cc6cf49718e4a07a438f495f808a064420485e50eb1003600693a0926b0034b27492d801a52fa492c00d2809048600681208d4b00343524923801a559a236c00d08d9248600691ee922b0034aa1490f801a539a480c00d257d23c60069492819b0034066422d801a08b2475c00d25c1238e0068d8c90b7003442d48cb801a50d234ac00d0d292326006948690d30034a40465b801a196a433c00d28fd218e00694188fff003490c4525801a1492088c00d022116fe00685be8043003401047e7873a21a23e1c92f0532247a3dec5530ade350c2c9835b2cb1056e2a9856f02b51dee02092348de305d40b485148a7b1564a1c450b807e100a24dc49b0a162c243278b108a1719543288c028937301458986531841103e58994c916150fd63a387410bae19e2175c3312a050ad665d8bfb2a1232aa13bccbb299232aa122c60904165432102c065252507ce01881f103ca37920dcc03103e207f4687419f869a35e2047c5612d2102060f881d91c210176447889504ee2242028c03100ba01446fa405d846e08d46b6405ba5ae1bea028c2391aa100ce0ec81ef1a2500be74d802f1d52067c0288033006237ec0ec8e1f011e146a028c051005e3aa40198e71033e14f42a180810c0a016c02e830f0a1a081422281b8810301440178ea9006639c40cf853d0a8602042858515040a07cc0dcd23d037107ce92581f2840b00cc7388051005e3aa40cf821303e735042178e8a8103146c74d405d8e8a1d0c302871e80a300bc754819f0e860144272805d1c3e082424d82eb1589017600680331ce200bc75480510e8e1d143a1805d1d6e180c04085bf132a13943a287431b2102060188dfb0bb6175c72c87e71d610176019935b1ce101460178ea9006639c40cf805d00a23adc2fc80810ffe1f0c047936f1c3d023e29e8543011d020690884111c3e017c8e18de080a3003402e802f1d5200cc738819f006237ec3a387450a7a1d042a1860300a2232456192490b7e3af42e085db1cb202043fc92111c3e023e8e187b90a29020601b91810f660814378819280bb00bc754819f157a014610982b4805f3a6c0198e71011e067c01787b91c3e01440188dfb0b9200cc738805d0c163adc29f8e8a805f0ad475f8051033e020497280331ce2387c0328051006237ec12281f31cb24a4c6bd936d005d07ce30b81f2848b00cc7388429048a3962040cebf006639c429e85431bc2145427380811c3e17f4047c42d1d1502060198e71033e081c0338abd011e10a401f8e5880a300c40f88dfa806700c46fd803300a207c475440518066232c6e181d7033e00c46fd836f06fa181c9248ebd05ca0adc0288e5909b22fc474d923d010101462228e9a8067067c74d805100663aa4303924324ce11146f08dc3042604ec6a041f3a49e1712019c0311bf617240288e9b03e63afc2a3853507ea378420780331b86390c2f08775092e497c9498d41021600a49de440f8f621eec431872b1c3e3af40c385e500ad00ce0188dfb00661d143a081930ba60ac49198ebc87eb3a6c191c4ff0a35014602882b59a8203a4745405180a239640348e8b006237ec20792931af5014672c80511d5210cc74540519cb201446a084351d1501463038e59033e00c46fd836f06fa01a410992ab2492370c17280511d79091601f91e483e7091474d419f83e638e40cf805b1d7e1cb44338ebc833f38e43a087431d521cc40cf959b1d7907ce0f982b51ce218541918d411c7204fc6f096991d350ad600681f3030e0c8c71c80311bf61d1c1c0874506de0df41fa8ea90c1216fc2ec85db0bae597475e81b91d62092c15a8237160d0fd671c83231a821dec0f98319033d07ce1748e39006237ec1918d4103e6)) (q (ReplayFast.packedGroup 6 0x176005801d021201743bb86490b5616f437b902080bb16ac2de86f7003a002c084890300ba0a3447e405da9920174190832703750c862d5800b003a16f40c28109293109461e58a12837706ec1d883b3075a22d44f4839112cd06ee45589ba820f514c2cf40b181563a7202ec0b10686017417a95f71a66041c1d182991295041e058834300ba34cc485405d80ba24141a2805d071a062c0c281bb04a222541d788d7020e0f62128c38d031606141d8938b11ae041e3f186e50f3a4f7407d905f2961017600e801302620f5c08381bb064e35f402e41bb8ac20e3412888810e9606ec1d888a92946250a128c38d0fd21e949c593dd01fe225a083c189030a041c68680a5068a45141284107803a004c09883d7030e1e944408df711220c9cb2383210746041a448c7a5110237dc3258189030a447c128c25107622242128c38d07b21f8c894825111522246457828f1121240e0c58185254d0d0e1a189cb129a19244dd84c9031d0d0e1eb80b106860e8c17a8172868702c41a18910903b0d2c6b64343851e09e44ef890512650c860c5818505770b7c3f782dc84a3240c40e89c6816302c42de85b30e3e061c12883271b660c82128c25107660aec69489ca857709441d9838d031606142b082bb11ae2b6c37286ed01f6250c17283a3051a240a15dc3b31a5109462de85b30e3e27a41a2856103120614146891705761e748948d0d1bee1fac052864b04a2254215dc38d030e062c3c987e307b20eac18e8325022657dc0a4895100fa0d2c46f40b1871a062c0c280b113d225a449383ad108e235c3f186e50dda1e744a893dd01f60b941d19231122d02c61c6818b030a0ecc15d87970fc21f8c890879d225250444e5803511ae4f74686914d0c961b9407d80a512860b9473083a3133a02c448142bb864e0614199834312ce257446287071b3e0aea493c33312d1246e2be8d7e920b15f4a2f48e98fc2449489087dc84a30e8c12848e5871e4b443a548e18aa60e3c19e8dbb0fd5041e083833112c9235eab883d885eb053417a48c3822e556a455c38d13711f7670b95b928951c6e7a6904b027640521c8c3cb030e062c095871a866f02ac0a942f19b9e0cdc3a08391074a455c178805102e60f3cb24433785e20cdc14688e91222260c47e46f988b2084c22b42f58e860f4c8ab42f185760cdc005801d021201444a988ed064e061c0058185003225cc05b839701560404b5b8daf1ec63d946a382f505e21e04b014391866e0aec0288352866f1be402888ed066e0f243ee433780a223b419b83910fbb09ec48f47778202365237cc0512c92059c1e483908dd30f441c8c1870312384a19bc05102cd0aeeb208bcd00a2002c009808b0c5e059a0f9c3d928261ce20b3c90b12f60a44476405d9b0a0172083c8ed066223a202ec9390676254a028c05107860f1c15d85bd00a20f1c1e085b30e420e4408383c3078a0eac0c38013003a07cc1a7812f00ba15dc19b88c10e12045c815825904b6059a19bc187030a1c2408b902503b240aa0f9c0510b7a0f1c1e085b30e420e441e1818703e60cdc13d8db111790cde0c3818511821c2419b907f03b2419a0f9d641020e07cc02883c70b660f0c1e285b90016004c00c80d5011618bc22688d6872301441e183c111d209ec48e410780a20f1408383c3112a09ec4484107820e01441e383c30577245c13d8936820f041c02883c3057601441e083ab072209ec474439184f64ea447242bb91c20f041e1891d12361cfc08b82bb0f524fc215dc3c107862474195829f07220eac3e482bb0eed16c648d83c1078624741e28013003a04bc08b832b07b640d2086c25d04b63ef2083c6e500a20f041e383c50756192405d8107122e239444888e9120a1c249ed94011111041e32480510dca02ec1e183c1078e0f141d58367021a1d542a685b10ade041c49c87091a85041e1c886ef124e041c4ac45b192a21bbc4e0410d93b622ac4b0892b021a25120ddc6ed112d04361c88577020f088c3ee4051821a041c2d8800b003202dc028864b19fd043608381bb0b5616f43a086f9001600744a686491376043437445b1837616ac2de81070e821be46bd8ebc8377041c1b7874103760d3ca5041bb820e0dbc3a094a1020e06ec0838187030a387c0ec8dfa83770d240dd41f3869e2f320ddc8c50b7a1d0c2d987210376237a040c187030a07cc0408df0820f06240c581070742230a083cd71020e24441ce88e52a1223f2083c1071b7a16c24b2c9670ca225922d8c185047216c26dec00b2cf535c60c4818b1187373c1c246498c92253437789ba8c931bb4375893e846b10cc9bf42158ac2574c6fb4107804a455c1ce8387001600740c28019016e08d40838d71042a192446188db117a34342b080ff0f4a22041ee8dbe842b08d40c3818507ba08526b8c01d0016041c0c38185051235c46de42358016004c044823507ba2f3211ac39d030a374c0739073046a16ac005801d0b7a041c6b886f91af640326e9c00b003202dc2dc85ab0026022c31784550cf63e9a6e7c00b0026006405b808c9b9706240c5839f2cd6598c1c24dc38cee0e9cb354db7878a0e848ab4027873e002c0c481850032009cb354db3830e004c00e818b0262563c09a490b851a0a644854dab8fc626463ce91291321369e0ae8172931b1c3c4c64da58dca) (q (ReplayFast.packedGroup 6 0x1484275855b135d14b628b83e107ce14b42bb857513a226bc49a89cd10fb1bac26d882310fa4f9a49ac92103da209c4bb87a52aa514b641583e707ca13ac4d7852d139a248440f88270fb61e9439f89d103da554c4bb4923879a22f2490c3e107ce245608084dc8a5b0f841f383e50e7a1bac9f1852c89d70f9c1f1811909d5240603e833f0295138e1ce920e89c3138429184e291e303340b748eb844a0da4154824b22aa010c01043ef8792070413683ef06f20c9c701485d868e217243fd65319b10fa61f4917d114120561f283e70fb1197e38384e887130e2407f955d02a514f632f81e0872b0e5429e887f0a5220544ca48e980de2212229c03f08a646e22ffc0410bfd1546337917287d315441f4400b878e0e842b3800a91bf06d45fa48db8af64b1a46cc0ff02022fc2465c5df0c7e0782013c1f10325002e00580268377002c0dd48c9801623a2463c00b132d06f600581bc918b002c69848c18016266a45ec00b139d22ce00588b28e53002c394400d80160032447c00b126921a6005967690cf002c994450980161422090c00b02411a9600586a490c7002c491446d801611b2422c00b12411f0e0058914842b002c10a477780162402386c00b11e1033600580cc8dd3002c47546958016211232dc00b0f8516fe00588ca8a4b002c34a43b18016232219ec00b10d10c5e005865a85f3002c43342f18016218a0f6c00b0a490446005811083c3002c2df4021801600820d4c2430351062618b8754830b192ca5940518ace0be2009c1e103da3bf2005c0130512002a009c01312720bc2009c01312721dda009c18500a20e7c0c4824b0c96004c1d888db0e1a24da009c01311b6223c49d88c7071e24e445e828f11b209e446086e911be0cf417588c49277014449cc231001524de0c4818525320142462c3c9118907a61d181e89267044cac8492f879e059a496c19b239524ae2b38758924f1b3c31e86d0923f1c1c5af9410923b06844964917843a00f410b47d580ce00f42f387d492230aa4a2b490f8ab6041426f490b8bb2175c3a849038012001409a48fdad625222476c24d26ca1252474c1211b59238e7fa813b1e3523861e48379055609c2121c0310485230e1db88c29173156c45c48378ade20da3e3c1050f8d235e0a69136916b10cc68348af86e2551a093d16b024d062e0c589a28b6f0e7ca874195878216da0c3c5d50329015e0c38056915300c46f248978062343a0d9c0311be105fe0bf81b2912b00e499748458e82533a3e1d1d111c50c0e1e483028c930e849dd446d8b0211b22ded3331415049e3078126801b2484006437b86f641722dcc5d726c516ce19c93de8b630ce4a4745ab8bae34520fac03103e912461db937286870e9c4224215879a243a0ddc5831a621daa040c2ab0dc5017625f84c31581009e69c91d2803327642c9400b912e002c00c801300ba24cc013828713bd01760c48185073e092405294b92cd5006644b8189030a0064b35911f074e0d0c0dd808112fd006600588970032017414187c282cf1d04630405d8cda017209cc0ad1a0500663258019014a004c681897e8033192c44b8189030a09241d383a312fe085449d400b8922225c0c4818502ce002c4bf80190f4a22046fb864b223e24ec040d50912e500662b08189030a343488c80a5228a24ea005c255030e002c0c4818507d600641cf8d830f8200bc124921d084a11c424684a50102061c0c285ab17ae379409c8e008b5737b409c8e3c82cf1d0400c81668923124444b4167830a059a248c3d7030a12440b3c3a71b92059a248c3d700bb01740bd43ef91d24e2a19ec187031209b4135868507dd0bd66f48e1682ef157cb48410d83b207c484940b1892207640f78f08803b0e9c6e440198786372a009c0b10e82225c1d3801322ae372c0bb401385ea225c1d385b90b66061c009801d030a00642d583b107b60f0c1e08d730c92370c45786af25020cf409785b1021a16f4829813d203d16c61e185b1112916ae45483cf11ae22d42d5897a91af225c1d3866d2cd50bd644b83a705ea02c40ba48b585320a1c48f48af802600640b680d4915302c40bc48a18726210a44bc2f100a21ddeb2a8293051223b234dc5170d351bde20a899e8b7b061c84090b31f9640d41308895022e24722d5c283125d0b5616a83528163364405886f6821f1d4444b91828163364432493ff1b2222a445080b10eee16ac005801d0b7a24ec37e810f12e604143778f6e91534ffc3bb8d910e820e94a6680b12c7219244b988ed030a062c16e83270b66061c0c485bd072e05ccac482f52d6e04044a987211eca0bdc7b848a18aca16ac2de866b0dfa1d4244bc3a50df91dde3bb93ff05e20a4c14688bc91230e94ac447779b221bda0b3c00b00321bdc0b38dc301711bde0c481850c92364c0b34649831206141d0824900a10ec60a687411b6d077e78581df1e650e461c6855f02ad0d0e0dd893a81030e7c0eb818707d60f0cb358dcb2676020219ec18b030a0e8c16e4321907a36220ddc05d071a19240dd8945129a24fc2aa963310fe2204a6f88150fd225440f3899529c2250c2b889390722225a0ddc05d064206ec4eb43218c920e342aa833d064258041af94a286430cf42aa838d1376453447088d710fe22841d983ad102a27044ac81e7072226b20ddd5091361) (ReplayFast.packedGroup 6 0x2bc43e88a31275055640a8555097213a2057c15506c220542aa80af07ce0f8c1f28481269d0d861eb88150ada10f42cb883d101e2084490836109c110f62b5800b0aae1d4421e889c8ea315ac00588150972205469984c31341055645188150aaa270c0808751104e20843d2883d02aa165c05684c3105626a243ec8a313d6155c45b88151a6627842618597107a208443e89bc8aaf20542b88555015e0f8c2ab848189023a6473784430a3d22b62f28400914720542b7855507ce0f9439f934e83771a8c0dd487d82021d42115c22b024120961a4956c902b02bc4d980af07c20f9c2ad8101036a251c45295f090231344a2c463f8c7e460a402c29f065a5802297c6910a5d1fb620a84672a591ebe0b484aa8f3316141d8816e8ea30f841f3854f09b91cd60e381e08b07128c28a45598d2e1c5a2abc3e707ca15c49a744e1933226bc4ba8583001512de057817a89030f841f383e51cae4d3a23ec6e5229d063e383818e88f7161c005443d815e22b425b956b116110ee08184e0831f0d0439a40af887602bc0c7847b133210f44018821124111ee0c780af0ea10d861f083e5015a157c23e418f815e10ec1b089851312063c2758992831f155c0c783e107ce0f9471380bb0c961b9423d40af88760d840578481130a12ec4c74481896a13044d040af86c210ec2ac86b10f3202bc25a89a527fe23e449094151b5d02be21d818f06c20f841f383e5130a264c49f85571c4e02ec057864b0dca1fb4240479986c210ec2758559929a266221dc18f06c210ec4c48559098226dcab596a102e2270c4de895d114515661b0843b131215644db861912a915661b0843b131210f4401879d031e5a844de88151a1a51b405288ff09b719bc730443b89d6248441387a50f32209440383610876264c21e8101098257c46d788b92afe27844a78913014a535c46e443b904e1e944128807031e0d84b5088651b5e23cc21e890d098223ca0c7c18f12ea10ec2758980887710ec0c7836112da12d4260896f12a225f221dc18f12ea136c4c0818f06c225b41f083e707c6156c08084dd104a209c40387a5087636bc30c88ef27fe25f226dc18f06c225b41f083e70ab21bac26d8825100e10f23a8c55f07c20f94056847d1022201421e44e987c20f945c444e18dde13820c7c29906c21ebc27489850ac6263c1f38989129619ac8e78751074a1b940c7893c89d34abc1a2836110fa22ec4a9859d128613a448a8929075e262a4a1c14d1286119c1b08619005e51144ac487d8f5e21f24a9c57b12a6167a274c36112a213a24aec98710ed25661f083e311b6439c85f8603106525561f083e321be432493b90f692a71ebc2b1887c92a3119c2b1866b2bca592c3a88045225921f643e89989177119c2b1814d0af636b40698e730df61aacb428505005e152a404c799101110f61f083e300fe10f23d7c36111761eba4a6c4b51311252e4c98915131125162018401000a59f23a7c07f0e9d250e43e89b6927f0d844c7899327fe23ca45dc4b510fa262223dc47b0fdb1fb426d47df86ea0db445e453587a222f2274c87d13790d8645d853509d221f41b083e107c626f445187410aca24640a6857f13860ecc3ef8345135e204c4cc8467082a356c2a590bb02d205b426983fd0f8522ee29a84e90a2e22ec1d987df10fa26ba49bc6ef031d22ee274836110fa26f44e188a30aca0d0c14688fe90fb0f841f3855b02022294aa947df87ce0f8c2b987072b32504229ac5350a2e13a445d814d10fa13ac4e187df0e8657dc146894111fe36ac49b47df938626641e987df128521f643e893e928752c44db49378506211c494913912b514d627483610a6a24da49fd4c9135d14d6274857f029a250c49f828d29961e743d2859f0fc6220429a8283108e34448a6895b11fe24a489c8940928715fc6bf493f922a266243ec56110f924de48a88a290fb0ecc39e83e707ca15cc3ecc7d92c2121d6aa987a511023442274c4e910fa24dc48c8874926f13a443e83e107ce145c4bb89750ab6040426e88270f321e942d88dcd2a0a25544c08387124521f649b887c92735054a82487d83da0d8449c44e986c213a443e8937127305c445b493782e222ee1b088a7914613ae2b084ea90fb13a443ac93913011f7e1f083e509761f7a274c4e910ea1e7c411892112e921d64ba88751bb625ba43ac5651b5e23bc45c881f8cee4952274c56506c202ec0b886e511760d841f083e707c64a9428b88a3114e156c26d87070ae613a4414881e90575a844f247af87c20f94a65855f141114b61a2879686c30d842b2852d25490d863d7836107c20f9c41589af0ab221f2415c73d0ac224da3d7c52d082a0f8c87244eb87c20f9c43e43618a5a0d844e685790b3e158c4de89a5020215341f083e7114a52921b0c52d254a15d42a684eb06c220aa0b2c7af018605946e287ad0e06222c9fd841510ea54ba49dd4c9138524e6a648974926f0f9c1f285750fb220ac2754935868a58a23efc64f0fbd24561f083e70dd615648fc8d108f5f10546a4452d87c20f9c29688210f5e156c48a48318dca4aca3d7c9370a2e14b441089350aea13ac41887af2d1a04644ba81ed27e2270a49bc5170a5a208449a8361102b156c2b089bc86c315d427588310f5e20541b08d4a926b26bc490c55b124114b628b882b0a5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f1413d827f16b62b7c1cf960b0ad50e3e09b83c706162f1414394b119e1076e04881da8617203c2328859114622c41f088f9051a0e3c5ae89290616133c3f043e1901e22c4451885908ca56ec1468b5d1b5614b2185c3b306160a341498b0d14060f8453748b188ca228c407885911f224fc4908941071e0a6414682931162280c53786a107dd25061c7828d12532c7c1758a02924324a4490493f851a2d72494c0d305320a3414988b127aa29ba490c8f912520a345a28b1f0662204a47cc90511f1228e232885911460f5c4908173044a53040698d3b127b0a641498adc924311941eb81731242203c42c88a30afe05342b184671176034c6d686fb2b1603d42a587450d4a19d449dc3fb2669248623283d702e6203c42c8921114524a61d983ad18b524860698e72922b1d148de48a388ca4abc42c822523362164232942901a60f3c1128299052609ac6648cf315ba070405683b318ae0cc40bb485988ca248448a8465101e24a4451480b90b2202a494c3d702e619bc2b192d9014a34cc1418bc70ac209a20bfc299178502be057817e8ef302bc3bc480b815e202a406c0af1019168605785a08ee302bc3b84003815e000a48ac465122a228a490c283051a2bea48ac3d702e634cc48a8bad075e0d14b148cbc922b532c3ce87e3050614b45e348a39146119247cc2991161155e43b855688cb119447c48778d42399446d84490d9d215e97381308aaf15ec48a44cf9406261c5ae4465901e155c0b884cf101e155c0b8857b0ac6120c68586a70d4621dc42b874308ce248410a85f107f61192490d3710266219c6ef81172992312a43bc80f0aae146c73244cf90ee215c4c384ce90af532452747eb9cc250948d44557901e215c2ab89050fd63334afb8bff0e6631040b88d5914951fae42b880f0aae50243d288810d42502c36647518c9600942eb839f0b6e08948ca83eb0cba082430493ab03c21d1418345578aae05c4525956b199a3564afb8c410e662ffa2abd4090f361e94892888102e255acad0892912421d442b0839f2c161ccc2ab93830fd524a6a0487a511021e6c89080ad142229748a683bd1436340c32587330d9a13aca7a47518ea2316c5e383b72521248657d938316b9215e42b94c91979215e23f8856922b1a84adf86cf11d2236a477ce6111de46a2489c309233124360b8880e8a5702b425a852a91ff0f3c0a6866f074608948e89377270a1f0405a85252952358a47cd4c9190523ce0738f6091df001ca1248dd879a52c2458c28d16b122be14c8b5891470a641418bc290570a1c646418582ea0614647882b053233c2415cc8f051a0a0c5ad94eb1789203e0bd8185830a33bc0da8c132a12336a0c2c185026e0614407817510560f140a688a3073e08942db80d31b5a46546c1843d0d560e149da8da1040e03746a048a3915e154c5ac8b5d0986165cafb947d107a2c3453e8b1e9057061440781750aa65304a75882b0f3a20f42cb8593097215bc666482ba46250245a24185901e0614ab588a315722edc41588a38986215ea648cdc90572ae41438cdc8fb74e144b84185901e05d40c287db178e0a1c67947db8aa615bc3ed84c30b26228c41e47db8ade154c457882b073e23742ca883d28fa1f6c1f68733170d1f6e53c8c568ebf51f45504657a8fa31020c2c185099f532466f44658ebe4cd20c2c56f08ca12e425f84cf030a154ca3a88b0830b0614a648bb6830b0e6c2a983bd0cae3274a3e94bd030a310438186230c5e060ca4f81948caf19bc1de839b0ade154c2c991a1030a20f4342879d1b0234340cb80a5092a49f496444cf8ade51dca648b4e88cb15bc2a98595107a1e7445885530ade165441e91290f3a23bc23293dd225e51f407d86e51b462e1a232c2310aa615bc2ca883d22521e7441d91210d621cf41de91bf0ec21a24a048d0d1b9a4f748978df7014e03f42e586d50cae215c23284cf0fb523be2a9856f0b2a20f43ce94731b9a2d3a475c4c30972332246ec553116f22dc468c4b3183122de2b78595107a1e7446883ed116d2346a448c14916f52245ba48b19b9a5224604482b9056130c5ac48afa8ee15bc9178cf291471e746e68cdc90572d7457d83ed16b1203e451956b19e2130c407882b0966305a407c8a32ad6203a415d56d069e20aa453c4c3077a1554b5a48a399ea05d42b788a31be6305a451c555078a0e74a3e8c59113b0d241ef40eb84ba03aa43ec28d2c5d21068ad883c87c70d241f1482b852e2b7a413cbc3052e2a0a40ac27f15b9203e5e2828719e11fae13f8ae08ea34e0ca728b868ad7356462c45578fd62dd2275c709145513a62df88ea89c30e9c45e42bb8746065c15182ba896f1fbc16f43e78d0a465a079c0f307cd06162a9815b030a4682240d3e922f6265221ec0f31b0622bc1f3c07102690f963d1866d298a1bcc422800d0c461b1a1f1c39d054637440aa43e185460d2c70143618846004426b41b182ba05d20aac7a9110e378c9f887030226060a00cc345003102be25b80af10fa0d840aa81b086c302bc43e8557114d06c61b080af10fa34cc40a855507ce0f9439e934f0ada0e6c1f083e309d626bc4cc89b72b76130c91789290966165c47f8941107a21043ce9129100e34349ee912f0e9a586405280fb0dca192c4c496a51b46356c20a88d128a2256c0d8908486c3) (ReplayFast.packedGroup 6 0x2612501c4150a2913a6a3d87528393072427486d307092586112839f12c11f1601287c513d7192c74844e98556072c27449e98392360a4f2c6ef14a9262e182898a93c31d0c6ab40a3a686048c3cc846f0145277e2eb95f88837106c302851093b70de407c87fe93b33f0c06c8f8489c705a427149d795d2532456a49d1882a160422e94d12a6e4a22271c007073e2134a88806b09c654cc82b940e901b12fc25c880d0b362fba4e7cd792a4e52124e6cae928122b3231cc5a70c71272e7e180dd1e31271e0cc9514938b130c25c8c4528fa335a4e1c4d10e412056b1088149383065c44c91468103134404049bd909e115a43dc41510f526ee22c845d008a18b42044911824a24424bcc19b12f1020638a808093730864b5e919e92ef08344bb824c8f4f490400787a6936f12e425f880d28fa30d24b0d17312c2092a4dac07d1dc11e9e3d3812e936724847ed49b18e8a198c3e048af915e40d24d7d5132bc126b6112839f281e45ca4d4c5a326890ca62a28328934b05a40ba49a3a79609324d0c197291a451a4cfc00f252506e60dc8d2c933b588c13f962493373d340f190909333190c3574997849e178c1244993a11e078c7a1494d89f61abc331894c8653150c19483848a8f151ca97802e931f1344194898ba96e07824c4c4c309722ec24c2c4c309722b324c1c29f01fe409a4c0c55513691c5e0b595188d4f1a9c38b496b92d626524bfc457007e11724bec53124ad1c062c087010d3a13f4963400d8b0200344bdc845083e4b1a4bcc22903c125de01c921e92eb02d44aa45bd880217942de4973882a534a4b8c29905060a4c543496f8a5226524b6c3f1092925a61d89456911f040466246958ace223a31fc63f0d29259e9cf824c92cb31acaf88be08b230e9c29884d10eaa16448c1492f844a24ba4b0c043243923b605a962111d91ace87b86b321f1256e24e939c92b32fdc3778ca692ab1c343af4953829e565a0dec467094e17c40de475f8ebe02cc010494f88ba11642ed8408929b08a412740d79f463d0406b8fd892830d144a0494b825a04940104947832e447a4a1d16b1251250619c834117a924fe91c8beb0dd62f9249ec339153524a615183248cc719d433181e08ebf1d7c010453f8b9214fa490c0e101b23e92489c41b0c4e115a486d00f208e04f485542c780620b1a478c7ff02cd22de86188b51b1e42e2458cfa901b23f7242cc3b3077a2dfa051c12907621ffc05148158e1a134c2519686901b12fc25c8ca48ed30f3c478439582060e523afc7ff25f11b8e154831a8caf0a1c53d45e789a21b8a2c8c6730df90fa6336915486171ffc1c24303849209342eb93c8839b0cac6cc401da6620bcc07983030a4e14dc3d1866d07421d041e283df039a089400e8769070a179c5e441cd860622c407982f310ca0734399830b097233342cd8bfe861703cc18182f311620e840e6960b0e6621942aa830b04fe2f1c5ba83e917590c2e570856f0615073618188b10b1a0bcc079851907420f141ef87a30cda21942aa86570b224fac3b482d3121a089c126875f2c2e003c0e68f028b2312e442c85910ade337c62d88051831195e32b8ccc861725e45494303a6620bcc07983a10e82053440682250b6e0c2c0698302861703cc48982f310ca16341d0872306164fac28c8815221120362c6891305e603cc1d088b727d62032489c0f3078a053417983a10e8234dc060860b1242089448985b69243248407982f30742582c40649218b1a0bcc28c80f31a6e030430583c5029a21941d087410e4a1b5c36f96a7070a0904a7c892118ae33744028c15069e2032490c2871bb22eb2486cccd15c202b466f8c5b020201f445c8335279d23e62aa88d1938a51b245bc8b7098633cc2cd8c1486170c2c46885971076216489093db188122de2aa88b690b320ec41e91210f3a228442c8c1891d70f6c1a793b8916355ac07948af82763fea451c13d209521f67ce80d91fa50c2e18588eb19d9202eabb933481e705cc0bd857b05e61594079859f27fe202cadb80d30d4212ac36784491c0d03ce0798172904f1bbc39d477186be58023a8c0bd1f4905fe3b8885081e705fc1e7814d05e61d046d680d3104e1d441d38225070a34ec079826a90c7119c8ef886290b34f6c5ec482b8ce619840f0423d847a211a3ebcc910e1230b23a8c7d70ea1202e43e880a902b20ac14b8814905733cc3848c56904f24f4557829719192056550870915c120364138287102915762e5855c90172bec1418b2c8faf0a341488c8c8ea322bc596417f8ea205fc5ca4751850620aa393c5a725e11bfe2a586e109ad15ae37f921c8abb202c94545578fae2032001c003101913ae2758a5c899f33343848c4088cb02b40558b448617130c66342f3901e0c2c179846519e2133c2ab8bc4899f1194678828304f609fc6478b5b15be05c41cf866f2c16296c3688c59077603143178117195e057c19c872688cb0a641438c8f178a05c452d813708ca33d21f0c1970fcd0e3e35086cd0ea21b3a179c30b05e6323c665880f05320a0c6788bc5120a33d4056855f04d10bce1858ccb121a296c1c78cf507c20f0c056855f099e2d6c1cb946d05121e6c56f82f305963162267c3c3044a3d542db855d035e0c9c3cd815922320d7460b941f0e663162232c29715be0b2c2b543e194b6)) (q (ReplayFast.packedGroup 6 0x49e20a9347082a1604a63887b2382266202ec7c1262d006e92c8e4e801b003400d80d32661006e006801b135e4cc200dd635001a360c2db820712410036114801b2c6a1634006805d2a4a083a02ec39f0b0a024402e80632aea269423387ed082a4a549ae83fd0926093429886750a2a06ec305918d129901761e2858502de4bbc479400da66208a400d96350b1a017433787c1073e0f141ef8585029a11c423193a30d321b440b484a5024e090c21283090c52508400682d109a20934243838313260a121c1c0e91e263cdc7a98f0707063cb2142d0f920e60a1486442438a3e18d428685db12f90176b1a801b045201720ecc6bf21f10176432805d084a1fb420a8127048601f47708f1323da07642ee8f068487275c26190df211e0a1c5eb405d878a118c0b4858d139e147c4cd805d0485118e2c2816f1ad2048c094897485b719bcb094229841e58d400d858d045205d420a87ed0b020e7cb058865078a4fac426810b0d060b6c0dd84630a2a456427d92f70cde58843864463829a10543f684d3131e1c34301808707fa116a16dc3fb0cea066c31685ea8453083cb1a801b0b1a0b6c9d18175134a129411494850c1626c216dc58d003658d41cf886527d6090c341858d0a3e130c25f8959220d090e2c6851f21e908a66aa851f073e582c42684a504865a1c0dd85310cea2052107d3310036356c2c696350b020f140b781230252147c3af80b51161006e2c681750bfa27540b484632c6a0e7c2c287c50036512411482db0e6617bc031929526ba49e4126820f0d9d17be2fe89d52c6a006c3e2846302d208a416d83c5073e1f1436786cd0c4616fc9c2824122c90b6e1cf83c507be508436786cd00da175c31185c105b616fa114c463003608a433686cc845358d42fe809113aa05a400d94492c3e17bc39989b7045117beb1a85fd012217ba2fec4632c6a0e7c1e283df003617f410986ce8bfb118c00d95652c6a16341cf93eb0bdf27540b4801b28922034114420f8c46115422685bf041e536a2e0c7150e3a262a271c9c30a21118eb1a839f078a0f7c2c289d502d2033c06484e32c2e58d400d9449073e118c9ae8091084a1054a9789730a82155422a85150e06170426184b9131252f466b45c1a1f63e9475590f688c7075cb058213040e08342318569a1f6411c7d290f7211e41cc42f85ef04b635da168c1a105820b44a2b870c89c727540b49635003651241cf84e3130a08a2271c1692c1608a4231c4c30972335c1f2cc4506ab1554a3e4229a26a4934509420f8e4233e49b441cf8b02073c6bc93c4822b18ac0f040898c7a180c36286ae80371f144ea84a1094a58d41cf858d022a45ac00d809100c6109494a808926ba001c01d8a0b049a09241e28379134a083c11483250e2a1c742df86ae84530e7c1078555267616042c6942105ca08a434c866d0b7e15a48ef422989f627148ac908f21be411c87b90ff03ca17f2107d1d703765084014c5df05c9006e08a87c513aa1284b1a839f0b1a006c0148229041e53e2114c4a1094a1604114869910a20c261e0916b267618a43e0884509c61c5416dc2ab064908a61e0916b073e48ac91689b306f20e0411484e31ace1aba107d63513aa12843e28115003600a41aa820f07ca045400d963513aa12843e28029041e1a642c0858d05b64cec31487c10f6e211216dc7f30da1083e4ea84a5245648b422d8409008a15544e29134805316041cf858d078e475ca58876b037627441ef8355298a13d42b489e08037275408a916b094a58d41cf858d003600a41ef83c1048500a64ea84a5022a45ac3e296350b1a083c34c82db05d20c242df802886130f043a2871509c65212014c2310da218d42e085dd133a41cc7a1908f21be180401442db93aa129408a916b00361634121420f93aa129408a916b00361f14b1a858d09f62844107874105b61f02107c3db073e138ca42871d061208a4357401bac6a0e7c1e391d7296206ec1ef8355194218dc0d19073003643dc7a190df0862118a08ac7c513aa12842c096350b1a083c08a86f90de21a6431788518da219b43f9c5bf0e8a1ede26885690a951bc61cf94f9073e582c27d9159094a16041a787b705b6164437846f9873e12842528581078e1dac0dd83df0f6e178437c84f513c219cc2b447b7873e25da231d0f7211e437c914932517ae21441438462822b2754b1a839f2c16163408a956b048504562c689d5094a58d41cf820f2a3e0f144d294850c160f7c1098063011606645058039049a00fc01d802303ae08c465086af20e606ec2e085df23ce1edc3f9900f219243dc87e811521bd083eb1a839f0b1a083ca7c4243909a1294508851f09a25a1a107c9d52c6a0e7cb059359094a090c50d8603041e18b40dd8a0b0c5e1aba50dc45b109e0862121c9d52c6a0e7cb0587c509421604121820f143655ac362862b108a1f0412684d1249a152c426854d136e284a50dc2430c0658d44ea839f2c16328431889df249a2134509d00f208e04ec7a1424393aa58d41cf960b26b21f14252858d0432066c0dd8a130da221141ed884d04861b7ca424a138b1a13ec508c4a522b22134a424a0b8452525a0ddc3c7037527564798921001e1604b0b803908de27540454a09878224524d9d54d08b524868af80e901c23b7a479c92111e626ca4c2c98904fe) (q (ReplayFast.packedGroup 6 0x1c4c38c8978834b1e740d292311611069669b858b23a61a44374869f0f3a34340528a1b1b020d3418792cb13be069454787f52aea26d20abc20f09720f94640815711610f963b784b9041e33341f28c49023615b42aa8d89107a20fc3ce87950efe4464603833528ee2b445a683e7869e26144c543e5841e12e43b78157199a335c2aa8d89107a1e744109119180e0d241518cc5111e36bc8a08b4d0dca209477a8bb505022b421aac56f07721c3c43d85231a85083e1aa820f02ae12e41f287570aaa079c41d91210b5220dc3ae854f07ce2e423abcd2f18f90f96107933c86ab083c25c876f0eae31e2107c76f0972055c998820f06aa0f942aa84b903ce20ec41e91210f3a36e42d48b8328221d741ad868502b2465c1f4435586aa3102107c9992662055c2aa84b913ba15bc0f3883b224220a42d4894d041e24443838dad022644fca3b8b42841f12e42c68825041e0a5c53f494d83ce20ec89085a9107a1e742b7825d0eba1a14069919528ee25324eec5551b1220f43ce91191806362441d9121104a546c5d849998ede12e42b7801d28ee2d1243dcdb9023626622f7c283051a2bda0abc5550ede12e40ab85ef03ce20f43ce911b0eae223a2f7c7571999055e2aa815688cb28cc3cd43e981562c6a0d7d46d1695055e25c933108ca0fa40ab874103ce20ec89081af190217bca8d82a31722235c2a741af83ce20f4410879d107644842b684b9035e33144479477228227745a641af8ede163428c83a509721c1ca08951b22120d6c39195050692543c5d5415787d2079c41d883d22421e748948157190231fca8d8d0d1bee2e44052864b26ee48c4594415783ce20fc3bf8795107a44a43ce883b0fa244840ab8cd927ba44bc07d86e51b46312408d870b0672052417f873900ee06bc0f5861710f659320abd1290f3a36e4a08951b06b6055c0ac80fb014a293c62388251765293e0ad912f0c961b946d18b8326ee48c458d43e994ba079c41e879d149e079c41d912128220d6ca8d883d0f3a15b488c815928ee2dc405283e9161129760f3883b107a44843ce91292232301c602951b07362f8c88c8159180a2dc40528df70c9645cc918894c88cb12e43b78ccd0ede12e42b78593107a1e7465e801d08ca22e252dc0ff06825512527d119180d28ce414913e945704dc5bc4a2381fe551250dc39f2969284608d870f227d282e08085b093ef0dac1ef49eb86962f024f0c34b284d275e1d389d692870f4c0a683a7054652dc4a18a8093af0a8ca5b89428fb70e8cac442658fb6099411793550fe927563b7858d13a3119405e85191f5112e625c89cf8ede163428c90f4938b0e7c0d089c386924d2a4dbc39f03420d2498849b380fa54e24a1c2a3079a0d2c4d94273a2521e7413941a1832e1d0c1d19589044e0f34151814d296e068c0d086e902424bec4a187f493673bd417c8719038e46ea4d8c60b0fb526be151834b032e0b74a038ef489330e8c112849911ad26961bc836b05c108ae1159588933b0a4459a499b82360cd20c3cd651202061a4ccc70f285d10f6069843d1b59264e8ca83eb12c2072c415498f849e09341bc82270332048418f498d86b650424c5c197134237bc17149858dca1eda4c1c70b146524ce38394bc91630a6466b476f873258d22a7cc81165231dc2b78932866b01f419a81488733153c458898526620e644c584c30ede260a4c5c76f19ad0e662a79331130a22c42aa898b098615bc00695130731262e2b7800d131351dc5a449858a9e4cc46d686a1233656dc367836b2386543a4c1c00d116223e45a64399a8e60e6458d476f8d5a034c3b7497d86720bfa4bbc5e10bca5a9a4bac34f2a1d072601881c8839b298c52b8a23039a28ca32ac65519f9058e08b833902c525ce13291172641153e2a79669116200342a78af712e6262446849739162153cb1a89732ad62ed24b9c56f116200342a78911a8ee2bda2a7c8b1001a244413d854f168506fe26181be922322c4006891104f60a1c5a44959a9922d0a488d635116224424a6d119161124ce4ca917d1b5d2446006956b122209ec5a6491184f615bc006858d28fa37cca5e8b1b16121c0c0c1812b02e9243e095818290f70d3c10e425da2322dc20bfc17f0c41096e20a887a84b3096412e825b1f75241e09589110f8523161a08906916312e400680bd097921ee89091250b0251bc9f88de30a8224ca42fc27b050e2d9a12cd08d04b23f5a1c4c6ef121d0e0e19d83888353178c0d441b780be06da185c30b07050c2627d8308837706eca2042d78726260a163c2d7058d009e2e480268fab080c3ea47f387721fca188c31115c50fa61d383e8803b003400e4851888e4c2240ec063252920561128d3a901b0f2440e42358b8e08d20dbc601036d1fce08d898c8f6f0ce44fb46f785062e7a093d4c7024e182c37b475f814208ba3a9c52f074a1bc417c85310ea6199419e88c528b11be61d783b317691bc61d282f90ea91afe7ed8259211d1abe19887968c5309ec59445fd820203fc5f245efa8fa30a22f5cb291b5e31da249c3a50dea1d4a243c0a511710e662b7839888c72d9c3278b6887070e0c5cc829115e50e0e143827b16610c2e14c8283051a2bfa184d22d118d0b4610b936b0439072611281c8850b00944f5969c848700fc2044229a7b20c2a107c39f27d5) (ReplayFast.packedGroup 6 0x3c7c09e8eee83034c840fa40fd88ca5412054c4c90731029eb1a8265030234cc2c5802d014e02a44e289b701f61b942aa800b003a03f48a0828719cd03f600e8821064102a6016801d001a162c2338d331b1220fc3bf8795107620a43e8800b0ada02a4261828101fa3144552834f090d03f61ce83b502361c2c3db85b10b6644fc37280fb053a2b5c057c34f05c102a66318a0b19cd029e2a981811a66099400e856d0b2620f43ce912903425acc68693dd225e37dc05280a9014e03ec07e86e50c965a942e5856d0aa6164c41f879510761f442ae864d05021b9c54f811b0e1602bc4be455d989e266c56a439982361c2c2764265830258d4699839d0b16030469b86a30b1e0d241a782650732002c143855d04f62d922aed4c90aba09ec5a9455d850215722c7c1812c6a0e741e983de84cb182c1e9814d04c915762618597107a44a40df93e714d9137638387d6891f0ce49a64487873a065c3f783791a4a0dec247824889031c2c63341818902055a0adc56f0aaa164c41e879d28ee50242b785550b2620f489491a10e7e0e6c0ad874b03021572240c9d3090213742c785d1090e007442f44879b1220f43ce94791b1220f43ce828719d22d9c2438d448ba30bcc2aa8d89107a1e74894883f0f2a250c14385d08dab362441e879d1b9a26144088c8b069e4fca2e8cc9716ce33f41cd8d0d27ba1d2c3a680a501f61b943258da32d4a31944cd8aea8b1f15541de81ab234252f43438707003a2d6226ec589029a119c3f687410ace152c26384dd106d155e26188f889bb003423885550e7e15bc1de81ab0b1e4684a5e8593269e1a243458687107a24243ce8821020222e426f84dd014e1b542e885568fdb1fb441bc00d10bd1fb600685550ade1fb40d5896b0b1f163c5a947ed801a15542c78b65077a1554a3c858f0f361e74890883d0fd9120641b855513a612044a682f312f225b41cd8d89107a1e748948d0d0e9a029432588b129b226161cd85551b1220f4894874b0dca1e749ee80fb107e1e54b598c8b15b2368c4cd8c5292db15545b48d890cde20f43ce882119d6132408088b909ba02944b6497985e624ce2aa8932929b20dc17989438ada51da240c9d3001a20dc13d8d610aaa15bca5e947d0e06250c1cd8481163a243c59549439666243c592492d982a5acc606491182022ef247ad4c9177d2386666870b1891235e88490ad0e5e440a466c22725f122c6b598b54911f159c33b918490f71c1c6a14837874a5332417c039246920469188b548fdf065c1d182dd1dea03ec37292688fdb35342b78763132a1a143f68ca685f70bec81442b9853e0ed415c47278e4e135a3ecd6951e711f1e09d900a8f331df441795aa8b830c942ec85c08f0704042ad951c8efb15cc5084767877e1c1c4d542f5910e1ea417a427386d21d9a00cc0ff028e00641394779868e186c48f401980321e423aec11706725ada3abc011000a56b2389c7c70f061c4a3a9c6f310211a5633886948e3311bc3cc45598ab21d4a389c3932c1112de8ce94150f8d068e0d184b72b251c3e26489368dd30e9445e469f91d212b234bc6690da11a46b4b80348c8b065c8a389a10fde22622f5c6e91b6916a6379833c8b431cfc26487d88a9f159437842af853e0ee4a8b41c38176389c2ef83a10aca1d041e182250b6e0a140b38189058a20ac35283eb1326070c157800918ba26b2297c51729a1148e77a8493838e0be211ec70904790f9ea7f937887cb0e9c33985d90eb10bfe1d3867312590a5606988e0851f426c7c68475215500a64d18379005109ce5119118835f296c88c402d800658d200cc5232261000e139800302ae0e9425c858d0aaa4cc469b8703003200b42b681e7023620ec41f88290f2a44fc4cd93eb158d00b600e89d4803312e40ab933100320a3c4e74003ac6a16343b7880f04e6006425c961f03ce20f441f879d0f2a1dfc14a8003133606bc1f38ace800712e400c82730b1a1dbc407829507ca0ce4b0f81e7107a44a489786e51bee172c325879d27ba03f407d8d0d005a029408d883f0efe1e5441d87d10ada052424996a513121c2c373873928ee029c03c864d05fe17d447a80028927587c0f3883f0f2a046c0a4883d225244bc6fb85cb0f3a4f7407e8d0d005a1dfc41d87d11336029c03c89cd119a1de4326870b0dce1ce42d085f505fd0f960ab83af9a664cc214ad61f03ce20f4894879d0ada311ca3b8d0d27ba37dc8978b1b014a03ec32586e522e65a945c1827f15390a3e2618d331889069608d8119144d00660ab84b90ede06949988273092615542a7856d1b1220f43ce83e5071a554c00c83af19820a541478b4305461d0c46b894287cb20f43ce83e50bd60f942498c7d054605341e6874311ae275c5c882811555124e29780c11a6e1a5c38986e9067a124a2a7c3e5029a31e46998cc9079a0a541478ac913ae2d121f2c743074a56243be83491a6e191438c86e905f2124c2f1948c84e712e43b7858d0a32042c80a825d81fe04045fe420faad6055a0d0c2a303420e8c13941a5ac6a587c0ab84b90ede0bcc0f3883d266206941ce82a3069220843ce8dd1035e26dc4e286e501f6450466141a582ae4cc4b0f876f09720bcc0f3883d22521e741e69119180a34346fb80a50c960694601849b073e45cc12e8281151e0d344c7824f1b02)))) (q (q (ReplayFast.packedGroup 6 0x53421e8d830b3202cc5ef41c9805a000c6088c230986072455c8c248393000c0168c230986155460881570b2e234441e8b15104200748a786e50c7d0336005801d073e21046c440b3844a0e7c50481cb0cc61f040598174805b166c0668395005a002c00188fd05e637cca4485710f3a20f42cb84bf039a56f415a40cd8aaa07242b78dea816705341e48225073e45cc1c280b501660aa406689e9004107261ca800b11fa0bcc6f985712a2607221cac59b005a58d4b50874c84c7119c94141c980061d2a0acc29915d502a61318914814f08941e489150a4a08941e4891522c6072c0e485bf0495002e05493310016029cb1a81590b361932053c3950ade4cc4005855512c602a44ca80a70b290e5699880a90016000c28f8bbe815302a41ca856f10e50e569988963001502a6998800b0daa0e5400180a9003a09ec5aa40a981524cc236ad6350006055c998800b11fa00743ad96a10da91d6e998800b0e9b1d3441e80030b2e130c28f8ce88e9b1e74a44474b94c60e5452b464d80061932354c6ad07a25242259c3a3032e1aa433191ca88f70a345b24003800658d2006c299051a2d4a001d331001a56ec001400d801a11ec016400d801a002cafb800d001655aca44879d107a1f3428f8ce6815323f4005400d815212cc00688fd05e512ce3a584c309651d2eab595f716ca29842b894768e271bbc6284705815a2ca2373d57910c51b5613d8b688d475a0c949469580ca04c20dfc62b037d19761b496928cb71c1c3858c328c9b02a45df950917a50ed642c8b9d076a30ca26ec75b09b9161e1a0882687cf0de41f3453b8a76161a31fc55b2aa117462b994608b970f2c48345a58742543a2ccc14d125d163e0548b768ad302cc466410d821a15a22c5c3dd11d5160e2c08582839f36b40e745878a6618fa0dec587037906263a281888adb5a844bb8400847315b411c8f7c8adb357c83a455d883212a22abc65119b1154e9a483092381147eaf8879d107a25bc49b450d853e0cb438944e38e0e260a231c46316990b661518dc684a70b6412943e9815a0fa225cc1cb125112be2d185a50d29121e79b84e71ead11f63838aa6821b04342cc405d8b1a01740ba4465844a251c32e865a881f10bc87042dfa222439c273904e83ff0a3453941f5807a07fa0a0c14103e906760ce94fc8407080c16f43218c4e18b40f0405d856202a402e858d04ae05ea02ed635056202a4069802d056202a41e7839d07be0534190822500ba19d49c2827086430ac40548733064236b427292d326aa240c05b8d6887db0674ae588988643163400e83210ede2742190d635073a0ac4054832105e6159c3aa86f50de6034c2c486a525190c8615880a901a60ac4054963504ae16346ad851f012258c2168c4e30a19095e1ce8974841f26fc77c41e78e86161c25741bf8cce1b420d5c0970041068612b8bc082b711841bd4159ad42083a054c00b2661029e2618bba8017029c054800b09722dc2005c15b014e02a45bc800b16fa15bc26196350b2e20ec89093db052e2dac53b815916f6464cb0d8aee82b3029c054815b16f2130c2cb883d0f3a20ec890800b16fa15bc2b3855528ee2bbc00e867728220d6c92a81588017029c054815b16f258d42c5800b16f6130c2cb883d22524f9c5b940a9814e056cb1a81a102ae06840d581bf03ce007441e88210f3a20ec890839d0aaa02a415183491ba20b44a08835b2a0a05645de80a51a890b465df8bd308fa5542054c83d0f3a20ec41491210ada02a41aa94111bae2e12054cbbf01522e320dfc1ab037e079e2cb84c31b122f0a0dfc83b107a44843ce947916062be457d898d2a0906ae00681ab0ade2f442ab8b0283571554a3b859316062bfc5788af91076130c487898122421c0cae841a18006162c2c6800b0642203c0df82d10aa6079c41e883f0f3a44a43ca96b3034234349ee8df7225e029407d864b0dca5a940d542d18b16002c2aa8d89107a20fc4108795177a2444aa885b10dca26dc5c541bf8b1a203c2b681bf2d660b42190c00d037e0c8426194c917750c862cb883d0f3a51e455c8af8837f2f3c2ab8b0083572e144cd8a8082b734cc05389d302b606ac5be81570ade5a845bd896b16e506ae0ab858d2d4206ac40781bf17a615546c4887b107a0d6c3ce9505177906fe2a9858d2d4206ac40781e7107a0c8433796b32d160d240df86d48643154c0f3883d22521e742b693dd225e03ec3728da328ee2bc20d5d6a1001a0c845e981ab16010c8600688f50ade25ac168d47715f106fe1aa8b8482b7029c4e98b6d173a055c0ad81ab15e606fc4478b9a837f2e7407987070f7a1bac5c9415b973a15bc006947715e5029e0ad80a7064200b4432800d050e0b420adc02d014e056c2c5963500160c8420781bf0aae30820dfc1bf075f53246064321875e056e05389d302b6007400683ed1266308c26181570b2e155441e88210642453c372955118210fb600e815712662fb4b5083ec82b7029c0ad84651846155c58a44658ade229ca3b8b1082b7029c4e9815b02ae5a845f681ab1609056e0ad83ed984a5324608415b877a15bc35883990aa6366c345868902b50e66a3b8b1282b7350c382815a8643155416883ed184a2ae460842d1925a3082140c21d00ca0b420a0c8af028204fc7f44265842e245cad241f59df6) (ReplayFast.packedGroup 6 0x17450247cd8726210c3cf879501fe05ec1d080e929f20c9c0a541f1882a07c23dec5c12a2605ec44c83a12c161ef448482890f991ef613d87bc9133241c13d87ee8b830e4c07f805d0b820f14274c3411132042c0018683201a03a467243c582f60e7c02e866d0f4653e427483c48b8305ec1c988430f3e1f2c02e85850b82233400182d68b830e7cab5839310861e7c3e585270f4653e429886e522460c9c16b88af0a565adc468811314050f16a7583c5029a361c095960b019e1b441f381d10b811cf639f873d0b3526260568c768a7b19c429e4029874609340148248927b0d2c68041f7a09e3d4409d901a83d719d449e41dd83d6421c0ee906e83d707dc0f5905a930b10b47a2493d87f648ea45bd0732116576c786440f8872103a45ac345127906de0db87b08c930b8c17282a306ad0f962b283e4817f192445b88b5017d24ae21084190a3511f6385847c8e8f4e74b1b46bd834a045c5254649916e192421a84271e651926793842f21791646889910d0d7a43ea248d425080644b449543c78e8e260c63e819f078e335c0b88a4d19820efc2bb810102c61ccc622419f930631f43a38491022605c45268119022e332462285790782261466a8565017651542ef86490dfa070c2c886d70db61454192819f063d2616afb856e892315bc1e38cd7130631f43a38171149a4fc41c987a90f3a541466043c7930631f43a381710e8e260c63e8d0b0e0607b466a8a4d078e15bcaf9879b0fa2124462291d7199215d408c8018878f0f1c09b8bb0878f260c63e839d078e09fc1ef834f1599260e1a2898319ae0ecc4558cc09307262466a8985071a1d1c8eb8c4519821d744028a4d130615ba4c4d4c9198126166648747068a34bc66b92b1149a0f4c69b870319824f5c3878cd50dd215ba4c1c3d30dd126061d189ae8d4f1a9c415497d8aca278a4bccba5050631c24bbc1212bd600824bac0452629137626e865b1921259e999896692df0e3468941658a2e059216cc34b05b124a607f960f12510c26233857b061125b6410863e895b4e7426b4309a2760c24256480b8ac6202c730496bad064ab489d49638b4656a24a6c5632669250e82090a3027a4022499d01b209e04f4857492fa03a41448584655a03e414c09e90b2841f083c818465380ee1e142178435217d155e55a8a8b2a122ab2231c4630caa194c2ab46558caa335a1bfc14f06fe1dda369c119023628ba1bfc005011b0234369837f06da00943258e308f7b09fc3de4929853e03fcaea49238bb617843684181a72e060410c486f86d254aa323c741074a56241e5857f029a248c2b282a30b6a16b432086470e3e505c2a5886f09ae0c7c49480110696074225cc3c90e3a12e240ac07f2b8d15be40a856f143e24bc1d7c3af184224cc6018865051a2c42499c56f143e20541d78c21015a157c1348c2307a613845888279145524be0b88be88adf369c2b78c23026e2de413d8b11125e09fc54b492f8ade308c40a81ed18420e6c1e3839f2c160f7c5ee8327022e5adc606400380062ac246fc00311bd205e0018816925b000c5cb491180064622487c00318a924260018afc920f000c5e548fd800633da47cc00319a123d60018bda91d7000c62148d1800630e2466c00318bd22ce0018cbe9163000c52848af80063132453c003190922660018ce2911f000c5ab487b800628b2439c0031439217e0018c9290b3000c63d4841800631ba41fc003161d20f60018c009077000c60548378006304a413c00317cd20560018c1a9023000c60e480f8006307a3f7c00316c11fb60018b468fb3000c5a847d780062a523e6c00315091ef60018a708f6f000c572476f80062b4a3adc00315951d360018abe898b000c262474b80062eba3a3c003199d1b660018ce08dab000c52f4651800632ca326c00319a5166e0018cfa8b2f000c5b14595800632d22c6c003193d15c60018bf48adf15bc0808c0c8adf15dc2b7879b0f3e44943ca94e529562f745bc82cb2afe2a5a2b7d3dd294a3084601886516220cde1cb833683e30b4434c94d282cb15dc0b2407380e6019422d41ef83e207bc69645558ade53c42b885550b1a20522c9d009085240022b7c8150ade16361cf858981a605ca2b8c6a129e1023e1d9808e8adf205404b82250ade029c12580430171029e3258669004a029a2b7d4f1102a07041128097001e317490e96171166066497185d7043115561128bb922a9147e1438b9a80330d0400c44ed9356269c396960489871eb42bb9586897f175c971449f8e8a1d1c0f0443d80d2108a1ccc49f27390e561ca8a190dd628821cac6ed13c90d5600193a4839b1f640e690ef086a432a0e6c4392ce107260018b2e836b272c07080e91dad055e0ab8ad70dda2a420abc6eb0dde2a620a1c707184903362bd854a81670ecca08405d800606d2016d41d0ca2193c5a1401d8db2135a005c143000701740058003003a055ca609330803b00740e4856f005a02cc066947712d62c2a059c01d039215bc016896b17ca0a64606401d839258d4998814d0006055c2aa856f0b2620ec414802d0016034c6d68589016600740e68d5b005e0d5428282630ace0e621aac0030df6055a0e6d477161902ce00181570ade00b4005858d09ca0d5405983991b5a044c2c48467029a1d042b3854b098e1c1c27640b381a6)) (q (ReplayFast.packedGroup 6 0x165c3f9888e845b002c11696a1107a39dc3cf87950b1e16c41198836845b002cb5080ab017a03fcada421f868215ba090c1210dc600820bfc5c702fd07ceb1f840f130a3cc20f1c7070901041608289ee834b1af40d28c4083b7169c469419d8dda1bbc6734199893e08b20b3c341068e1f5a0a1c8a903c6225a098c143182d03b62f382ad026103362b184670199017e2fd92c2805312ac0b6823311b600a41b4805f02ce0324067870d01da0ec426980fb2d0e05c494085170eea042c167808b074a06641a295e683330674635952118e5059e02f85850e3212c2076c0c912d21c3202fc23302e2008c014836f11b616140ae814d09ca12acb1584a701a605a42a094d30b06030428b87030332059c1c3904721f6437c02f85f908261fe43fd87b30f1a03b415883a3017a3e9405686f9068a07cc85582cd004e41ca076d0470216403c48680ed06a60ba408f416782ce076c1d1810b0d0624fc2fe900c83b702f47d281cf81561c120b3c36b06d20e940b3810b017a073c2fe8f6a839f02b40ed8d08833312ac0b48029029a08cca6985170182034c0b8836b070e0da446d8199074a059c0e784b503b60d1437c825d0e9d076e5948be318ee0d0440a41cf8216236405e80e71ee5066611984ab02d2534c28b802901a605c40e7819906160e8c085868311b206de45f9020833308cc255816929a603040b8851700520dbcb15814d0b0a129c2a0858311b6445c06981990e3a1c540db81e0839f12ac0b4802906de58ac0a68585094e15042c1823311b605c488b80d30182534c28b81990e3a1c540f08593036f1b3c2eb86cc833318e40db83a30d021b342c98198836f042c1a9894104a623647fd419f81fe15ba0ccc1990dee31a20ccc979053211fc639404d869e0b72014c7af009a0e0411988db0b0a05340b88dad2686033c060962b094e534c4b985410a2e160c01491c50c0a14ec0cc86310bba0c0cace819d0fed06660cc86cc833b194c3c28f2d084e3cda0cccd3d0c0a145c1bc864b26a6175c2df930d0e2a47140cc91eb033a0a3c91e9164833b31a43488ca28333459494d8213011607d4486894104a500a636783812c5605342c284a70a82160c11994d30a2e36b44b99117019e05c446d819d0052100c999803f033225e403f85931e8506662c886b30d6a1ae488540298052460c088823f26a6184c0ed4029836e00a408589db0332073c94989a3033e081c0edc10d0b261fda014c197039e4a4c94d8028839f086410f830d126106de04880bf05dd06760eb8091039e26d20c0c28705322e4a0a0c6bb20350136b39804c822b189408a404d829a0e14119858502e206dc2ce84ab094e445c06080c9019e034c0b485410b061b7c026830506ae24c41a98721124a18140c0953f0d9e0c2a026c14d070a08cc0db84ab02d216742c284a70a82160c36f80d3019e0324060851702e2013446d82a52b122494b3089310e42566c302819d012202fc0a082c703b65912152c6df0956034c06780c10466236c272810b054a4f6449889410e4218e40048c5d0c0a1004045885b017e3bc446c8ff11ece3fdc8bb8fee854b042c36f84ab01a6033c2c291170466236c2e5871d03c2067c15282c516de0a0c5f042c582160b1442e862b0d9d0b16129890c854b1a0c0858341054a01fc1298f191fe6429c048803f007a0adc3158892854b1a0c08588d9117e3fe2129c4b500fe09747f88ee7084e00fc7f7419f821619540a0890d252600fc129856f033e0d0414742538d721ad449985d7125d06de255816929a506760ce912a809b05341c284e9054a4e14ac48233117a05c42b288db0b0a1394026823127fe12ac25391170192033c0b4870d0a822474a6980230b0625f4a62854f0a2e55bc0c58253058a16f42f681db036e47ac2c98943081a14fa2c9c4b509820f1a29fcffd027a40da206c4290866164c09e903a836f06dc84f840d212a4264831853f20f51036214840d0ff21ecc41a9068836f428c819909d212e41f48328427036e3592164d0ad114640520edc1d703b5013611988db017a05341c282a5270a562445e85650b0a167c25584a7222e25f48c1851702d21c342a086f504a60b1416493330b060134ab7818b261d13a61198565029a161427484a70eaa460c0c488ca8b8302b412e44e984661594a3d87548627085c1899222846708cc02e82af00ba13a22b3c7490006522a274c2330e921bb408580ff078b1a0c81043898cce25ec18b42afa99220ea119c23300ba0abc1c488f9107a002c1e288eb100a22ca1c4c2af00ba219440880ff072613a2157c23300ba053415780ab0fde20fc3f687410ace098c3ec84c7126d0abe119805d029a0abc3f7883f0fda1d042b3839301fe098c0a983890fb10abe14882ae8b1f040441d42af872e01740a682af0b1e23f42b787410ace03fc13186d902a60e26263879f10460e222c7d4c10b1e09ec483458fad4205ea157c397046601740cf88f9107a03fc0a9879b1a66193439f805d107a0a3413d88590e96544c2d288eb064e0aba119c00b00ba08cc40885c129d60f142c7852b0506209a295c66d074e20eca10852b2c26237a2e0c05d0b824c4c46f852b1075170641f827b0b1d08cea798393108602b43cd85c10f7a1f34466885f0fde0a7c494956b0e7a08cc2cd47cd88e202f405687cd01fe) (q (ReplayFast.packedGroup 6 0x3fc1a0801f057a32b41b182fb069a261c55e828b055d063e0c78a42836f09bc65788c502320ad20a0c26f0f3e1f2c0a08245100a091416b86e50dda02ec65441418562042c13788d902e21e7c3ca814106823fec480834d13e5050615888d923ae09e43cf87950f364494163814106824e0c5d2814b12020b2cb544141821609bc46c81410d0606da0a0d1212896389c05d947b0bbe18c40a042c7856223643d288810f3e1e548a6890119762b141d0960a84f357d413c82b10f3e1e5446c810b058e1a0c1a088bf1ff20d344808ac2858f0ac4085826f11b24ffcb508304856b05c4522427984f2091414f839305621e7c3e5826f065a201446c8381195109e6122829f0656459cab5826f0f36449465594e502e22902137c05d001615c4afb857101fe1ac4328818507425a84b05858d0e9a0244056807d1da63bbc11ecc5d2785069e6ac8155048905de14c81a707ae25e41378177047a0f64a79426f847a53cc1f08176847b08f412281a702ee0a0c46e8ba4847b0a0c19983ad034e204c5cf417782ee069c1418ba8834f0a3495781a7285205dc163817729e64ffc11e88ff056908f60bb8ca529961e743f18293108e2b142aa8244834f05dc5a08dad01a61ab4a1d91c682ef069c146817705062bd20bbc177034e08f41d9828d13fe0a6459e94c1166e27b44098391066105de0bb8283034e09ba0bbc177034e0e2c14682eb048a069c14c8b3d0d4205dc1c5829307de29a211ec177034e0a3459f41a7834e05dc13c8bf906ca29141418ba7047a0ec21b2c17704f205340d38bf9053232dc1418293174e2b0c1e7846484f309e412286af0ac21f8c3ce83650fc62644a7942798ac209e41d182a30a5a1f8c3ce91291a1a4f746fb912f014a03ec32586e505ca0d949cf849484f309e40d3829315190aee33786d084f309a429687e32252500c897426986960aea0d3c9ed07660cec0bb88ab195105de0bb92ae80a34ffc3358d9700a215942bd86e682ef05341d98279075e069c1a2826902ee0de21d7d4f30e820a641d983d727fe260c4bc8813075e0ccc89c824484f353cc2b2829911760b744a88ba504f22cf2206c80b25b225ac73942dd8cee0e9c16e92d886630cc4122440386721c24247944310d61484aaf43e9a042408c395901a855f45c417982af27fe070c65694fb1745031606283bb258a057c179811723ae09121f0c51b12350f66380891a8763091401782250fb64aba1c8c8df071a210c141802f0f364484892829905261f141c8913922a629a448281c116821f74adb89fe875f0e34421879d0fc60ecc1498299051a0a0c2af8847048a36341c8c571075e2dbc5468b0727fe15521b2d4cb2cda16340d3839127fe0d921c8d4cb1946373464d43798ab6326a1b2c299015a260a1aacbef2be2326a157d1711675054e1b28c75068a054c65d82932bee2b145fd8561051a2d040cb83a306aa03ec49e8245055e239401a96910dca192c052921486ab1fc4141864b23962ea20a9ccb106ca31d41bc838d06aa0e440a98ca510ca02ac5a0435587622fec1bc85950aca0e341a2879f0f3a1f2c3f183d906be552c3728755074e0d521d8c3790b2a15941c683a50eaa32ac372855b2a3a54121bcc10119550d96658859506ca2fec07f839306820de452381192c0a23146a8835f0f2632ec3e483819b4a02ea1bcc1710b290d962ca836502e2291a1b2ccb10b2a04641b28ac501220d1c03e89b30f221e4c892879d24e204740b083ab06b60914061884305460d246528ef3289a44ea1b2c1190aea165412b8ba9258a1ea43ce8365197602ec372896d19550d9612b8ba907760d3c91896a3168203ec1f04355851a2d02186c5310a71041e2bc8106860b02f40d38f7285ff02b40558b4285df03fc2c742cfa6ae519404841a78156069a137c28d15e909161678c2711a20bbc61e81ed187e05c451282ff16320c1461d96a1186a02f473b879b224a4e0c70b8b8101861a84b4486cf048a09ba182c2ff05222c6217fc2cf184e23441778c3d27fe219461d81c3050e2e02177d4c9186d0b3e1778c3d059e0abc1eb91eb2c5230da167c2991876234448282ce85df23441468b1927fe0a6461d42dda66a02d424842cf85062e02166c6c322150b1e14c8cb8858b23649ee8bf8857329146e68a40855f0eb41d98c3e851f0894354424f851e093c0c282a580ba0aba147d5f7030a093e358800a847f0e744e1422d844a0e8c0cb82ff04e2472a111c1132d6d06760ce856e830b06140bd41c986aa0722110c0ad01561fb20c2c1b1001608b446686d51a66002c02e8811053e0e4c07f859b0e7a0ee40c2890704420d943c08153294a029405588f90aa21fba110c00b00ba20440c295ed120d06162cd83b90e7a0cac14f839301fe002c11187ef073e08fc110824f02a61e6c3e887f304660612127c7ef014a02b4127891111f108fe1c9829f0e7a166c1dc82230fde0d9415c8781031a054ca5280a529aa23e2111c0ab044655a2116c05d001606c411687a30a4e1b942a6823f051e094c439428f8a4e15343d186e52d42094c295883c84a72c8416b423f801608b4293854d0f461b94b5081b110f623ac47a88af114203fc3cf8823228208cc487422d82ea002c11688f52d420fa4119890f096e22ba116c00b2d4208b441f87ed11421e6c3e8956b0466) (ReplayFast.packedGroup 6 0xbf6079945505e50bee0b180bf0a2e100214ec06b28cd09e6112839f07860e1203fc07f0139083e040871523be143c235894a840313543524095841e0a72025c04b04f202949cf8443012a080485080e90609012e9cf84430bd2144cb18804b04f34e7c2f485130886596a025c04b0bd20bec204420f84f2083a17dc0750096025c01080311ad64e7c2218095040217a4289848b05f609e417e820e860b00c40258d6b273e110c04a82010bd2144c03a81b51d8e025c010840909160bf417d829c85fb03d425142fb8ef6065c08542f581562d32175c59d07310b1e05f84a50d9d0b1630382bd8732108a15ccee901c23b52157c293055d0ad615a8a6b051a2aaa15ac28905262ca2159c0610c750abe14b827f17310a9620d9470853b238c10741cd839a117c04e401d89460e6400e428b8aa61a949a44277868e09da13cc13d027e3baa13bc345156509d6108863684e3159402e42338bc247d2000c4c5102e206400082b2844306c407f8221017a0174ada418d85121fba0b3c167018e05d20b3d6a1036203fc02e810b00060f12063c0c70cda192c0d8839f02ce01f4b05875b046654f43db4167836203fc0c688f70f3e1e540b340c7836203fc0c688f70f3e1e54063816782ce052a0c6c54d0ac2157c29388f882cf0d040d840c7ac3601fc03e807902ba05341cf823107820ba40d8839301fe01740b3875b0abe22843cf87cb1046031c1138233057a0afc150818d049a02e4022804104e239fc0748ffc84e30e4c07f88d508765adc3c58d6484671bbc3b740c78f822b9c12540a7844a19a405380c704e106c60bd805d036221cc15288110742002c35881852c161f5c6998233101e20dc3838275051220fa13ac7a305de042c28c947b2546404a137c6eb0dda3042122c923081107ce3338317093e53a20ddd355120602da0dbcf2b01d2431a0d3cf8b01ce42a20bfc347116905de4ec816f81c2039c7ad4083810602720b1c45d03e602720adc923080d02fe22d80bf013902a636d80a882ab0fcc04e414189e214a427740c586a6085a04ec177018a05540bb80c518d602740a08be0813b05dc06288410aca027463a897d0de61ba41d283d1079a0f4c8c18b8f048a28d44618c6d0ab231c413e86a7164d05060bb80c5013a31d4402870f048a475c636409d818a05dc04e8c7302c631b463586eb2a510276062817702c631b4635809d048a0504593839723d625220a0c0c502ee050451a816f171e1664420809d048a0ee42b2816318da15cc2bf8c6b0ab614345f0815b0b4105be062817710824ffc638816318da02741228c6b0d0e1e6204ec741018a05dc635816318da050451a814d10821c3c5f0809d164e4ffc89c916d18e102760628177028228d4635884102c631b43878be10e820e94ac482a302020f2c2bf855b046251b43cd879f10521e542e8957f02262aa40b7834b1b8e0274323822e82c705dc06284e5028231ac080816317c225940858393100a1bbc49b83410f361e7c67296b70a52133455191210f96208c3bf807900fa047c1af87630ec20afc9598587201e1e3c2fb85d50d7221520b1c0c502ee050451a8163108231ac080897d0dca05fc122818f8772100a0bfc565074a460c3a083cb02565624320854f0e3a12e49c89353069602448b24163818a05dc0aacc73018a05dca648c6a8283369c062c26f02e205540a080c511b2529419b835510ca2ce4af88b0682ab050406282c5018a57ccaf88ca882830504062826f02aa07b40b18cab020236bca528b4110ca32920b1cd5904f105560a080c502aa4f7407d839d04de058c12282a306920f8ca4e8d0b1b9a32aa0b1cd59076e03140aa8d0d014a4f7407d839d04de373408b83391956342ca0487031936058c8ea87ab0f2a1f4c17e829d293a0d3c19a8aba82c7158c2ba82f30be206ea0aac0c504de32a4a8281011b5e22e41ad94a5167e029465181631976342c24187030c1626ac657871102a9058e062950502021ccc122835b0aee058a0a0c0c502820ae20aac6631cc105060628a41020236bc4ff8865294a28fa062c26f028205540b88a1704de03140f6815502e2291c44d80bb0dca0e843cf877f10461e543cd9121148204042ad84df256614a4265957f13e6095c50693fd02fe582c122417f8e1250f419c87650e6e1a2c344817e82ab03141d0826f017607b40a0879b224244940c7815517f6385c9f88de32896007ca7280c302261c0c3428bf3048a09d48ca889f151a56bc048924910e1055613780c5031e07b43cf87950f3644843ce8257034e378c0aa87090489069e6558ac5020255fa0c7c26f018a07b43ce81b727fe09dc0c781a7072e32ac3ae82798e66091213bc0c504de07b40a0879d17f60bd45b741b784de03140f681410f3644940db8bfb27062dba0dbc26f018a07b43ce81a719720a1c5d4418f84de03140f6879d034e2d02062c1b704ee063c520879b224a031409b8ba084ef50c40c781410f3e1e543cd912517f2291465481012afe2b0c12b8ba72706031465d41b7831e05043ce8277036e532452081a717e106de0c781410f3a2fe40d38a44831f05c41374153832e21e20a0c1410f3e1f2c3ca826f2bea06dc05d86e502a60b5c1224153828209bc3cf87952bea06dc0f681530efe09e405d86e502e2063c1df83c10e7e0e4c3e5879b224a))))) (q (q (q (ReplayFast.packedGroup 6 0x3462bd8563071e56fc35092a510ee03441bf880b0d9e4b1c33387290589056628b8e64819f178412140a78d6206143db81670319024e07a953a811f05cc027c093009e0a4c144807d011e07fca648b3302020d1cabf8ce50f260e1c3ce94cd294a0ad2047c04f00fa0a5c149817b012600ec0a68023011e029c3e0913902b232542b28599074e033a0acd3ff17d60cfc1c98ce4814f00eca75808f009e0a5c149803b0046029c64a408f8076024c0a680231b9a1e94440808f02f244e2047c03b29d6024c1cd804f052e00ec2b7833f044636b2027c17b012600ec011804f011e056455a8dcd0f4a22040b781a70746155a0d3c225079605341c28179a8161f020b7c2a32a122a2a0acc5650b320e9c05380cf866a1d62053c0a70b31023e027817b012600ec01181ff14ce04040558daf0f3e1e540478ab5019e2a2c42e84b7029603cc215807e819f0f2c0a682a3074a098493682f9039656da047d4c90125013e0bd8093051a013c220842f14e9013e14c803b029a008c11280cf054607a489c84990b32013c0528ae904ee023c0ac40cf82f600ec14c80930046170ca75856f0ab60ceca848ae905e22b6c0ac40938076024ca758434809f0f2c1b78745009d024e049828905262caa049c0931559029e339829481270a34536843529d600ea027c0a70f8100ee01d8293125a299415793ff05062a2443a8410807700ec49682af14ca2ab49ff94c9156900ee4968a65055e4ffc13f8b9b073601f41a38ce50821008e011804f088200ec0da828f055e1a74699835702fe4e8caaa95e6809f24b414781c88077008c220828f004605e4157869d1a660b5a011c17906ae05fc027892d055e008c04994ed2a4a05bc079872300763f2407090a88127008c027892d02f2033c04981e5034e4a5401c84190871079628b8716819f008c0278a65125a05e40679575103a4d740d3824d0a2e10544bf80890051008e02782af125a05fc1ab8179036a008c426816f01e61c8c01d90a8834f05fc1ab80f30e4600ec0d3416f8af6145c0f84093a6860b84969404f82e6513caef822503fd00ee23e82930cb5009e3bb80cd0402236a011c17f01c2039c0bc82bb00463f1440e8f868047039c22a84510896013c0b78f811f063e24aba806326ba171c011803b1ef63d9c176885323021ecc1fb8103004d013e225845108aa038440e8039252a3efc7e08fc70126013c2f986c30b8e3ee40f291c9081d0aee0748f1e82f302440bf82bb0f8a01fc0da817906ae345caf38f1927623c541e6838b1e363c7478b859d06a30e6447442bb857605e649681c9044a577c0bc42bb857607fc15782252bbe05ca15dc2bb14ca53040b942bb82fe024415d83510cde23b40da856308be01fc78c845d1e2d117e25295b30d9511761d8838b1e3a46e478a42bb85764e8c301863506ae16aa0e9c0bd044a074a0dac35702fe06d20dbc1b708ba03a41d790dc88bb3cd41c58f3e88b716a4130444183fe2414532443f8af610e49569306887315ec37d9305240d1046208828305262a0213dc27b051a0a0c57c427b965609ec5c942af92e20aba21bc19d053224fa0ffc1ff05260a5c1448b3083ff07fc148829914cd07fe0ff8ab2886b10d414c829315a910d664382971559100e9108402856718041594433861a362a1f9d1e110360fca218c7ed08622d3414c85ef120a0f1a218cb43085f0ecc4e44429868e18dc1c080831e39109e23b968310ad0ee671d92031cf61f3a197d57311dd0b8628b841526550b5ea9284ab0896354a0c4d1df0ebe062214fc2e12b0651620d6c32f14720b5c529829f14aa109c0d68a012bee28641a781970c8a1f9c364866f0bfd0b5e14f8a55065e28e421395f714320d3cab68428853f22c41978a39035a28049ff8865038610a452941ad84f60cbc51c84271162283c1e1842f14aa15941d081ed0176389cb058a570dca192c2ef82571452009437e8a1907720a7c16b81ad031110be1978a39084e283c3a48257072a529a216c34b29190cbe4588299051a0a0c5298a01141e0cbc4828a568857145c6ba442793ea109c1498a38884f27d42138289140110a61438a0e884f27d421389f504fe0e3c5074427852e294a197c8b1065e4ffc215432f94aa0ecc214842d149229541d98427145210bc440912f1bee1b943258813064e0cbc6d489f4885f1fa43d287971a1a0c9c19780a50c8a27d2216c42b085a19bc52a80a505060a4c6868a0f13ea1e941128881128e0e54897442d89b622c2215c29914a510a64f38a18884f2954134829313e910963069684883726c43b642af88360abc32b441b855e2aca208cb9304fe2ab2207c4250c410fde21283f68807109420843f3884a131204ec43f01390fbe220809c87cf187404e43e3886e02721f0c4b501390f66260809c87af10d404e43cd8866027203dc07b01390f16218809c876b10bc04e43b1885a02721d7c42b01390e46214809c8717109c04e4389887202721c0c61f01390de630c809c85eb02b417a4001885a0002090c3cb02410d96323805c86c70f2c4bb4153869e054a1afc581071101361ce804c86ab4ec44b3433586d20f9a199c6c5097d0cc6b4b83b484e309c4378426192fa017202fc6e900b9016602c805f0f7e218413085fb0d190cb61a6858a8657127c433430581fe045c0d785212d5d) (ReplayFast.packedGroup 6 0x27604e84b51e4a0e2c79844b7a176400c26c90e2896b02741da83d7217508e61268238896702ac598423b85f212c411d826289630b140a89150893743cc7a483d7219d038e24d8fa101c63cfa24dc0e901ce3b3a24cc0bd0132447a248c491218242ec1d890ca8923124486b839121dd12461c583cd21c1027eb1692488007027c001415982b2000a0c0c181000509de13b8002891f2534001448ba65a000a241d1870005002e0058002886710cc00143b98772000a068c0d1000510ae215800285af0b5c001443f887e000a21cc43900050b861708002865f0cbc0014027804e000a064c0c900050bae1758002881b1034001405180a2000a240d203000511f6a11800288f34cac00142fb85f6000a186c30d000511ce9038002819b033400144659016000a0b2c165000507ae0f5800286130c24001445f8a5e000a22ec4e10005070e0e180028883257400144378fd6000a217c991000510a63ef8002883714d4001441391b6000a208d13b00050fe634d800287ef342c00143e7a54a000a1f2c98700050f3e48c8002817702ec00143b79ce6000a1d7cd5300050e8e6bf800286a3399400143479cc2000a1a1ce2700050cfe9ff80028677496c0014335911a000a0f6c1ed00050be62bc800285e3145c00142ef8af6000a176c57d000505c60b8800285d3167c00142e58b3a000a166c56500050b162b1800283b3000c3c3863d0bd506160c281d921ed0aee00192d7007221448d442b78006158c338893a852b105422b428fa352000a0fcc63700aa18c2058c39d05c9004e05881f9002509ee3158696849f119c2c081f2845b3d4c87c83b521d101b66bc806d095505d6a0695ff0da1000e127800302e9037606e80e91f65027e04f80970f9d06062b2859e81d7229c2b2817301d60d0c64540eb914e05cc07593ff190e0e9c2b28865001631dc64184bb0e0e0a1c87f8b931182465a075c181190e53ac07541818d620534017827b18ee06041e7822501a636b4089855f035e11fc5f28c89074a4e14ac4822d06ae02442148aac84f7229c45d818081d7053445393ff1a663224645802f01d6158c33793351cc203349cf8045225a560cafb8be50746498432440eb98ee0f844c4807f17260ef4453803b04f64ffc6448d0d2bee1e6c3d08be522421e2413480eb29ee30aa13bc4d31b1509b61418299179d08f60a8823b829e008211cc23908e60ad2110c63700aa4582083c201020d05ee92f929a82cf0f4c02f40c7876e3412053c13b1eed017608b95fa8017145c95240038016000c02e82ef0acd000e0bd8003014e059c3f740a782f65a840638220800705ec11880032d420882001c17b00ba20441a080a7069a000a11bc4d907dd07fe117932125e506f62f78628836b082c136414387b20b1202ac055052a42ac2ee8055052a1764b5585db2192175c87c862b036a25340de9073028618ac2ec85d70bba0a5402a81b50bb625340de932d1b52250410f82870aaa0a645b6414382861d420ded32d10f21b2487c96ab093506d6315800a828711e411d82b4820f050c864407b88ee4792030c0611a9d01561048213052a17742ed85d70c5a075c83981ff036a01ec11e85cf0f6247a40838f23210642e402a927f051d01ee0da807b052a084c2ed9243020e3c8c7fe813b206d06c63e381bc820f041c316807e820f06d403d85dd052a084c83985d70bb23cf479f8ee9046e0adc26c83f9020e06c20dac2130bb618b40da409da1823ce41d790d680f702742ee829520e6075c10985db03fe18b42eb823d0b9e1ec48f4807b0a3508f616690c480f713941048213052a176c316807b1e5e3c34030828e80f7139431682950426176c104807b051e437a0dbc4f90a39027614a83270c5a102c07d861700fe0274404814a820f041c2eb85d92659041e31682130bb6041c2ce81b4820f18b40db8209047a1adc083423d836e08f423892a504260a542ee85d70bb218ac6b49243042602f417684370bfe403479f813b2089041e01788e90946140c1a88505020d08f610982950bae1764315862d069e09dc4ef8471047a01fc79e8f3f1dd2067432781c884ef11c42ed85d7017a01fcb2841b7852a18b423882130bae0b3423c82bb017a075c3168295042608242ee9073046235943d887bb07ca175c3e08471059a11e415d8e910bb2176c0db862b0b4e317417682e92bc608f413c82770ade05c432795550d7e2dea176c5ff27dd0ba603f8f2f1e1a49ac174835284ef09dc15b83af1dd10b3686d83af1e790aee76583af1f2d0a5614a862b0c5a0aec162c3e1078d0aee2eb85db0c56253400542b588622ca2157c70711c10a5631683d8851f104c3008f0d075e420a144c4a5017d09fe2ad8c7684ef400415b90dc8457020c1f38f3a84471b94130420184020e2c1da8f2c84033cdc1eb90be83ff41ccb4d80371e4507c62fe810b127e3fe20f2c34b0d05072e20d876a839303fc0808c0e837b43c486d9699208506d686890f507ae3d320d1c3a30345052603f814880071a0c177810b00063fe20a1cf43075e437a019c0330285069eb318d96831b08941d193850965061636082cc819315f43a18563029a119c2a580c11a6e13d4252860b0dba1c942b18215019206f428d83fb26464cd40048663016d05e627a937082df0a8c40681c10456573404393032255)) (q (ReplayFast.packedGroup 6 0x119c162805d01ea4bac22180330a6d03d61a881d71256012c16291a70ace4a54aa7407587ba233a02ec3510096075caa48033019a152422489b480af127c1fd802e8097075c02e807505de0b1404682e903ae017403a804b25d6185407a8d7908ce0b142218131273a1592025c1d700ba0b1403a861501ea469c0cc848f0c9637e4233814100ae4e74703844b009621c20ccd2950399050624786750b4e0b148d38141002e002405b414183ae123c3258df9058a469c02e861501ea01d42339295026212b4066413183de06e40fe81b281eb0d449c484450bae123a059c0f501ee0c7a025c05d0096159a02ec41122d6104a00fcc170232007c5f583452d1a1eac3d68795111605240598c2500460a642b7401f982e04640ae80b92ad630940988381077e007c3d58d5d0d0a1e548bc84c70d9a1b3c4d981410c96175c54c840b004a1894317849f00fe01745ef80cd0a26586cac640b98216072434190210ade0a1c5bd80b917be06640b883948333303c358810b039204dc612876705960efc60b815702ca186c03e80910c6e3bb205ccb7b02e20e546ac813718490276376809d069a0a5c0ab409d8dde02740b88a54813b0c14389409789fe04ca00ec09702e2007405e8c5d2b3a02e492695550afa0e7c0e18225008a25844d493c7013a0fac12085b7053606642ef82790f7235046f0813b07d109e61bf8225073e0a2413c419986fe0f0c24f819905130c1caf193aa848300741fa409d86660a2200ec171080e007404e8063105e415c3558582813b00742528407091a02fc30186c5064207e2037c459013900762038467058a05c41778413107203441bf806f246a002412085d70e52128c00e830c84830b14203848d082605c41778467107203441bf806f105e48d4004877b039a00742a38171084e3f9c6a0401d85d6128c00e80bb0e4d01be1e1806f048246ac2c1440788ce05c4177848f08ca01142c2883902e2119424780450b0a415c03580630f82101c92f8d3f1bbe04ec6e0440788ca123c0228585019a101c2c386dd07ee13ec19086d0880f0114186851b09ea4e34368840707ee48b22c3c0cd02e2119424780450b0a55f4162800b09ad16161bf87c10eee09e407b80cc8b070f0c0b8839f016a476c3318dff0eed0c8617783f5058a0e8c233844f0892120496a84a70c96175c99d83210d8a180c012874523be0cac2a580bb07ee1b8433d827901110fd60b882ef017a003c62e95550afa0e7c14281c323b625842db85d707ea0ccc9e3867904f20fac88b95e3060e45fa2c0d3cd04990b5e003894e82130ebc16b952f2afa001c742810901290c0e178843285730e7c18140a7a07e039c05340dd81ba0ae22bfc34f0215099e0b884a111ce09949ac82672c1655f4177943f06de0b941789494836b084c0b881b489d3267c085825d09d106d62a9951f07861a840da457d817a0e3caaa457b9faa3f341c88fce8af307344a281628ae30a445954567891e39ec14745659c0e104413384128ac7088426293268ab3181c0fc40f181e2560c9068041051d155e0b881328aa70dcc4fb455185062f422a7c0ab015a2d2a2a6c4d10a351526269851a89b70bbc2a542ed81ce3eaa011c4db0d3a0bb43c3956b0045136e34e9564898734cc0b941f1928207c21c0ca2127e2309200fc3bf0986007a161cc291892136c62341df8586042a053cf6d014e3b32041c08307023d120eec1dd03bd10fe04e897502c5103e0078423110a168cb3f81cd2b3a00e421f4193832646c4207453f81ae036c0728edc8a7743b487f83b51ead116e22d8482890b12141da83891cc5121669683b11a3d077e0ef8f0086030c04a128485001200143a34539876a077229bc747019914d601780cc8a63132408088b90ab62292297c46705de1a7c209425f84be0782295c10103590aee03492ad05760eda200c401045914a6949828e822f1b4c62b811714b1149e82383cd209d147648191d88a3305a420845178a9214dc8dc966523891306260903c853f573414f4031873e0894124803122e6192c1e1913d2ad9144e17784a6890b121499944258a26492c1e284ff2d0a10944a285a3076e101c0048e84880310041c583cd21cd08b6864822d21ed144e8e68323017d1436b50852701791416187872289c31a8400341cb85da072a1e2c3c509c214141da8f50878b43dc86f83c51e8514161d884e08803432485f83b121a508b61c890de836301a44ad92ac82fb08b47a9817d07ae43e20bec17d036214142008347091e01141b091b922010d862478467058a4e741b045059d3e39342ed872888034354200894489e721242e94401880206c420f84f32d321dd48e2901702764132279d1c5220110060d88f291e9e176c20085db2cde0d1a0d8cf530712141428981b1128a05f428641b18712102c0be84f3036239f406641b18eea10042d181b08a270e24878450f89e60332286ce7d06c30d1c0668045080e169c2d183608a0b0e24862450388a2142a27cc03f275913c6034929309d313a4277cfb301b23daa274c0e701c23d62270d0e707123cda26dc3b3006913667ce8f9307163e62266c24f091d132e88190d1079a43d2088c2cd0221131630181f8898340e41c5904683ef01dc509838903ed0af603782bc82ff0c9c10b817e897f3a1481f44b9ac560f9a25ad2d70821) (q (ReplayFast.packedGroup 6 0x107c28d857885a7058c17d851a85931a642d182bd278257140038408853b0bbc3028607094e12ac91b8541000e0a7498a851b00dd02c600980b101bb1a642d786cf0d9a188c3da835f0a5d02c600982bd14ca0b2423381a707720b4c34980b1058a199c4919334816300541778467058a127c0f080cd23be1b8407880b102ae170c071801d01b90b4e1a882ef251a4b1c3678449065d0b2615e81ff817a4592074c2ef11ce175c0f0938725a9004e15e833f03fe0b2453282cd067e116c9e88051002614340858e210b863b0c0748f6a859307fc177833f0b5e168c34c81730d9e02ec1d083df0c0e1bf41b88757246d07fe177833f05a60b242d785a30b5a07fc0b982cd021e192c3a080bb07420f6c01291e30df90b2619f82cd05de116c1ac834301760e841ed864b0cb20b22169c33f059a0bbc349869904e20d641a180bb07420f6c32582c9867a00940c442bdaa4a024415e844b05de1beca8088f2857b549415e80372a4a11e215ed54901220b8434a42bb85e2546202ccedb1e1e01647a341ab808a06aa159caeb27e227e214dc37706de0f7a144c37506da0f7a13cc087010a008211bc07f07b20de40a582370e75093e2ba81190202156c276835b03de5adc39680fc82cb0efc0b242358e8a13540664061ab065a1a00dc01b00c1085e3008402840313fc01e41fd804a07ca0dbc2d304c106c668c8d21079a34aa0c9c741059a06c206fc38d01bd04362e48192819f213c067824c806f00dc87a82c905de0e8c2ff810c806f00f4223844d21ea434488181b703ae081c106909120ee1b0c07385f5234600dc7d482351fba11c4ace41b7a1ea01a494a810d81ce3ea201ec06d02f601b4048803d042606dc000890d059204340fe813d200a0e2c7ff41fda13e0e2c84d410d805e01a497f9293011a0bac479403d80da02440db802f080201a4045929b252600f426582e503fa3a2448681b1040e04320fec1b700da1004034929303fa0f340738f9483fb06dc036840100d24a4c17641f786720d1461741b7836e01b4950803f0122214404592d700ce07f410981f7040200fc92e808a83ef01b401f88510bca07dc2024201840241c480290891fa243ac10b90e6840308041d88fdb201e423c87e9073042f13cc71f4201a21e3f7c84990792036174c300931883fb01b401f808b00ce02440db8453042d07de25a806c836f01b48d7803f10a212d2036c041005e01b430b83c5036e3d0c69f83cd1e5a07dc172851b2666256c363814283ef34fc30b81fd078906de30b802f07c60e248648e89036e07da0fec02f036f143c28d406d800201fc7a18f51036e181c03681fc836f010428d807f1ea206dc7a1804104023cdc69f802f05d62482100c40b03fb471410041b780fe3d440208d3f1e8600bc0db82010bb608ca0dbc04100fe3d440fc8d3f005e07f40db823880db18243038605002a3c4c79b853b05ee139c03641fd858a181c0fe81b7057a4a3211cc607058a123c23386c5049e1a7a119c413019a13142a6884483fb156416286c5271a4b620fbc77503ed010603f8f4c8003411c02080012072083c82540418082000481c81fd209e0e241d88efb207a13e482541fd8082000411990388083000481c804103fa176c11c903d076a412c8fa8efa847307f402080012072377c6f08607209620cc11c86c506c108e60fe8607000240e40208de11bbe412c0db8833058a0c0436641fd8082000481c904f07120ec477d9309207901060009039041e0d42000c04104720b1400083f11bbe0f5c2608efb0c0e0aec26681f8808307f411c800108aa0d42015c0410d1d0006015800084830fc4147402b8d86413a000c527209e08e423880011df600ac1f9400184720d4411c8471209e149c2258001207908e611c904a846708e417782e91c1e176c1198334847308e41208efb07120f5c82791c52071090611c824100d24a4c0738f78848340f426083b11c1e413a11cc20f207207f422a844b209e40f4361800108ea3de4070959d1f6908ce024871a841f114482381fd81d23bea0b0d3e102c107ee5b3828d192d07be49c863e83430f2c0d091dc83731b5c19d41b389420caa0ccc1b91f2e3e6c1e68f8e828306640a08091081606cc28d849103bb084423c806325260f9cb1586c5036a08e20dccf9f07223e420d9c1990a1605020ccc14108160bbc37d806325ae00fc2944141881605040cc82c505de4b1c23386c5092e4e3424741998332102c0834199a38a05020a8c0f301760bca0a0c40b0a36058a036c2b324d5012e1d989348027012c00981fb0c12075c8b586a11af2074400284391ad1012e009804b03f618240eb806d0d9a175c0a09387075e034c019965a8283175c03684ab0a2616241c785a52b1904c617c820e81eb03ccb5082f281bf0e6c64a40d781ae14fc7af80df1da101762f088c6802b0b141a88015029a05440a78df90c964b642478045004224ac2088033803a05ca00ac1d706a2012c019841301ea04c499d805d04664e7c45b81dd0a720ec400a8f0482630d440eb80f50a3600cc208804b08ce0bbc16292d9091e011440e801d271a4e7c45b848512a61c340b940f5806610441a8804b058a075c07a92d9091e207422789b481eb0d4401984130096075c99d805d08a226d202ec411058a469c40e80be80670d440eb892b0096) (ReplayFast.packedGroup 6 0x1fc02082ff00363b12025c2ef00260d0c3258025000e0e84b0586590302146c33280bb0ada0cfc3a082cd0d9e256c42286a1017e1bcc0c483db059d010603f8f2f01ce3b22009c173007a05a4479820512410016009800500b6077c02582e50082119c17784810c9607f2020c041000a041c025899f00c623ca0a0c1bd0079018e17280130082016c0ef820f000e018c04681b502e600a425082da80970104002805b000e0d440ee806e80270bbc020800500b6083c003851b028206041a8806f02f6084c108899f096e11e426c801302aa06d402540418082146c1a880410a36016c47481df087a103c6b4404183a607cc4cf804083e700f427f8fa901ce43d20e9c2ef000a016c210808d04710016177805b03be47148dc938d058a00140e982010846119c96c81a703e508ce28c817284030bbc02d91c52372074c0ef820f093e0e8c0d3823280b70b4c02d840105d6080416b42eb85a6016c26542db85de127ca7488448097153c17a804b039d0b5e169805b080201a495686ce80b70bbc2858851007e016a169c3c500830104191803c822f139408b416f869605ba0f8c35303e10a7e153829e804f009c20840a9879202a2164c9bb087d06361e8818c821f0b3408741ed83da05ca0c9c44b03250b060038434854b0bc415242bd83564ba2157c00724550a761788912852f0b344af429585e20a520f3c2c503cd0a16b09800684c70b6c003426185e2346a129c2f1232109360038aea848b001c3194243800e2ba211dc007156508de0038a72846b001c56a4227829e08d20e1c8650385088e166890a842f001c31b420f8c56001a0efc625000d045608a800683a719bcb10800681531b5c05441c9a3ca041a0d2c10129590556ab584c2813b027415895f703921a0c08586ef2be21e7c411839303de0bcc0d28155078d06961c981ef05e657c43cf877f0f2a1e844038341046e0bc4808409d856257dc0e486830216330c67383410abe0a5c56b809d04a63fe41a68c50813b0ac40e48cc30976042c1a082b1013a3fca0aac43b20220bc40aa41178002045c0d2811b023211fc51841c5803a074a0dec06502e2570a0d5c62f000d06a60b9814d0e82098423e8be306ce0dac1d380ff165202f40e783370f3e1e541a0814b00ee579c0ef8f7282fb0a1c5c84175874a1d0421695888243369c51b8175074a1d0413084830dca1bd463b8101031e30a4ac482a3069619040e2867d04e2089c0e383ed024105d6003833f04c2116c0ba86f30dea189429286ce82eb06f42f78b90821334d426f82230add00863e180210e1a0dcca2340e18826119c16282ef01c2182c321832a80af34fc02b80e9021202fc1fd816305de0b140be849f02ea03342da92d501c248240ab82fc82fb04240b180bf00ae03a4209846705de12a400a86ab0c16183c4258ef1041e3cdc7898f5702ae0bdc10b417580ae03a408480bf07f6058c23382ef09520b14434832b046a477c742815702a102be1ce80ae82af121c107410980ae03a4209846705de12a4162860306a2113c240828f0c964b542eb80250656042469b80328213119c17784a9003a104c2c4808881d3146c1a840579e8603a402b8109004a347432583b1091e145c69541098a6a015e23382ef09520b14178957b08be0ff468d935f0c0a01ac02b823a81d303a41a8800509a20bc421b80dd271a0f1206ec2f101ba104a074c4d109a6104c07482f10212037605f860301b9042626984d101d20bc42a182c508ce151417784a9035617c411983c481d3104c23382ef09520b140b1806f0c06176c0d581e125aa125a070d3230dba119c17784a908260d449fb8137019255f206ec467090202fc1af81f881af0edc208860d08ce0b1424b85f10c96231c24f802509a2098a068c119000102c60998001023206b204fc72321fe03840738fe1003a3ec2041c007048609144278005137101b615784ce80b30bbc18486fb0886123a021c0ad02023e942ff900e8077552434a4007800e00eca6080d102e500ee003803b071e53ac0b9403b800e1a84367803b000e1a841738043095611240364043808616240034043800e010c2d2803b247a034c2be91648087001c35086cd00760374074403b8076001c35084b9075e4ba406980330d9a175c31a844d2cb500ee1778181000e00ec0b9838f01b900ee2d685a30b5e0bbc0c080070d4205c4a6094eb01a61a0405e84ab278211b430a86070c2202440be80f301ae020c03f870700b1004e9238682800f001c0b8803a800f0bbc0588007058a119c337933525b220e4368869924f6113c1a8400781620af4003869d02e60a14009809f011204240ab91650afa010c21c4157813e0af40588173000e1a74044824d0afa2482084c7c1094a1274224851b05ca51a204fc0b10da219a400382bd013e02fc0c8840909c235a204fc007094a0af44904013800e0af40098163039a1b4425281911ad1004e00982bd01620a740b9839f000e1a74044809f02120b5c23c4109894a58c204fc355013e18d4037849b0bba277c6bc824b1e0617fcb1d8156800f05cc16480b1057a1b3c1428007089212ac00e9164800f1b34058839f0d9e0bbc17484b9075e0c842998419000e476c084824907b605d416081a885930a7405886cf0d9a19a431a406da48601b214ec2bd0b461a64164829d05a6)))) (q (q (ReplayFast.packedGroup 6 0xc185402391ca00d4b4887e30dca192c052879d12ae5a92010c2f1025a1072007c2ef08ce0b143a08953000e0d44a5780970951001e0ac803c800b0bbc23382c512a61ddc1bf80cd273a134420986a50be20ffc05a86a301b9000e06a800f000a0294001817302d223ca002c0230082000c007817302d635bc00281ab000e011c0398021017a317413d8135050a1b3c9a98247122a2112010c2ef000600140d58023008e0104007817302d605a46b78021000e0b1413181bb0096123c94688630d26199c9a98081118e24541d4834b11f5012e001800f0465011e00281910509008e011828f05de003c01180050746000c0b9816908861042011c0210082000c00281ab000e008c28e80ef23b21dcc08580470696086c18c805c80470084002804b004649441424023800a0084025962d0082008c951868305e606ac003827b127a1b3c041805a8097010400180050356012c7c680511f563ebc3958fb080a300140118504809700140d58fab0e623eba020c003001e05cc0b482e10009003e0028285001e0bc400584150095003e002828503561b3c0b880210006001c2ab8477069a1cccb0d960b267e1a0c132842706d20c64038860f01da0c5c007805c8043000c002833f00a210ac42580bd11e500463a08890801f00140d585c107d1000e01080110012005c0018005050a192c01281ab124e1b3c02082e5001e0af434c805300c601ac03680750e6605ca03ac2ef000a008c1b1931b03b606ca036c0050356001c2dc96432b0901ae0318005050a00840d586cf0d32014c15e8007064e0d3c1a580a080c70014142802103561b3c34c8053057a004400480170c960094493800f0046001c085868300c64fdc42285bf0bc608bc035854301ee01b4ac280b306c64e4a036c07502e60ea4943835280d70bbc002828503561b3c010810b00063174325802500820b9407c837d0a9612844794063a5ee0ab2029c45b067a042c26a92fc8043018c0298003000a001c05e806b010e0214036834d004101b6002800300c602f4003806b010a021c0368021804205ca036c0530006018c05e8007000a01ac13c806d0082140c142864b004a06ac367960b0e660e84133406d800e4c6c0b9834d0aa6511a035c00303fe018e1778053000a0a14325802503561b3c02082e5001e001cb0d817326360f2c250806300d616ec2a59323063e0c94103916480d7000c002828503560644ace82c680a70354001800503561b3c0038053067e09ec041806b00da0314050c00f05e600140118003050a192c000811b0586028400280230662204c61840c5800a06ac003817f032e2502050c00f05e6000c00280230002046c142864b02720b0a036c00f067e0bcc0018005050a192c011809f00da04e40f1405385de03540018005050a192c01281ab124e1b3c02082e5001e008c003805305e61ed4b33922511ce4944ac285e109ae0c9c035821900ee021c225827908de11cc2a580c30e1a05844fd85c5013d01ae00281ab00d5014e06a8003000a06ac36782850cca020c029806ba31e4d5c05f4053800600140d586cf01aa0a1433280830046003c391800703ae1ac4029836708fa01ac07983d502da02f4050835305aa0ac422d81b70bda18347db8f69021a0b7a050c00300a6001401180d500d60f5405e81ab000e087448b8085004101ae002828503561b3c00383db04ca1a6422d405385de001414286650e82192c012804105ca001c029934302e6143405d83a11ad20f7c13c832d069e02849fa4053800600140d586cf01aa0a1433280830e82192c012892700820b940078007264212841638063010e0e148db83a507420312001c2ef01b2033c205800f01ea001c0df8471000a0a1432580250356249c367804105ca1ac437d8081000611440ab800105be014c273806a800700140d58007017e000c13c40d9800e06fc00281ab0d9e089c42240cf819e00140d586cf094a0104225892081ab0af400240cf800a06ac1428007037e192c01289270d9e0104172808121da0bbc00281ab21ce001c0df82850c960094367804105ca119c42291df0e5643aa040c2ef0c16119c195406b902e43fa031c2ef06fa1bfa02ec0050356001c7d88fab0e5e1cac7c681e51f5d016e00280231f623e547d281e30ffa01b2020c2ef000a010417481ab050a1b3c025805d006e0732025c0050356115c4bf91b280830bbc0208181000a0e8c0d58007050a1b3c473961b02e64c6ca1f84a50ad6033c0b1404185de169c00283a303561b3c3508083039a00dc22b400f800a1054181400585de001c0098005001e0b141d181bf0082012cb0d960b069a0f0439981a706d20dbc341808100b609cc32e81c709ea097a02dc2c50a0213dc18e84690e69012e17780130082003c1d18171007a13fc920815b03910106177800f0a360e8a007c013000e010405e961b02e23174007812f007901060098171000e23cc8b281b525ae1384367401b833203642bd400585de004cb508005067e0bfc02581df08b6042c1a1864b004a001c1d0960b0302146c166850d0e8205c400d8097073235a410984e909e205dc1f0813d1ee9006e17780130686192c01280bb059a1964025811523be11bc0c0851b09a20e840ef81110d8a139400396a10a1a0cfc0b8800503ae145425581b500d6035412a85a50412) (ReplayFast.packedGroup 6 0xf6401782c5081a01fc0cc81bd1f3e1a8c79d403182ba006c007801f058a00bc179840d22e2192c6818134805f0d44007802f058a00141db804503ee05b40d84005800a0cba007c02f08ce0b141a8803d01d2003c27b812d0119007e00d801502ba0294055801f07b2036c036823727da54c4067807301ae0b2c197401f803e006c052828f015601b403f844100e202ec1a8924f1e85007e00d80a5051e0fc41bc801f00fe0fba00fc0a5051e02ac400880307ca10bc5b480bb22ca493c1a8401b817a050c6d3801b003e0bd405680ab1ab201ac58d828715ee0b2c7108217012208aa00fc1431f49006e05e814300360de425e806a8037075c87b400b8006002c00d801f1b4d00b60f282991339007e05e82cd068602ec1f385df021a05f42259164803705740058da70686192c21580bb056e119c0f682cd003610441db88c7004a055200dc0bb0686007414783fd034e119c16681550139002e6d3800b00360d1c147816d0826110c1a8401b801605740ac82f3084e0342005c00b015a006c09b83f700d21c0c17981fb006200b4681401b801602b405e80f900b206047d6400b80d601640058cd9245e2d32005c06b026e007c917895880070574005801b009a369c1cf800301165324afb809700b202c41fb806905e62eac5fe8119258a00043d48133062a0c3c6e8405982ca0162058c0032ca6022a04bc01b0006022c09b956310fd022e00d800302ba007c09b808b19b201668b882f2803f01ac5d983bb29f633641fb80690e060bcc4d58cc28007006c0ae80ad0006007c01882f305e21054034805908f212ecaaa8f9c8063093c06e82871779007e001855f003605741e1808b05e604640d7801f006255b41a4834f0389022e3e283c3044a0e7c20a808b057609ac2e683110709022e112839f12c200740be8997020d01660b281348007006ca04847f0f361e7c89291210f2a022c09b809705e6096c02c8825000601d202cc13702ba04f402c80c70062030c3d382ba812f057408c969f023a26cc0f185550279022e892808b05e6093c96280d881174494178825b082a11e40618069025e0eec0af8113060501a6178841508f2475c4268432809b002c6d3839f003601348d780b3133e0772026c07f0286006c7a1839f02860574048899f0162025c034808b138e586c026920510f902c60da81de812f050c116404d82ba025c01e401b82ba0b3402681431b4e0d0c05d81c30cc20f9c45680b30122267ca8f80b12c3607dc00d87c50326107c8c7817b04e20964277810101fe2dca059c07f02863d0a058c15d00f600f2026c2cd256205740f683e705e201340e180b1016a03145e382870165031608080e300d60314a52926f2705038ea7d81f3175902d666f8bb729f60352058c24f016245c41438114816345c45df404d81d6093c0794033816a0ff4147401988ce0b140f3817902c1002e0198865058a057400a8351026e05cc00583f703ae00f4212928f03aa0a02005c3f70e06057400582f3049e15d408c80b100320004b0d830f062a085454881a315ad00ce0a981fd02ba05cc00a804d00660d3ca6495f71821016603a830502790136a648ad880670d440b985b7073e219414d83df051203341b880f1009a09bc34181ff033600cc14791f501c500ce0198489082201641b041ff82e6154c2db839f0d9209240198190809b065c02641fd82ba05cc00a886515da586c6338305184a065c12b834f0d921f9c2a9819124be4e3a0a9c15d02e6054c2db832710ca45c417983e502ca001c3c88149822605220a9c153002a21946ac84411512586c5c541538aee52ac3d4842f0aee52ac3d488210f3a53ec4328153117203720a9c865002a090c05281fd223201d414783f101ba20c40a941fd90ca15842ad80dc819334dc0a683510192079c3fa86dd241107ee08c857513560d6c07e41f983a606fc20941b188ce0b14178828f0d4602fc9ce807f036107de0e981bf09550116233848f25b21044a348045125608f20f9c4bb0085018695c804900c106ce0758b2a813b0adc3a080cd036614f420b84d7004e55f2001c0030139045e00181168213000c0844059800601620f2c00303f5078e00182b28173000c05c40df8006037a0efc00305710776001858083b3000c0fb41d78006158a0e9c0030ab1073617784b08393000c25941bf800613120dec00303f106ee17781d88287000c0a141b78006087a0dac00304e906ce001828a8357000c110419d800606720cfc003033d066600189628323000c1844189800609b2006c00300190606001846282ff0bbc16841278006049a0bec2ef25a905de177876882db000c8b4402d800600b20b1c2ef06f50586177832a82b70bbc2844157800649da0aac2ef23bd04f60018c648273000c64b4135800633f2097c00317a104560018ce8821b000c33e4107800619e207cc0030cfd03de0018c6281eb000c61740ef8006321a076c00316a5039e0018c4e81bb000c67340d980062eea06ac00319b9033e0018b58818b000c5e140b3800633ca050c00314c1020e0018a2e8103000c51d4075800615ba039c003164501c60018b6480db000c5b3406b80060f1a031c00319290176001847a80b70a444fe4053800605f41e3405180060a642a8404ba9de1c1cacc404787a61172020c2ef08ce2554386855c806b)) (q (ReplayFast.packedGroup 6 0x3dcc25d825c803303240b94001801a00042148223079e05cc02380c11a6e182c01981bb0c7a006494f403389161b5c08740298e46137487f40098e0e15cc89f80fd22f20d6ca2e4001800e0a6401180f3001a001c0008f430976002402b8c8118ee1c1c3878be31eae076c302812104890026003802301e600047a184bb1ade004c00682cd0816112430381571a4e002464085730e0e3d2c0ed871f0b6a056c13f8c7708c220b2000c013004603cc0068741059a001c000840b0892055c0b98d6f001258c406981690946131c01484bb19022e442b9804a805340fc926965e8013003424786772c6205cc06980348003000c03e800113e20024208841301a60aba004c007155612ec0218aac8003008c079807d00521c1c0098617001a001c02a8009089e00cc4908173004603cc00380d302d2000409f891f077a2e440f98b928067000c2088413091e19dc04480d300b50026011800d0e8205cc6b780090822038406680f102d2404c09d9048801301bc1f880130046253c1648009009200cc25f95ce8067008c0798007097603942988c7680532adc01180f3001a004c3138c8b0e1e2fb4241817d04e1008e00380230036008c0b981d3037e00a2011c2f1004600340b9803d006605ac0b4812b02460d4c1ab81670082083413c8045074a1f1405e82970132126414e93851055010601182f1007a05cc019816902560d5c0268d68806705cc01180410066013c17880a7009b1054164403380820bc40194041882a00f4193817305e2008c13b8077000e0a64143804f010e05dc0299557172500f60b980230f8a0bc400687410082023c026803d010a021c20a851104ee05dc01a83a70ffe0c4c17889bc807b00f4026c17305e205a4b188173024605a40b5808f0082008c3e282f1001a1d04166808704f2013404d84db0a0e235a026c0a3019600d2020c173009e05cc178804102d605a4094812b024658c4313805500461f14178800d0e821134108808704f201341d388f10ffe092c33080511056062c3a940518ffe0ca4114935e809b003417883cf004602f4022c0cb024d0106313817305e2008c006803d089a082c1088087079e09dc0bf817726360f2c18d959d10de00d201ec2f1012a00ce22f841500c100be05680ab0862073a00ac2990ae10036005800d000e013401e8045002a01440018c99147a05640798c8902d25654019802f032215a44648c30802b000c022803d009a28f40068001191201440ac80f302361c3c6188beb006600540208ab5044e0d2c0d04051809a322400381f318fd0116001803d009a28f402282f1082a11e40b48432808b01340068007008a089428f404581e601346448003009a28f40a6800d0e1e2fac0f48c310672252408d870b06b6069201ec003009a28f4006800700fe0f6400d803d1e86085c0de804525ba04a409592972c5a4a4c4e081f0809b001c23f94c918ee003401194c9009a532407995f717ca0b140cb826918560ce408d870b1aa221b407d86e5254e119c0b1402382b2008a026c0151559008e0118006808b06f430481ab042e00f47a1807b1a46019494b821107960c74949886e804707e400d400d800e0a440058b2b29922cca005c299000f001c006800b00460a340764023aaa61e944408d1100b9003600380ef2992018a005c00b000e0d1400680750d06042c0ce819f2bee001406e870f20220bc4079400d8016001c00682c12aa604043d2957f11023444121400d868a001c00680032aa61e944408d11014205343ce87e30a5a04d4423818901ee06342aa400d81be03742b0826901ce0eb401195ee8017000c00380df0f261e543ce87e52a0a210c0d680ef01ba01ac0a68283052614b4afb80d9046a045403a818d0019001e0018007008a020407780470ab6040409c800b0f261e746ed91192a0a01ac03a835b229e1b944418015031e03cc11d805901e9002e022800701de0b34005879f1bb622e440f806a8017000c02280ef020255fc11d80070102011c09c855b104645e4026805101e601640ec80050296051c03b8113001501660cb814d074e0f2c151812b13d605d4a5b849280a31df44c080f48017000c00381970efe01140408047027203bc080855b05e20144372817501ea1c24005873880a30bc43bf882309be131ca6192cc809b000c41187cb008a03bc0808007046206dc03a814b028e0e4cb00870f100a1bbc21d807905420afc08f9381030d01160038345009a01d40228003033e01d41a282cd035a053402381151a5e14b41d98adb01aa1f843f2881307061484890879500d60294a198005229e19dc0f5870905e2125437e80e707fa04c2026c007009a25bc4e4829302260eac1d983ad00be014409e82d9049901360018345059a06b40b381151a5e0ecc06a881300d6056416e4007800e013403a83a5001a0d142ad810115b600d420d802c809b0d1414680ed008b1dc44e44007800603bc08081c911721e7c3ca957f0476208c2ad8081021213240798007064e07640db82510022361c24181c12b4d001e002800705e202f47d4403182de36b2017c351091e113c0c2401f826e01a200dc3d906f243da007c3a107bd002e30b957a800f05640a48006800b01fc0a5400380060574005817300360574007874307ee0d44074800509fa1042007c01b02ba007c007803106f2) (q (ReplayFast.packedGroup 5 0x51ec1a183a10c96177c0f082ab063e0c941a6806703a2225401280a911e50046008800507f2001c002809304a50046002800100420044341962d030606540928773011a1f5411f401188560012006c683274e0e840884009813e000c27184ea800b024400080050742582c0a040058006001c0d6800b001205ec0028327003606f40da962d05c653245104005801205ec0018007035a024403b800102023394002839b072e1e4c05c8a070f3a0d3c45c80a51381002e001800729920282004c00302f6001c0d6809100020ac41a081030dde1a0c8088ff9247a0d3480c8379100a020a003c1710003001c14c800100ee008c079800d001200441a080ff0e1e052c3c9879d066e06ca004c00b0002008c079800d0e820b3400383a5095e05cc0a68009002a004c00b82410a61005e595828f04fa214401f802717250056006802301e6002c004914f01d61b943c188b8802700e4acf802b016e005c23581cd0132058c99184d7070a055414f820d26010026006800902ce05ca004c0ab014a008c079800702e6004c5958b350012044c1438dad15e5004e018800a8023002c00880a5015600c45824011800600040088039142a002c03b802301e600345f285fd11721e7c3ca88230296051431f894102261b9498d914f246900460018a15029a002c0008013001a1d04066828f01e211442fe8f6c8017001c00880bd005e002c25d8fa48017002c63b8011056a0e5c005802301e600340f786e5035100460038299001a000403b802301e6001c07581010022005405684bb1bb61e7c3ca8823029618fc3988fa50bfe402200ac003004603cc00680eb0e1e1d0451b8be3029a011c00a8c808023008c079800d01d61c3c00080130e8211541e78173029a00446408be3002b5654614913900a50046000801308aa001c05684bb00323e92000c0070532000400880148033003407585ff0202401a00ac00d074e008c07980eb03de1b9423e400180220064000802301e600542ad8101099254143cd879f1052208ca6e83f1017e102c01685730cbd005600a8006802300340148865002100c66a2800c8023004c1cb838d07260e1c1ae835b003205cc01180f3001a1d040038b05166a50443bc888914ce1f4c2d98b17002200c41b29341264235a2014c38d0032008c0038033015a12ec01487510046001c01984bb1e8601f41c68393003205cc0a68001001a1d0401a8bed156e44e41a582a3032e0d94291821a806b008c0798033071a0d6c0069411110e1e746ed80ea80670e341c9835b0032008c079800d000e32045f1877902422aaa00cc173001a0064003804702ce00bc05e810b1f4a) (ReplayFast.packedGroup 4 0x400191648003000400e89210007002c00380050006021c8ec958304c1001e002800305e2002c000800d00220e74057834f06e20f7a001c003000e00140058085010e08f4000800d0176003c00483952042000c003852a80130e7405789e1069e26941b881cb0011003e000800700160034723801302160e7400794b50011004e005857f0001003e15182031b39002eaa48001001a00140039507001e0fdc0058da3001254ec17880370a21002e00180070002003405d81ad2a0e002c1ca801105ce005a007c0030002001c00681ad2a0e02ec005800f0076004c1738015072a005e0019021221e186c0824015aa0e003c003803b00264bb40068151000202ec1ce8da306761b7c0fa95750822045a009c00d02a2000400380bb0022368c1a881168023000c0008007035a003405d8010801f000c0009507000e06b400680bb000a0bc40078011872a0404808400f800a007caa480070002541c0068da32a760e74002800f007e07d415382a50e41003e00395492a760014aba82ba801b003c0088005001a34f436b963d05290046002842b001b000400781b9078200341ce889c801b51ec006400f800e00041fb801100120f0400986950076391c0a782a9069a0c740e387d5047e003c34140138002001c1fb801100120f040c193a70d06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34273 : (runProg 6 (evenMask 217) (s34273,get4 s34273 0) p34273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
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
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h24 h44 h60 h64 h72 h76 h78 h80 h103 h104 h106 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R Z7257 u104 104),(R u1 Z3 1)⟩,⟨Z1017,(R Z5215 u106 106),Z1017,Z1017⟩,⟨(R Z1759 u106 106),Z5620,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2591 49),Z6412,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3879,(R (R Z7587 u64 64) u128 128),(R u8 Z160 8)⟩,⟨(R u24 Z1208 24),(R Z5333 u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1949,Z5724,Z1949,Z1949⟩,⟨Z2785,(R Z6616 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4344 u106 106),(R Z7818 u44 44),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1385,Z5429,Z1385,Z1385⟩,⟨Z2225,Z5956,Z2225,Z2225⟩,⟨(R (R Z2998 u106 106) u124 124),Z6797,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4547,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),Z5522,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6118,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3337,Z6982,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R (R Z7291 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1042,Z5245,Z1042,Z1042⟩,⟨(R u103 Z1809 103),Z5648,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2651,Z6494,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z239 65),(R Z4226 u106 106),(R (R Z7705 u44 44) u104 104),(R u65 Z239 65)⟩,⟨(R u29 Z1260 29),Z5357,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2019 103),Z5757,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2823 103),Z6658,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z550,Z4380,Z550,Z550⟩,⟨Z1410,Z5449,Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R Z5998 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3047 u124 124),Z6839,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z926,Z4607,Z926,Z926⟩,⟨(R u93 Z1530 93),(R Z5544 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R Z7013 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R Z7371 u104 104),(R u65 Z66 65)⟩,⟨Z1131,(R Z5270 u106 106),Z1131,Z1131⟩,⟨(R Z1844 u44 44),Z5674,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2714 113),(R Z6540 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4258,(R (R Z7741 u44 44) u104 104),(R (R Z299 u72 72) u78 78)⟩,⟨Z1335,Z5378,Z1335,Z1335⟩,⟨(R u8 Z2049 8),(R Z5798 u106 106),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u24 Z2856 24),Z6713,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4443 u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5472,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2322 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6861 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z967,(R Z4670 u106 106),Z967,Z967⟩,⟨(R u93 Z1580 93),Z5572,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R (R Z6230 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3505,Z7119,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R (R Z7500 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1167,Z5308,Z1167,Z1167⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨Z2769,Z6578,Z2769,Z2769⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4314,(R Z7776 u44 44),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1356,Z5407,Z1356,Z1356⟩,⟨(R Z2160 u44 44),(R Z5843 u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2939 113),Z6748,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4494,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1476 29),Z5501,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6070 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3234 u64 64),(R (R Z6900 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u24 Z994 24),Z4715,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5598,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,(R (R Z7172 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3660,(R Z7266 u104 104),(R u65 Z21 65)⟩,⟨Z1024,Z5223,Z1024,Z1024⟩,⟨(R Z1763 u106 106),(R Z5632 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2605 113),(R Z6420 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3883,(R (R Z7604 u64 64) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5338,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1967,(R Z5736 u106 106),Z1967,Z1967⟩,⟨Z2802,(R (R (R Z6626 u64 64) u104 104) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4353,(R (R (R Z7832 u44 44) u64 64) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1393,Z5434,Z1393,Z1393⟩,⟨Z2235,Z5966,Z2235,Z2235⟩,⟨(R u60 Z3006 60),Z6807,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4563 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z5527,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6134,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3395,Z6986,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7323,(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z5251 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5654,Z1821,Z1821⟩,⟨Z2666,(R Z6504 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z4232,(R Z7710 u104 104),(R u14 (R u8 Z258 8) 14)⟩,⟨(R u93 Z1292 93),Z5363,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5772 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2831,(R (R Z6672 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z556,(R Z4395 u106 106),Z556,Z556⟩,⟨Z1414,Z5455,Z1414,Z1414⟩,⟨(R u45 Z2302 45),(R Z6004 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3051,Z6843,Z3051,Z3051⟩⟩,⟨⟨Z932,Z4619,Z932,Z932⟩,⟨(R Z1552 u78 78),Z5550,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2509 113),Z6184,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R (R (R Z7021 u44 44) u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R Z7381 u44 44),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),(R Z5278 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1852,Z5679,Z1852,Z1852⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z341 103),Z4274,(R (R (R Z7747 u64 64) u104 104) u128 128),(R u103 Z341 103)⟩,⟨Z1342,Z5384,Z1342,Z1342⟩,⟨(R u45 Z2084 45),Z5803,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6722,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4452,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1440,Z5477,Z1440,Z1440⟩,⟨(R u109 Z2326 109),Z6036,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,(R Z6866 u44 44),Z3158,Z3158⟩⟩,⟨⟨Z979,Z4680,Z979,Z979⟩,⟨(R u93 Z1590 93),Z5577,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z6244,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3564,Z7126,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R (R Z7521 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1194,Z5317,Z1194,Z1194⟩,⟨(R u109 Z1905 109),Z5708,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z6588,Z2773,Z2773⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4322,(R (R Z7790 u64 64) u128 128),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1360,Z5413,Z1360,Z1360⟩,⟨(R Z2210 u44 44),(R Z5849 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z2949 60),(R Z6756 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4510,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1485 93),Z5508,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6080,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R Z3259 u128 128),Z6907,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z998,Z4730,Z998,Z998⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5604,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6362,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,(R (R Z7187 u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R Z7275 u44 44),(R u65 Z25 65)⟩,⟨Z1031,Z5229,Z1031,Z1031⟩,⟨Z1789,(R Z5637 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6428,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4194,(R (R (R Z7617 u44 44) u64 64) u128 128),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5345 u106 106),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R Z1971 u104 104),Z5742,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2815,(R Z6638 u44 44),Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4362,(R (R Z7842 u64 64) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1400,Z5439,Z1400,Z1400⟩,⟨Z2239,Z5978,Z2239,Z2239⟩,⟨Z3037,Z6812,Z3037,Z3037⟩⟩,⟨⟨Z906,Z4576,Z906,Z906⟩,⟨(R u29 Z1505 29),Z5533,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6144 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3432,(R Z6993 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,(R Z7346 u44 44),(R u1 Z42 1)⟩,⟨Z1095,Z5256,Z1095,Z1095⟩,⟨Z1828,Z5661,Z1828,Z1828⟩,⟨(R Z2675 u124 124),Z6518,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u14 Z267 14),Z4239,(R (R Z7726 u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1307,Z5368,Z1307,Z1307⟩,⟨(R u103 Z2029 103),Z5778,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2840,(R (R Z6688 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z560 u76 76),Z4408,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1419 12),Z5460,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2314 109),Z6012,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3067 60),(R Z6849 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z941,(R Z4654 u106 106),Z941,Z941⟩,⟨(R u29 Z1556 29),Z5555,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R Z6204 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,(R (R Z7036 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R (R Z7391 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1146,(R Z5293 u106 106),Z1146,Z1146⟩,⟨Z1859,(R Z5691 u106 106),Z1859,Z1859⟩,⟨Z2749,Z6556,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z345 103),(R Z4287 u106 106),(R (R (R Z7753 u44 44) u64 64) u128 128),(R u103 Z345 103)⟩,⟨Z1347,Z5389,Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z5809,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6729,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4466,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1460 u76 76),(R Z5489 u106 106),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2331 45),Z6048,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3205 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z985,Z4691,Z985,Z985⟩,⟨(R u93 Z1594 93),Z5583,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),(R Z6262 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3572,(R (R Z7144 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R (R Z7538 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),Z5322,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨Z2777,(R (R Z6600 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z441 65),Z4328,(R (R Z7798 u44 44) u104 104),(R u65 Z441 65)⟩,⟨Z1374,Z5419,Z1374,Z1374⟩,⟨(R Z2214 u44 44),Z5858,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2965,Z6766,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z813 80),Z4520,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1489 93),Z5512,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6088,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,Z6915,Z3318,Z3318⟩⟩,⟨⟨(R u24 Z1002 24),Z5197,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1712,(R Z5610 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6380,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3635,Z7239,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3690,Z7280,(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),(R Z5240 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z1798 103),Z5642,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2645 60),Z6436,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4208,Z7693,(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5350,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1975,Z5752,Z1975,Z1975⟩,⟨(R u103 Z2819 103),(R (R (R Z6651 u44 44) u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z519 12),Z4368,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1406,Z5444,Z1406,Z1406⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5990,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3043,(R Z6831 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z921,(R Z4595 u106 106),Z921,Z921⟩,⟨(R u29 Z1509 29),Z5538,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6154,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3439,(R Z7002 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R (R Z7361 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u24 Z1111 24),(R Z5261 u106 106),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨(R Z2680 u124 124),(R (R Z6532 u64 64) u128 128),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4248,(R Z7733 u104 104),(R (R Z295 u72 72) u78 78)⟩,⟨Z1328,Z5373,Z1328,Z1328⟩,⟨(R u8 Z2045 8),Z5785,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2846,Z6704,Z2846,Z2846⟩⟩,⟨⟨Z564,Z4422,Z564,Z564⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5466 u106 106),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2318 109),Z6020,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z6856 u44 44) u104 104),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z958,(R Z4660 u106 106),Z958,Z958⟩,⟨(R u29 Z1566 29),(R Z5567 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6218,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,Z7096,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,Z7490,(R u1 Z100 1)⟩,⟨(R u24 Z1154 24),Z5299,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1866 u104 104),Z5696,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2762,(R (R Z6568 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4298,(R Z7770 u104 104),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1352,(R Z5402 u106 106),Z1352,Z1352⟩,⟨Z2156,Z5816,Z2156,Z2156⟩,⟨(R u113 Z2927 113),(R Z6740 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4486 u106 106),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5495,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),Z6062,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z6884,Z3209,Z3209⟩⟩,⟨⟨(R u24 Z990 24),Z4704,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5592,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z6280,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3593,(R Z7150 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3874,(R (R Z7556 u64 64) u128 128),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u24 Z1203 24),Z5328,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1943,Z5719,Z1943,Z1943⟩,⟨Z2781,(R Z6608 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z455,Z4335,(R (R (R Z7811 u64 64) u104 104) u128 128),Z455⟩,⟨Z1381,(R Z5424 u106 106),Z1381,Z1381⟩,⟨Z2220,Z5865,Z2220,Z2220⟩,⟨(R Z2994 u124 124),(R Z6772 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4536,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1493 93),Z5517,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,(R (R Z6931 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u24 Z1006 24),Z5204,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1737,Z5615,Z1737,Z1737⟩,⟨(R u49 Z2587 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3644,Z7245,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R Z7258 u44 44),(R u1 Z18 1)⟩,⟨Z1018,Z5216,Z1018,Z1018⟩,⟨(R Z1760 u106 106),Z5621,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2602 113),Z6414,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3880,(R Z7589 u104 104),(R u12 Z161 12)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5334,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1950,(R Z5732 u106 106),Z1950,Z1950⟩,⟨Z2786,(R Z6620 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u12 Z475 12),Z4346,(R (R (R Z7822 u44 44) u64 64) u128 128),(R u12 Z475 12)⟩,⟨Z1388,Z5430,Z1388,Z1388⟩,⟨Z2229,Z5958,Z2229,Z2229⟩,⟨Z2999,(R Z6799 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4548,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1498 93),Z5523,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),Z6120,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,Z6983,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R (R Z7292 u64 64) u128 128),Z35⟩,⟨(R u29 Z1044 29),Z5246,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z5649,Z1815,Z1815⟩,⟨Z2660,Z6496,Z2660,Z2660⟩⟩,⟨⟨Z244,(R Z4227 u106 106),(R Z7706 u104 104),Z244⟩,⟨(R u93 Z1281 93),Z5358,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2021 103),Z5759,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2827 103),Z6660,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z551,Z4384,Z551,Z551⟩,⟨Z1411,Z5450,Z1411,Z1411⟩,⟨(R u45 Z2298 45),(R Z6000 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3048 u124 124),(R Z6840 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z927,Z4608,Z927,Z927⟩,⟨(R u93 Z1531 93),Z5545,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6172,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R Z7014 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R Z7372 u104 104),(R u65 Z67 65)⟩,⟨Z1139,Z5271,Z1139,Z1139⟩,⟨Z1846,Z5675,Z1846,Z1846⟩,⟨(R u113 Z2719 113),(R Z6542 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4262,(R Z7742 u104 104),Z300⟩,⟨Z1336,Z5380,Z1336,Z1336⟩,⟨(R u8 Z2050 8),(R Z5800 u106 106),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u24 Z2859 24),Z6714,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4446,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u60 Z1431 60),(R Z5474 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2323 109),Z6030,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z6862 u64 64) u104 104) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z969,(R Z4671 u106 106),Z969,Z969⟩,⟨(R u93 Z1581 93),Z5573,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,(R Z7120 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,Z7512,(R u65 Z115 65)⟩,⟨Z1186,Z5312,Z1186,Z1186⟩,⟨(R u45 Z1879 45),Z5703,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2770,Z6580,Z2770,Z2770⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4316,(R Z7779 u44 44),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1357,Z5408,Z1357,Z1357⟩,⟨(R Z2162 u44 44),(R Z5845 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2942,Z6750,Z2942,Z2942⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4496,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),Z5502,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R Z6072 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),Z6903,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 Z995 24),Z4716,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5599,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6350,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,(R Z7180 u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R Z7267 u104 104),(R u65 Z22 65)⟩,⟨Z1025,Z5224,Z1025,Z1025⟩,⟨Z1765,(R Z5633 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z6422 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3885,(R Z7606 u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1214 24),Z5341,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1968,(R Z5737 u106 106),Z1968,Z1968⟩,⟨Z2805,(R (R (R Z6628 u64 64) u104 104) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4354,(R (R Z7836 u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1394,(R Z5436 u106 106),Z1394,Z1394⟩,⟨Z2236,Z5968,Z2236,Z2236⟩,⟨(R u60 Z3009 60),Z6809,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4564 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),Z5530,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z6136,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3422,Z6990,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z7330,(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z5252,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,(R Z5656 u106 106),Z1822,Z1822⟩,⟨Z2667,(R Z6508 u44 44),Z2667,Z2667⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4234,(R (R (R Z7711 u64 64) u104 104) u128 128),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u93 Z1293 93),Z5364,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5773 u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6674,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z557,Z4402,Z557,Z557⟩,⟨(R u12 Z1416 12),(R Z5457 u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2306 45),Z6006,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3054 60),Z6845,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z933,Z4620,Z933,Z933⟩,⟨Z1553,(R Z5552 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z6190,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R (R Z7026 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R (R (R Z7382 u44 44) u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),Z5279,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1853,(R Z5687 u106 106),Z1853,Z1853⟩,⟨Z2734,Z6550,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z342 103),Z4276,(R Z7748 u44 44),(R u103 Z342 103)⟩,⟨Z1343,Z5385,Z1343,Z1343⟩,⟨(R u45 Z2089 45),Z5805,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6723 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4454,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1441,Z5479,Z1441,Z1441⟩,⟨(R u109 Z2328 109),Z6038,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),(R Z6867 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z980,Z4686,Z980,Z980⟩,⟨(R u93 Z1591 93),Z5579,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),Z6252,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3566,(R (R Z7127 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,Z7522,(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),Z5318,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5710 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z6592,Z2774,Z2774⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4324,(R (R Z7795 u64 64) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨Z1368,Z5414,Z1368,Z1368⟩,⟨(R Z2211 u44 44),(R Z5852 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z2958 60),(R Z6757 u44 44),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4512,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1486 93),Z5509,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z6082,Z2382,Z2382⟩,⟨(R Z3260 u128 128),(R Z6909 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z999,Z4731,Z999,Z999⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,Z6366,Z2574,Z2574⟩,⟨Z3620,Z7212,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7276 u44 44),(R u65 Z26 65)⟩,⟨Z1035,Z5230,Z1035,Z1035⟩,⟨(R Z1791 u39 39),Z5638,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),Z6430,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4196,(R (R Z7622 u64 64) u128 128),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5346,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z1972 u104 104),Z5745,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2816 103),(R Z6640 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z512,Z4363,(R (R Z7845 u64 64) u128 128),Z512⟩,⟨Z1401,Z5441,Z1401,Z1401⟩,⟨Z2240,Z5980,Z2240,Z2240⟩,⟨Z3038,(R (R Z6817 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z907,Z4583,Z907,Z907⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5535 u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6146,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3433,(R Z6994 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z7347,(R u1 Z43 1)⟩,⟨(R u24 Z1096 24),Z5257,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1830,Z5662,Z1830,Z1830⟩,⟨(R Z2676 u124 124),Z6520,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z283,Z4240,(R (R Z7729 u64 64) u128 128),Z283⟩,⟨Z1321,Z5369,Z1321,Z1321⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨Z2841,Z6692,Z2841,Z2841⟩⟩,⟨⟨(R Z561 u76 76),Z4414,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 Z1420 60),Z5462,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),Z6014,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6850,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z953,(R Z4655 u106 106),Z953,Z953⟩,⟨(R u29 Z1557 29),Z5557,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R Z6208 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,(R Z7045 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R (R Z7394 u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),(R Z5294 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1860,(R Z5692 u106 106),Z1860,Z1860⟩,⟨Z2750,Z6560,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z346 103),(R Z4288 u106 106),(R (R Z7758 u64 64) u128 128),(R u103 Z346 103)⟩,⟨Z1348,(R Z5398 u106 106),Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z5810,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,(R (R Z6730 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4470,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5490 u106 106),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2332 45),Z6050,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3206 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z986,Z4694,Z986,Z986⟩,⟨(R u93 Z1595 93),Z5586,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),(R Z6268 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3575,(R (R Z7145 u44 44) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R (R (R Z7545 u64 64) u104 104) u128 128),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),Z5323,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1936,Z5715,Z1936,Z1936⟩,⟨Z2778,(R (R Z6602 u44 44) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),Z4331,(R (R Z7800 u44 44) u104 104),(R u65 Z446 65)⟩,⟨Z1376,Z5420,Z1376,Z1376⟩,⟨Z2217,Z5859,Z2217,Z2217⟩,⟨Z2979,Z6768,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4526 u106 106),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1490 93),(R Z5514 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6090,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,(R (R Z6916 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z1003,Z5198,Z1003,Z1003⟩,⟨Z1723,Z5611,Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z6382,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3639,(R Z7240 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3691,(R (R Z7282 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1039,Z5241,Z1039,Z1039⟩,⟨Z1799,Z5643,Z1799,Z1799⟩,⟨(R u60 Z2646 60),Z6440,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4213,(R (R Z7696 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u24 Z1223 24),Z5352,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z1976 u104 104),(R Z5754 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2820,(R (R (R Z6652 u44 44) u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z522 12),Z4370,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1407,Z5445,Z1407,Z1407⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5992,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3044,(R Z6832 u44 44),Z3044,Z3044⟩⟩,⟨⟨Z922,(R Z4596 u106 106),Z922,Z922⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5540,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u80 Z2468 80),Z6156,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3451,Z7003,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7362 u104 104),(R u65 Z63 65)⟩,⟨Z1114,Z5264,Z1114,Z1114⟩,⟨(R Z1839 u44 44),Z5668,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2682 49),Z6534,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4251,(R Z7734 u44 44),(R Z296 u72 72)⟩,⟨Z1329,(R Z5375 u106 106),Z1329,Z1329⟩,⟨(R u8 Z2046 8),Z5788,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u24 Z2847 24),(R (R Z6706 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z567 12),Z4426,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1425 12),Z5467,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2319 109),Z6022,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6857 u104 104),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z959,(R Z4666 u106 106),Z959,Z959⟩,⟨(R u29 Z1567 29),(R Z5568 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6224,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,(R Z7099 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,Z7492,(R u1 Z101 1)⟩,⟨(R u24 Z1155 24),Z5301,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1867 u104 104),Z5697,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2763,(R Z6570 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z357 8),Z4306,(R Z7771 u104 104),(R u8 Z357 8)⟩,⟨Z1353,Z5403,Z1353,Z1353⟩,⟨(R Z2157 u44 44),(R Z5838 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2928 113),(R Z6741 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4487 u106 106),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1468 29),Z5497,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6064,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3211,Z6890,Z3211,Z3211⟩⟩,⟨⟨Z991,Z4706,Z991,Z991⟩,⟨(R u80 Z1638 80),Z5593,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2551 113),Z6284,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3595,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3875,Z7578,(R u12 Z150 12)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5329,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1945,Z5720,Z1945,Z1945⟩,⟨Z2782,(R Z6610 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z459,Z4336,(R (R (R Z7814 u64 64) u104 104) u128 128),Z459⟩,⟨Z1382,Z5425,Z1382,Z1382⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z6778 u64 64) u128 128),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4538,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1494 93),Z5519,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6100 u64 64) u128 128),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3328,Z6948,Z3328,Z3328⟩⟩,⟨⟨(R u24 Z1007 24),Z5208,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1750,Z5616,Z1750,Z1750⟩,⟨(R u49 Z2588 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3647,(R (R Z7247 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R (R Z7264 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1019,Z5217,Z1019,Z1019⟩,⟨Z1761,Z5623,Z1761,Z1761⟩,⟨(R u113 Z2603 113),Z6416,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z177,Z3881,(R Z7597 u104 104),Z177⟩,⟨(R u24 Z1210 24),Z5335,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1956,(R Z5733 u106 106),Z1956,Z1956⟩,⟨Z2787,(R Z6622 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z478 14),Z4350,(R (R (R Z7826 u44 44) u64 64) u128 128),(R u14 Z478 14)⟩,⟨Z1390,Z5432,Z1390,Z1390⟩,⟨Z2230,Z5962,Z2230,Z2230⟩,⟨(R u60 Z3000 60),Z6800,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4555,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1499 93),(R Z5525 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z6128,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3341,(R Z6984 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,Z7318,(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z5248,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5652,Z1818,Z1818⟩,⟨Z2661,Z6500,Z2661,Z2661⟩⟩,⟨⟨Z247,(R Z4228 u106 106),(R Z7707 u104 104),Z247⟩,⟨(R u93 Z1286 93),Z5361,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2022 103),Z5760,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2829 103),Z6664,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z554,Z4388,Z554,Z554⟩,⟨Z1412,Z5452,Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R Z6002 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3049 u124 124),(R Z6841 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z928,Z4615,Z928,Z928⟩,⟨(R u93 Z1533 93),Z5547,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z6179,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R (R (R Z7015 u64 64) u104 104) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7374 u104 104),(R u65 Z68 65)⟩,⟨Z1140,Z5275,Z1140,Z1140⟩,⟨Z1847,Z5676,Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R Z6544 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4266,(R Z7743 u104 104),(R u8 Z308 8)⟩,⟨Z1337,Z5381,Z1337,Z1337⟩,⟨(R Z2051 u39 39),(R Z5801 u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2867,Z6718,Z2867,Z2867⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4450,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5475,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2324 109),Z6034,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6863 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z970,(R Z4672 u106 106),Z970,Z970⟩,⟨(R u93 Z1582 93),Z5575,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z6238,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3547,(R Z7121 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,Z7516,(R u65 Z116 65)⟩,⟨Z1190,Z5313,Z1190,Z1190⟩,⟨(R Z1894 u39 39),Z5704,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2771,Z6582,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z366 8),Z4318,(R (R (R Z7781 u44 44) u64 64) u128 128),(R u8 Z366 8)⟩,⟨Z1358,Z5410,Z1358,Z1358⟩,⟨Z2189,(R Z5846 u106 106),Z2189,Z2189⟩,⟨Z2946,Z6751,Z2946,Z2946⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4498,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5504,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2358 109),(R Z6074 u44 44),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z6904,Z3237,Z3237⟩⟩,⟨⟨(R u24 Z996 24),Z4719,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6352,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3616,(R Z7181 u44 44),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R Z7269 u104 104),(R u65 Z23 65)⟩,⟨Z1029,Z5225,Z1029,Z1029⟩,⟨(R Z1786 u39 39),(R Z5634 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),(R Z6424 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3886,(R Z7608 u104 104),(R Z190 u72 72)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5342,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1969,Z5739,Z1969,Z1969⟩,⟨Z2809,(R Z6632 u44 44),Z2809,Z2809⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4355,(R (R Z7839 u64 64) u128 128),(R (R Z509 u76 76) u106 106)⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨Z2237,Z5974,Z2237,Z2237⟩,⟨Z3012,(R Z6810 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z883,Z4568,Z883,Z883⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5531,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2435,(R Z6138 u104 104),Z2435,Z2435⟩,⟨Z3427,(R (R Z6991 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R (R Z7331 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z5253,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z5657,Z1824,Z1824⟩,⟨Z2670,Z6512,Z2670,Z2670⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z4235,(R (R (R Z7717 u44 44) u64 64) u128 128),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u93 Z1299 93),(R Z5366 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5775,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2833 103),Z6676,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z558,Z4404,Z558,Z558⟩,⟨(R u60 Z1417 60),Z5458,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6008,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u60 Z3056 60),(R (R Z6847 u64 64) u128 128),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z934,(R Z4650 u106 106),Z934,Z934⟩,⟨(R u29 Z1554 29),Z5553,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6194,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,(R (R Z7030 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3773,Z7383,Z87⟩,⟨(R Z1144 u88 88),Z5281,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1854,(R Z5688 u106 106),Z1854,Z1854⟩,⟨Z2736,Z6552,Z2736,Z2736⟩⟩,⟨⟨Z343,Z4277,(R Z7749 u44 44),Z343⟩,⟨Z1344,Z5386,Z1344,Z1344⟩,⟨(R u45 Z2090 45),Z5806,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6724 u44 44),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4462,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1444,Z5480,Z1444,Z1444⟩,⟨Z2329,Z6040,Z2329,Z2329⟩,⟨(R Z3182 u64 64),(R (R (R Z6868 u44 44) u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z983,Z4687,Z983,Z983⟩,⟨(R u93 Z1592 93),Z5580,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z6254,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3569,(R Z7129 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,Z7525,(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R Z5320 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5711,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,Z6596,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R (R Z7796 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1369,Z5417,Z1369,Z1369⟩,⟨(R Z2212 u44 44),Z5853,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2959 60),Z6758,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4515,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1487 93),Z5510,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z6084,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3261 u128 128),(R Z6910 u44 44),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u24 Z1000 24),Z4732,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5607,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6368,Z2575,Z2575⟩,⟨Z3632,Z7224,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R (R (R Z7277 u44 44) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),Z5236,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1796 103),Z5639,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),Z6432,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z218 u13 13),Z4198,(R Z7689 u104 104),(R Z218 u13 13)⟩,⟨(R u24 Z1219 24),Z5347,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z1973 u104 104),Z5748,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2817,(R Z6644 u44 44),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z515 12),Z4364,(R (R Z7852 u64 64) u128 128),(R u12 Z515 12)⟩,⟨Z1402,Z5442,Z1402,Z1402⟩,⟨Z2241,Z5986,Z2241,Z2241⟩,⟨Z3041,Z6829,Z3041,Z3041⟩⟩,⟨⟨Z908,Z4586,Z908,Z908⟩,⟨(R u29 Z1507 29),Z5536,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6148,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3434,(R (R Z7000 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R (R Z7352 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u24 Z1107 24),Z5258,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1831,Z5663,Z1831,Z1831⟩,⟨(R Z2678 u124 124),Z6524,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z292,Z4246,(R (R Z7731 u64 64) u128 128),Z292⟩,⟨Z1322,Z5371,Z1322,Z1322⟩,⟨(R u8 Z2043 8),Z5782,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2843,Z6696,Z2843,Z2843⟩⟩,⟨⟨(R Z562 u76 76),Z4416,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1421 12),Z5463,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2316 109),Z6016,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6853,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z954,(R Z4656 u106 106),Z954,Z954⟩,⟨(R u29 Z1564 29),Z5558,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6210,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,(R (R Z7067 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R (R Z7396 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1148,(R Z5296 u106 106),Z1148,Z1148⟩,⟨Z1864,Z5693,Z1864,Z1864⟩,⟨Z2754,Z6564,Z2754,Z2754⟩⟩,⟨⟨(R Z347 u72 72),Z4294,(R (R Z7762 u64 64) u128 128),(R Z347 u72 72)⟩,⟨Z1349,(R Z5399 u106 106),Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z5812,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),Z6731,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4471,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5493 u106 106),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6058,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3207 u128 128),(R (R Z6882 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z988,Z4696,Z988,Z988⟩,⟨Z1604,Z5587,Z1604,Z1604⟩,⟨(R u49 Z2532 49),Z6272,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,(R Z7146 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R Z7547 u44 44),(R u65 Z130 65)⟩,⟨Z1200,Z5326,Z1200,Z1200⟩,⟨Z1937,Z5716,Z1937,Z1937⟩,⟨Z2779,(R (R Z6604 u44 44) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),Z4333,(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),(R u65 Z447 65)⟩,⟨Z1377,Z5421,Z1377,Z1377⟩,⟨Z2218,Z5862,Z2218,Z2218⟩,⟨Z2990,Z6770,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z4527 u106 106),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1491 93),Z5515,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6092,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,(R Z6924 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z1004,(R Z5201 u106 106),Z1004,Z1004⟩,⟨Z1735,Z5612,Z1735,Z1735⟩,⟨(R u49 Z2579 49),Z6384,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3641,(R Z7241 u44 44),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3697,(R (R Z7286 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1040 u88 88),Z5242,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1800,Z5645,Z1800,Z1800⟩,⟨Z2647,Z6444,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z4219,Z7699,(R u65 Z232 65)⟩,⟨Z1254,Z5354,Z1254,Z1254⟩,⟨(R u103 Z2015 103),Z5755,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2821 103),Z6654,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z531,Z4374,Z531,Z531⟩,⟨Z1408,(R Z5447 u106 106),Z1408,Z1408⟩,⟨(R (R Z2293 u76 76) u124 124),Z5994,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3045,Z6833,Z3045,Z3045⟩⟩,⟨⟨Z923,Z4598,Z923,Z923⟩,⟨(R u93 Z1527 93),Z5541,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2474 80),Z6160,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3452,(R (R Z7009 u44 44) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R (R Z7369 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1127,Z5266,Z1127,Z1127⟩,⟨(R Z1840 u44 44),Z5670,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2708 113),Z6536,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4254,Z7735,(R (R Z297 u72 72) u78 78)⟩,⟨Z1330,Z5376,Z1330,Z1330⟩,⟨Z2047,(R Z5796 u106 106),Z2047,Z2047⟩,⟨Z2852,(R (R Z6708 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z568 12),Z4431,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u60 Z1426 60),Z5469,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2320 109),Z6024,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6858 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z960,(R Z4667 u106 106),Z960,Z960⟩,⟨(R u29 Z1568 29),(R Z5570 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6226,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R (R Z7106 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R Z7494 u44 44),(R u1 Z102 1)⟩,⟨(R u24 Z1158 24),Z5302,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1869 u104 104),Z5698,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2764,(R Z6572 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4307,(R Z7773 u104 104),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1354,Z5404,Z1354,Z1354⟩,⟨(R Z2158 u44 44),(R Z5839 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2933 113),Z6746,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z724,Z4490,Z724,Z724⟩,⟨(R u29 Z1469 29),Z5498,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),Z6066,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3232 u64 64),(R Z6893 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z992,Z4708,Z992,Z992⟩,⟨(R u80 Z1644 80),Z5594,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2552 113),Z6288,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3596,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3876,Z7582,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 Z1205 24),Z5330,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1946,Z5721,Z1946,Z1946⟩,⟨Z2783,(R Z6612 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4342 u106 106),(R (R (R Z7816 u64 64) u104 104) u128 128),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1383,Z5426,Z1383,Z1383⟩,⟨Z2223,Z5871,Z2223,Z2223⟩,⟨(R (R Z2996 u106 106) u124 124),Z6793,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4539,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),Z5520,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),Z6108,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3331,(R Z6952 u44 44),Z3331,Z3331⟩⟩,⟨⟨(R u24 Z1008 24),Z5211,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1751,(R Z5618 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2589 49),Z6408,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3649,(R Z7249 u104 104),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R (R Z7265 u44 44) u104 104),(R u65 Z20 65)⟩,⟨Z1023,Z5220,Z1023,Z1023⟩,⟨(R Z1762 u106 106),Z5624,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2604 113),(R Z6418 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z183,Z3882,Z7599,Z183⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5336,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1957,(R Z5734 u106 106),Z1957,Z1957⟩,⟨Z2796,(R Z6624 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4352,(R (R (R Z7831 u44 44) u64 64) u128 128),(R (R Z506 u76 76) u78 78)⟩,⟨Z1391,Z5433,Z1391,Z1391⟩,⟨Z2231,Z5964,Z2231,Z2231⟩,⟨(R u60 Z3005 60),(R (R Z6805 u64 64) u128 128),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4556,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z5526,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6130,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3368,(R Z6985 u44 44),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R (R Z7319 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z5249,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z5653,Z1819,Z1819⟩,⟨Z2664,(R Z6502 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z4231,(R Z7709 u104 104),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u93 Z1287 93),Z5362,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5770 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2830 103),Z6668,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z555,(R Z4394 u106 106),Z555,Z555⟩,⟨Z1413,Z5454,Z1413,Z1413⟩,⟨(R u45 Z2300 45),(R Z6003 u44 44),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3050 u124 124),Z6842,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z931,Z4616,Z931,Z931⟩,⟨(R u93 Z1535 93),Z5549,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R Z7017 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R (R (R Z7376 u64 64) u104 104) u128 128),(R u65 Z69 65)⟩,⟨Z1141,Z5276,Z1141,Z1141⟩,⟨Z1848,Z5678,Z1848,Z1848⟩,⟨(R u113 Z2726 113),Z6546,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z340,Z4270,(R Z7745 u104 104),Z340⟩,⟨Z1341,(R Z5383 u106 106),Z1341,Z1341⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R (R Z2887 u104 104) u128 128),Z6720,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4451,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5476,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2325 109),Z6035,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6865 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z971,Z4678,Z971,Z971⟩,⟨(R u93 Z1583 93),Z5576,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z6242,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3563,Z7122,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,Z7520,(R u65 Z117 65)⟩,⟨Z1193,Z5316,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5707,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2772,Z6584,Z2772,Z2772⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4319,(R (R Z7786 u64 64) u128 128),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1359,Z5411,Z1359,Z1359⟩,⟨Z2209,(R Z5848 u106 106),Z2209,Z2209⟩,⟨(R u60 Z2947 60),Z6753,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z750 u13 13),Z4506,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1484 93),Z5505,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6078,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3258 u128 128),Z6906,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z997,Z4720,Z997,Z997⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5603,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6358,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,Z7185,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R (R (R Z7271 u64 64) u104 104) u128 128),(R u65 Z24 65)⟩,⟨Z1030,(R Z5228 u106 106),Z1030,Z1030⟩,⟨(R Z1788 u39 39),(R Z5636 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),Z6426,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4190,(R (R (R Z7611 u64 64) u104 104) u128 128),(R Z191 u76 76)⟩,⟨(R u24 Z1216 24),Z5343,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1970,Z5741,Z1970,Z1970⟩,⟨(R Z2810 u39 39),(R Z6636 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4356,(R (R Z7841 u64 64) u128 128),(R (R Z510 u78 78) u106 106)⟩,⟨Z1396,Z5438,Z1396,Z1396⟩,⟨Z2238,Z5976,Z2238,Z2238⟩,⟨Z3018,(R Z6811 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z894,Z4575,Z894,Z894⟩,⟨(R u29 Z1504 29),Z5532,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6140 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3428,Z6992,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R Z7345 u104 104),(R u1 Z41 1)⟩,⟨Z1091,Z5254,Z1091,Z1091⟩,⟨Z1825,Z5659,Z1825,Z1825⟩,⟨Z2673,Z6516,Z2673,Z2673⟩⟩,⟨⟨(R u8 Z263 8),Z4238,(R (R Z7722 u64 64) u128 128),(R u8 Z263 8)⟩,⟨Z1304,Z5367,Z1304,Z1304⟩,⟨(R (R u103 Z2028 103) u104 104),Z5777,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2835,Z6680,Z2835,Z2835⟩⟩,⟨⟨(R Z559 u76 76),Z4406,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1418,Z5459,Z1418,Z1418⟩,⟨(R u109 Z2313 109),Z6010,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3061 60),(R Z6848 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z936,(R Z4651 u106 106),Z936,Z936⟩,⟨(R u29 Z1555 29),Z5554,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z6202 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,(R (R Z7035 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3774,(R (R Z7387 u64 64) u128 128),Z88⟩,⟨(R Z1145 u88 88),(R Z5292 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1858,(R Z5689 u106 106),Z1858,Z1858⟩,⟨Z2748,Z6554,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z344 103),Z4280,(R Z7751 u44 44),(R u103 Z344 103)⟩,⟨Z1345,Z5388,Z1345,Z1345⟩,⟨Z2107,Z5807,Z2107,Z2107⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6728,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4463,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,(R Z5488 u106 106),Z1450,Z1450⟩,⟨(R u45 Z2330 45),Z6046,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,Z6869,Z3183,Z3183⟩⟩,⟨⟨Z984,Z4688,Z984,Z984⟩,⟨(R u93 Z1593 93),Z5582,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z6260,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3570,(R Z7137 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,Z7533,(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),Z5321,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5712,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,(R (R Z6599 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z4327,(R (R Z7797 u44 44) u104 104),(R u65 Z434 65)⟩,⟨Z1370,Z5418,Z1370,Z1370⟩,⟨(R Z2213 u44 44),Z5855,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u60 Z2962 60),(R (R Z6763 u64 64) u128 128),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z776,Z4519,Z776,Z776⟩,⟨(R u93 Z1488 93),Z5511,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z6086,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,Z6914,Z3263,Z3263⟩⟩,⟨⟨(R u24 Z1001 24),Z5195,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5608,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6378,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,Z7238,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,Z7278,(R u65 Z28 65)⟩,⟨(R Z1037 u88 88),Z5237,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1797 103),Z5641,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,Z6434,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z4202,Z7691,(R u65 Z221 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5348,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R Z1974 u104 104),Z5749,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2818,(R Z6648 u44 44),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z518 12),Z4366,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1404,Z5443,Z1404,Z1404⟩,⟨Z2273,Z5988,Z2273,Z2273⟩,⟨Z3042,Z6830,Z3042,Z3042⟩⟩,⟨⟨Z920,Z4588,Z920,Z920⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5537,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6150,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3437,(R Z7001 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R Z7354 u104 104),(R u1 Z45 1)⟩,⟨(R u24 Z1108 24),Z5259,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1834,(R Z5665 u106 106),Z1834,Z1834⟩,⟨(R Z2679 u124 124),Z6528,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4247,(R (R Z7732 u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨Z1327,Z5372,Z1327,Z1327⟩,⟨Z2044,Z5784,Z2044,Z2044⟩,⟨(R u24 Z2844 24),(R (R Z6700 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z563 u76 76),Z4418,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 Z1422 60),Z5464,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2317 109),Z6018,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 (R Z3076 u44 44) 60),(R (R Z6855 u64 64) u128 128),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z957,(R Z4659 u106 106),Z957,Z957⟩,⟨(R u29 Z1565 29),(R Z5566 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z6216,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R (R Z7094 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R (R Z7397 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u24 Z1149 24),(R Z5297 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1865 u104 104),Z5694,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2757,(R (R Z6567 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z354 8),Z4296,(R (R Z7769 u44 44) u104 104),(R u8 Z354 8)⟩,⟨Z1350,(R Z5401 u106 106),Z1350,Z1350⟩,⟨(R Z2133 u106 106),Z5813,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2921 113),Z6737,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4476,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5494,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2334 45),Z6060,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3208 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z989,Z4702,Z989,Z989⟩,⟨Z1606,Z5588,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6276,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3591,(R Z7148 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3873,(R (R (R Z7551 u44 44) u64 64) u128 128),Z141⟩,⟨(R u24 Z1202 24),Z5327,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1940,(R Z5718 u106 106),Z1940,Z1940⟩,⟨Z2780,(R Z6606 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z452 65),Z4334,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u65 Z452 65)⟩,⟨Z1380,Z5422,Z1380,Z1380⟩,⟨Z2219,Z5864,Z2219,Z2219⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6771 u104 104),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4531,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1492 93),Z5516,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z6094,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3325,(R Z6925 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z1005,Z5203,Z1005,Z1005⟩,⟨Z1736,Z5613,Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z6386,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3642,Z7242,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R (R Z7289 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1041 u88 88),Z5243,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z1808 103),Z5646,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2648 60),(R (R Z6448 u64 64) u128 128),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4220,(R (R Z7704 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),(R Z5356 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),Z5756,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2822,Z6656,Z2822,Z2822⟩⟩,⟨⟨Z538,Z4378,Z538,Z538⟩,⟨Z1409,Z5448,Z1409,Z1409⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5996,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z3046 u124 124),(R (R Z6838 u64 64) u128 128),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z924,Z4604,Z924,Z924⟩,⟨(R u93 Z1528 93),Z5542,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6164,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3454,(R Z7010 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R (R Z7370 u44 44) u104 104),(R u65 Z65 65)⟩,⟨Z1128,Z5268,Z1128,Z1128⟩,⟨(R Z1843 u44 44),Z5671,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2713 113),(R Z6538 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4256,(R (R Z7740 u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1333,Z5377,Z1333,Z1333⟩,⟨(R u8 Z2048 8),(R Z5797 u106 106),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u24 Z2853 24),(R (R Z6712 u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4442 u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1427 12),Z5471,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2321 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6860 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z962,(R Z4668 u106 106),Z962,Z962⟩,⟨(R u29 Z1569 29),(R Z5571 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),Z6228,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3501,Z7118,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,Z7495,(R u1 Z103 1)⟩,⟨Z1161,Z5305,Z1161,Z1161⟩,⟨(R Z1870 u104 104),Z5700,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2768,(R Z6576 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z360 8),Z4310,(R (R (R Z7775 u64 64) u104 104) u128 128),(R u8 Z360 8)⟩,⟨Z1355,Z5406,Z1355,Z1355⟩,⟨(R Z2159 u44 44),(R Z5842 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2934 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4492,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1473 29),Z5499,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6068,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3233 u64 64),Z6899,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z993,Z4714,Z993,Z993⟩,⟨(R (R Z1654 u88 88) u128 128),Z5596,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2553 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,(R (R Z7162 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3878,Z7586,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5331,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1947,Z5723,Z1947,Z1947⟩,⟨Z2784,(R Z6614 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4343 u106 106),(R (R (R Z7817 u64 64) u104 104) u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1384,Z5427,Z1384,Z1384⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨(R Z2997 u106 106),Z6795,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4546,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),Z5521,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6114,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3333,(R (R Z6958 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z1009,Z5212,Z1009,Z1009⟩,⟨Z1757,Z5619,Z1757,Z1757⟩,⟨(R u49 Z2590 49),Z6410,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3651,(R (R Z7256 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34273 ok34273)
