import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s34756 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 7305739397988488773654) (lf 90117)) (node (lf 1062944631225090188) (lf 1135043456478969976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 7896125296833490157620) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3309941) (lf 936839987327270950) (lf 1155085)) (node (lf 134702591025301) (lf 963882476215304208) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 1135012667535769664) (lf 123159329734856) (lf 123159329734856)) (node (lf 1990771) (lf 936839991085629478) (lf 1990771) (lf 1990771))) (node (node (lf 2080563207) (lf 1008895937332641822) (lf 1107999865461997648) (lf 2080563207)) (node (lf 136352328261812) (lf 7896125284738862252062) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510288983) (lf 137999716253732) (lf 6510288983) (lf 6510288983)) (node (lf 8121147449) (lf 6789068428839538032652) (lf 8121147449) (lf 8121147449))) (node (node (lf 88255274414894044026257412) (lf 1116998271643877440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 9150593961442522431532) (lf 1613893) (lf 1613893)) (node (lf 123160269340830) (lf 137999849750566) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408145) (lf 747675609374965774) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3440975) (lf 6789149506826970382372) (lf 1597587)) (node (lf 96218744414351) (lf 810742494416699408) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 9298276004821570879540) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 738668413341433870) (lf 15638241481) (lf 15638241481))) (node (node (lf 25839664226311) (lf 3408255) (lf 101160975794224) (lf 25839664226311)) (node (lf 93696104730989123407855638) (lf 1135030259721961488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 1008916274136858696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 891813890416492600) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 1116987276527599660) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004373065187498) (lf 9150593953745941037086) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761883) (lf 1130484879725854732) (lf 761883) (lf 761883)) (node (lf 136905708437736) (lf 9002749775282748817420) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 127005875298439) (lf 1135017068199903304) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 7527136368864564609070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942147) (lf 16845045808) (lf 942147) (lf 942147)) (node (lf 3195173) (lf 891790797451083790) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 1107975676205858852) (lf 13221798021)) (node (lf 3288719377) (lf 1135002771930857488) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 7822338321638029361206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429720636300764741676) (lf 882786899952435220) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95667109314694) (lf 112155286593552) (lf 7674728341350577111096) (lf 95667109314694)) (node (lf 135801968320663) (lf 8264925058224903012382) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 7896161338824648720460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 936857583271673926) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1810581) (lf 864790095440904244) (lf 1810581) (lf 1810581)) (node (lf 2072765) (lf 7084369473998944649260) (lf 2072765) (lf 2072765)) (node (lf 1126021967398977738) (lf 137998239137806) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1139548160517701820) (lf 9076689873965052117004) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1333096279248781348) (lf 117653516173379) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 8486466154191170060422) (lf 963865983540903982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 107758045659163) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440943) (lf 7674584206371291693076) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 8707755005684329529380) (lf 13355901063)) (node (lf 16308953267) (lf 1116992771199516688) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 900825483825446976) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 1107967980832997398) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 783715955963707422) (lf 1044942872669519940) (lf 14161191059)) (node (lf 4362543157) (lf 9150404802561591132190) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215052822) (lf 1117015860944044110) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775440055) (lf 134149546344536) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1843359) (lf 1116992774085738550) (lf 1843359) (lf 1843359)) (node (lf 12819292319) (lf 9298059827641410191404) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 1130531059751780372) (lf 1810637) (lf 1810637)) (node (lf 3162371) (lf 675618015336906766) (lf 3162371) (lf 3162371))) (node (node (lf 26941055082509) (lf 1135023667417153620) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1130531063778312272) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 8560027923010472411158) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 9076626829067826954262) (lf 1138821)) (node (lf 1433647) (lf 783713199668314128) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 963869282075787316) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 675616919046504460) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 3309943) (lf 1107976775717486630) (lf 81000834017446539126980612)) (node (lf 9002857885867424759956) (lf 117653516173328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 9298113881832055013440) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 1107976776926019622) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327059) (lf 1116979577060089886) (lf 1099005860212703320) (lf 30238650327059)) (node (lf 417835) (lf 954849988058923038) (lf 417835) (lf 417835)) (node (lf 6510288981) (lf 138001058431032) (lf 6510288981) (lf 6510288981)) (node (lf 8121131113) (lf 7305586270103599759372) (lf 8121131113) (lf 8121131113))) (node (node (lf 810742502000967812) (lf 1135012667535679552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943860034904130) (lf 7527082325669036064814) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510288977) (lf 1130517866820010022) (lf 6510288977) (lf 6510288977)) (node (lf 3522835) (lf 936826793187737614) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 747687704002871332) (lf 2483134469)) (node (lf 131403384938639) (lf 963864884028997648) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 7822284278442500816950) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 882783601417551886) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863553039) (lf 3539327) (lf 1107986671322202160) (lf 43433863553039)) (node (lf 135802102669491) (lf 7379472335485979164702) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 8265096218100487585864) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641320661) (lf 1062950676256882744) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5972877333) (lf 810743601377476654) (lf 5972877333) (lf 5972877333)) (node (lf 4094074925) (lf 7527055302971760164908) (lf 4094074925) (lf 4094074925)) (node (lf 679963) (lf 1130504670935449612) (lf 679963) (lf 679963)) (node (lf 136905708339384) (lf 828739301008605196) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1035927981061849222) (lf 954875276826345507) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 47834058006599) (lf 8265006131814288850990) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 138005084799024) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 1044913185855569934) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 8560118002699601379364) (lf 4764852231)) (node (lf 35737416605713) (lf 918833285130780688) (lf 35737416605713) (lf 35737416605713)) (node (lf 61028331806735) (lf 9298077847537477845046) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 1098959682066612244) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898509) (lf 116553870237712) (lf 891813887195267128) (lf 44531361898509)) (node (lf 9076626847213796245654) (lf 7527082316872943042590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254355) (lf 8265105227498765598796) (lf 65426915254355) (lf 65426915254355)) (node (lf 9150688575524852891828) (lf 1071965572093034566) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302559) (lf 954862087988478004) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 9150404810258172526636) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 1130517865209397262) (lf 8389402717) (lf 8389402717)) (node (lf 974911) (lf 8707908114877520871436) (lf 974911) (lf 974911))) (node (node (lf 3154485291) (lf 138549404860494) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 8265096203806836424750) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 1130534361507938372) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 81369766428692) (lf 3375413) (lf 3375413)))) (node (node (node (lf 109960357789828) (lf 3178857) (lf 8560226089090658467876) (lf 109960357789828)) (node (lf 64324987297813) (lf 105558351282192) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 9150485886046581620800) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040911023) (lf 882795696045457444) (lf 16040911023) (lf 16040911023))) (node (node (lf 3556941843) (lf 819741998096760862) (lf 9076843027138708570180) (lf 3556941843)) (node (lf 8120639541) (lf 864777995108745246) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 9150548947436481200212) (lf 135804116164759) (lf 135804116164759)) (node (lf 1117028513516142806) (lf 1108013060809736296) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 303139) (lf 900825483422752832) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 9298077842039919706156) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338127) (lf 1130504671606538262) (lf 6510338127) (lf 6510338127)) (node (lf 3318163) (lf 6789140487533087719438) (lf 3318163) (lf 3318163))) (node (node (lf 90671650296583557193433100) (lf 1117010363385823299) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 7527136372163099492404) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 1130538760359821392) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 747680004737122326) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 9076689879462610255894) (lf 1138823)) (node (lf 61026184060967) (lf 918821190502694928) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 8265096207105371308084) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 891789701160681484) (lf 1908841) (lf 1908841))) (node (node (lf 11610988677) (lf 3375485) (lf 936839987864404006) (lf 11610988677)) (node (lf 1499191) (lf 963886874261880848) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 9150593972437638709312) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 114358336749616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 783720904101576748) (lf 9076861061328427384936) (lf 118209782145171)) (node (lf 1548459) (lf 1134993975838097438) (lf 1548459) (lf 1548459)) (node (lf 66526963769417) (lf 9127526427) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121032793) (lf 6125057699778824273932) (lf 8121032793) (lf 8121032793))) (node (node (lf 8412526040113556504708) (lf 109956397858883) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 7084369475098456277038) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958095056) (lf 1130534359494672422) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490073) (lf 1071934784022118414) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 882795691481890852) (lf 10000343173)) (node (lf 1071952929991475342) (lf 864786790262095888) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323533) (lf 9298023804341949300790) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 1044913188003184654) (lf 15906726059) (lf 15906726059))) (node (node (lf 81605370651179753903570950) (lf 95668450738192) (lf 1107994367903711280) (lf 81605370651179753903570950)) (node (lf 135802102669479) (lf 8264916051025648255006) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319253) (lf 9150593976835685220424) (lf 134704470319253) (lf 134704470319253)) (node (lf 134706483601589) (lf 891820487486259268) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 153937533648916) (lf 95668451000366) (lf 153937533648916) (lf 153937533648916)) (node (lf 12953559213) (lf 9150368781461153497132) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 1130533258238197772) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 7231952416195958210572) (lf 2056427) (lf 2056427))) (node (node (lf 7046750245) (lf 1008918479804039244) (lf 7046750245) (lf 7046750245)) (node (lf 98531217821732469624815622) (lf 7822320302841473335342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1130517868027969592) (lf 1990887) (lf 1990887)) (node (lf 3457321) (lf 9076861011850404134926) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 7305793448880598712356) (lf 9597689991)) (node (lf 3557187603) (lf 1116991671687872528) (lf 3557187603) (lf 3557187603)) (node (lf 100948774286038799349235726) (lf 8265096208204882935862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484301) (lf 82472499281942) (lf 16980484301) (lf 16980484301))) (node (node (lf 1225023080250851340) (lf 123158389325840) (lf 9076734934150581715000) (lf 1225023080250851340)) (node (lf 35737953558581) (lf 9150395795362336374814) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003847) (lf 9298167931624653324364) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 1044949471886901328) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960982613777399822) (lf 1116991674574110772) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516151) (lf 864785691690139692) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 1130537656418992142) (lf 15101305045) (lf 15101305045)) (node (lf 1024065) (lf 666610813397794830) (lf 1024065) (lf 1024065))) (node (node (lf 11745468587) (lf 963886881576763476) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 9150548926545760272430) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 108857557303323) (lf 6778560549) (lf 6778560549)) (node (lf 3506485) (lf 9076861015148939018260) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13422895236) (lf 3244397) (lf 1071946878650351652) (lf 13422895236)) (node (lf 93091568025198314593222676) (lf 1116998268757737488) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553310987325458780586000) (lf 7896125303430559924288) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040927441) (lf 1044925282631090212) (lf 16040927441) (lf 16040927441))) (node (node (lf 14295408787) (lf 900827138461597726) (lf 9076734941847163109446) (lf 14295408787)) (node (lf 106115288719541) (lf 9150449838557864919070) (lf 106115288719541) (lf 106115288719541)) (node (lf 999917328870719638) (lf 9298276022413756923988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1117028512710705334) (lf 5534662810227242549260) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1351843) (lf 105564055650368) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1135001672419491884) (lf 565315) (lf 565315)) (node (lf 778327) (lf 1130537656955863062) (lf 778327) (lf 778327)) (node (lf 3514795) (lf 738668410120208398) (lf 3514795) (lf 3514795))) (node (node (lf 90673421238059478307602444) (lf 1135024766928781398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249747652) (lf 8265006135112823734324) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927751) (lf 138005219033176) (lf 7449927751) (lf 7449927751)) (node (lf 3473729) (lf 828744798566744086) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 1071939182068957206) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 1008893184392282128) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 9150548929844295155764) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712016103) (lf 1098955284020101132) (lf 16712016103) (lf 16712016103))) (node (node (lf 918828891447050372) (lf 3473789) (lf 9076861025044543668262) (lf 918828891447050372)) (node (lf 65424633258007) (lf 1008923970718318608) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610181) (lf 8265060189303468556360) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 130851011412016) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782145159) (lf 900827139401121836) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 9298113863140357341214) (lf 2056383) (lf 2056383)) (node (lf 103972048137830297584173128) (lf 138004682309742) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775554793) (lf 7305649320498383061004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88859811120685952352403462) (lf 1008916274136809539) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 7822239238048180518958) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 138001057775664) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 828740402667782158) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 1044925280483147812) (lf 11074117765)) (node (lf 3288719405) (lf 954858784151683088) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 7896107283534492270646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1107963582786486286) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 105557613084688) (lf 134148203937840) (lf 96217938911371)) (node (lf 135801968418967) (lf 7379481342685233922078) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364932) (lf 963882476215320652) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205973) (lf 1062957273326649412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 253979) (lf 1116988376039227438) (lf 253979) (lf 253979)) (node (lf 1548469) (lf 7896017206044386557996) (lf 1548469) (lf 1548469)) (node (lf 2056415) (lf 1130485979371716622) (lf 2056415) (lf 2056415)) (node (lf 14020088509751603462204) (lf 9076626823570268815372) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3825606693) (lf 1135019269370642508) (lf 3825606693) (lf 3825606693)) (node (lf 127008023044231) (lf 7822338317239982850094) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 1130534360702631992) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 8559964871516177481748) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 9076680879959936892964) (lf 10134610055)) (node (lf 12282405043) (lf 918834384642424848) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 9150593966940080570422) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 936831194992607254) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 138546787147792) (lf 7674737355146901635140) (lf 1204243)) (node (lf 4362543159) (lf 7527091324072197799966) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151174) (lf 1135023662652096590) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113038991888536552793096246) (lf 1107999866670202960) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12819095695) (lf 963870386754863158) (lf 12819095695) (lf 12819095695)) (node (lf 12953575607) (lf 9150449846254446313516) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 1130504671472320532) (lf 14832804045) (lf 14832804045)) (node (lf 8389599329) (lf 675618012652552206) (lf 8389599329) (lf 8389599329))) (node (node (lf 15772016811) (lf 1117009266760155220) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 9298276001523035996206) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 7231862349700968775702) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624254603) (lf 3482023) (lf 9076897052742051069988) (lf 13624254603)) (node (lf 103916265447589) (lf 1008916274136809488) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 954868679756595264) (lf 123709085556937) (lf 123709085556937)) (node (lf 130857723298000) (lf 91268592304166) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 954862087049461892) (lf 954852741804097566) (lf 1107994367903858758) (lf 954862087049461892)) (node (lf 105565532897460) (lf 9150485867354883948574) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798001593970114710) (lf 9298276029010826690656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 7305550241306580729868) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1351717) (lf 963875884313002048) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 9298113870836938735660) (lf 1614019) (lf 1614019)) (node (lf 778271) (lf 1130531060825522212) (lf 778271) (lf 778271)) (node (lf 3162383) (lf 9002749776382260445198) (lf 3162383) (lf 3162383))) (node (node (lf 130304812884133) (lf 1135030259721961507) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747592) (lf 8265042163909842763828) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 6912794663) (lf 1130538761970434152) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 1044917583901753366) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 7674674279463350894614) (lf 90119)) (node (lf 1062952877763674252) (lf 1135043453861691459) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 8265060178308352278580) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1130538762775740532) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740152582155) (lf 3162487) (lf 91265371078694) (lf 24740152582155)) (node (lf 134702322458773) (lf 1117004865827602448) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 7896161332227578953792) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 91268592631846) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691241495) (lf 1008893184392585246) (lf 9003056057440805912656) (lf 3691241495)) (node (lf 499763) (lf 8265060166213724373022) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 137999850471462) (lf 5973401673) (lf 5973401673)) (node (lf 66528440295513) (lf 6051207673089068548108) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99517413499013) (lf 1116998268757762112) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 9298167914032467279916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1130504672680280102) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 828740400520232974) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 7231871364596804927524) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 819749693805658128) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082829) (lf 7379562420672666271798) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 747675612596191246) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43431850270727) (lf 3441023) (lf 1044936275599491120) (lf 43431850270727)) (node (lf 93696104703966975552176150) (lf 1135043453861691408) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 1117002666804363336) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187077582389300) (lf 936849886690279480) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 963870386419851398) (lf 1135001675037114412) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575925) (lf 9298167906335885885470) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 1130493675819008012) (lf 778323) (lf 778323)) (node (lf 1121531563521933496) (lf 9076536751577721241612) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 819750800901554310) (lf 1135017070347386952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 864786791201767470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 138004279394352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 9076689875064563744782) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3211609) (lf 7305739405685070168100) (lf 1105927)) (node (lf 35737416622097) (lf 819754091852234768) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523139655) (lf 7896125297933001785398) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484331) (lf 936830095480979476) (lf 16980484331) (lf 16980484331))) (node (node (lf 95668115988618) (lf 112155286855696) (lf 882806687940509752) (lf 95668115988618)) (node (lf 7010591510958326464662) (lf 9150368773764572102686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 8265096220299510841420) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664330421) (lf 108860778676294) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1548429) (lf 900827139937992756) (lf 1548429) (lf 1548429)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1130504671069667342) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 936825694213242892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1333122668064800806) (lf 123151745400899) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 1035945575395639430) (lf 1008901980485697582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 138001863344196) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 9076536755975767752724) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 8781541981979301953572) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 1135007169977434128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 7822320312737077985344) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449731119) (lf 747687707224096804) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 810737553727979550) (lf 1062957271447437380) (lf 12013723795)) (node (lf 4362543157) (lf 9297978755151535980574) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 1135030259721961550) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775308983) (lf 135249057988696) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15101075615) (lf 1135007172595253302) (lf 15101075615) (lf 15101075615)) (node (lf 12819226783) (lf 7822338316140471222316) (lf 12819226783) (lf 12819226783)) (node (lf 2072797) (lf 1130533258775068692) (lf 2072797) (lf 2072797)) (node (lf 3195139) (lf 9076473702282449567758) (lf 3195139) (lf 3195139))) (node (node (lf 59926672416805) (lf 1008923970718318659) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 9150404814656219037748) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 1130533262801600592) (lf 16443547813) (lf 16443547813)) (node (lf 3473723) (lf 8781388851895389683734) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 7674737329858134196246) (lf 1204357)) (node (lf 26941189349415) (lf 810734797835190288) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162635) (lf 1008905279020580916) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781927) (lf 76974941143052) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988683) (lf 3449251) (lf 7305739406784581795878) (lf 11610988683)) (node (lf 9002839869819446395028) (lf 123151745400848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 8265105220901695832128) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 101164197019696) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 1134996726899245086) (lf 1108013059601662040) (lf 47832447049751)) (node (lf 11584834534455200006170) (lf 963857187447881758) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 66526426865737) (lf 138001863737412) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131097) (lf 7674521151578461880332) (lf 8121131097) (lf 8121131097))) (node (node (lf 1026919682631049378) (lf 1135014321366990912) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926090784102505085681668) (lf 8264952088618760306734) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600517712) (lf 137999850078246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375385) (lf 78071231545358) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 8560036937906308562980) (lf 4630618117)) (node (lf 131404458745999) (lf 1008900880973791248) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 7896071254737473241142) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164705535279146) (lf 891790800672309262) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 25840603750411) (lf 89620801110032) (lf 107758045659184) (lf 25840603750411)) (node (lf 105015777091751) (lf 7527046288075924013086) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400518164) (lf 9298113886230101524552) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641320629) (lf 1071957875511640120) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5973155863) (lf 819750800632234030) (lf 5973155863) (lf 5973155863)) (node (lf 8389107765) (lf 783720898397323308) (lf 8389107765) (lf 8389107765)) (node (lf 12765570287955020955674) (lf 1130512367516958732) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 136905574121656) (lf 891789696731316236) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 8486322024707295297670) (lf 954875276826345539) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848834) (lf 9150449847353957941294) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876163) (lf 138005219033136) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 1071934784022446094) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 8707691955289546227748) (lf 2617434119)) (node (lf 4362477585) (lf 954862082686615568) (lf 4362477585) (lf 4362477585)) (node (lf 43435743043599) (lf 1008906378532208694) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484325) (lf 1107966881321369620) (lf 16980484325) (lf 16980484325))) (node (node (lf 44533509398543) (lf 117653516083216) (lf 8560181064089500958776) (lf 44533509398543)) (node (lf 9076653869361651826838) (lf 7822230222052832739358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 9150548943038434689100) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298262528114529304756) (lf 1098987169857306694) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551816850382935736334) (lf 1008905283517022260) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 532543) (lf 9297978762848117375020) (lf 532543) (lf 532543)) (node (lf 6241820749) (lf 1130531059349127182) (lf 6241820749) (lf 6241820749)) (node (lf 1720439936224313406) (lf 9076861010750892507148) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 3020251147) (lf 138546787237955) (lf 3020251147) (lf 3020251147)) (node (lf 57729259987013) (lf 9150539919346505515054) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1130537660042870852) (lf 7852630117) (lf 7852630117)) (node (lf 3391797) (lf 882786896731209748) (lf 3391797) (lf 3391797)))) (node (node (node (lf 109960357789828) (lf 3211625) (lf 9002947946860493013028) (lf 109960357789828)) (node (lf 93089501971846011145191444) (lf 954868679756480528) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395921) (lf 9298059838636526469184) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407344877742) (lf 891802895300214820) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3556941829) (lf 864780749256523806) (lf 9076861041537218084932) (lf 3556941829)) (node (lf 532537) (lf 7822284265248361283614) (lf 532537) (lf 532537)) (node (lf 135804653068487) (lf 9298122900026426048596) (lf 135804653068487) (lf 135804653068487)) (node (lf 1117028513516142774) (lf 1071986462813962348) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 12953575609) (lf 963864884029276204) (lf 12953575609) (lf 12953575609)) (node (lf 794719) (lf 1130511268676403222) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 7231862345302922264590) (lf 3326211) (lf 3326211))) (node (node (lf 90673421238059478307651620) (lf 1117010368419266646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455598217) (lf 864790089736650804) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 138004279394392) (lf 7986815079) (lf 7986815079)) (node (lf 3375425) (lf 6789149499130388987926) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 936831191771381782) (lf 1204359)) (node (lf 61026184060943) (lf 86866653331472) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 9150539922645040398388) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047258185) (lf 936825697434468364) (lf 7047258185) (lf 7047258185))) (node (node (lf 13758472325) (lf 3391869) (lf 8560226090190170095654) (lf 13758472325)) (node (lf 31339772698647) (lf 1008922871206674448) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 9298167925027583557696) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 9127526448) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 810742501865848876) (lf 9076897090125446414440) (lf 100615985488007)) (node (lf 2056381) (lf 7896161313535881281566) (lf 2056381) (lf 2056381)) (node (lf 6510288969) (lf 16845439064) (lf 6510288969) (lf 6510288969)) (node (lf 8121032761) (lf 738667307924226060) (lf 8121032761) (lf 8121032761))) (node (node (lf 1368103) (lf 109964249645128) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 7379517380278345973806) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 1130537658029604902) (lf 843877) (lf 843877)) (node (lf 3522841) (lf 1098956382188994574) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 891802890870849572) (lf 11074084997)) (node (lf 1071961176664260750) (lf 900815587817930768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960629957) (lf 7527172402059630149686) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 1062927586512699406) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723237347941498886) (lf 98966985670672) (lf 114355115524144) (lf 81605370723237347941498886)) (node (lf 135802102669463) (lf 9150359766565317345310) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 9298167929425630068808) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028069) (lf 936856483760046148) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1261056277933637652) (lf 954870335063883822) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1581245) (lf 9297942734051098345516) (lf 1581245) (lf 1581245)) (node (lf 2056413) (lf 1130534357749841932) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 7674674273965792755724) (lf 2072701) (lf 2072701))) (node (node (lf 3825606695) (lf 1117004868713644108) (lf 3825606695) (lf 3825606695)) (node (lf 127008023060679) (lf 8265042160611307880494) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 138001058037816) (lf 1892547) (lf 1892547)) (node (lf 3375405) (lf 675621311187435540) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 7674728330355460833316) (lf 10134560903)) (node (lf 7717953587) (lf 1135006070465789968) (lf 7717953587) (lf 7717953587)) (node (lf 100949364644900102929465358) (lf 9298113876334496874550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484269) (lf 828744803935518742) (lf 16980484269) (lf 16980484269))) (node (node (lf 10035389090457605750796) (lf 136350381572112) (lf 1044936275599753272) (lf 10035389090457605750796)) (node (lf 3825655861) (lf 9297969747952281223198) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 9298276018015710412876) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440148023) (lf 1062963870396416080) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86441664369572064459407374) (lf 1135006073083625524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 7822284272944942678060) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 1130538755930636302) (lf 15101305037) (lf 15101305037)) (node (lf 991329) (lf 6789068429939049660430) (lf 991329) (lf 991329))) (node (node (lf 11611234443) (lf 1008922875703066708) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 9298122879135705120814) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906709733) (lf 138001997561926) (lf 15906709733) (lf 15906709733)) (node (lf 3522869) (lf 6125057705276382412822) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1006739467) (lf 3260781) (lf 1107975676206186532) (lf 1006739467)) (node (lf 101716973740197) (lf 1135012667535654928) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396576851988690042896) (lf 8265060184905422045248) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906709713) (lf 1062939681140604964) (lf 15906709713) (lf 15906709713))) (node (node (lf 12147925125) (lf 918821190502998046) (lf 1044943972181147718) (lf 12147925125)) (node (lf 136901614297269) (lf 9298023791147809767454) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553951382) (lf 9150593984532266614870) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1112522164304265398) (lf 6051171644292049518604) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368227) (lf 105558351306816) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 7896161321232462676012) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 1130494776941264932) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 8560027918612425900046) (lf 3547567) (lf 3547567))) (node (node (lf 95119232770189) (lf 1117015863829921888) (lf 95119232770189) (lf 95119232770189)) (node (lf 936859236700815496) (lf 9150449850652492824628) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927719) (lf 1130533264412213352) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 891795194289455126) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 9076843001849941131286) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 1116979577059786768) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 9298122882434240004148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 1107962483274858508) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 3506557) (lf 9076897053841562697766) (lf 1171471)) (node (lf 65424633159703) (lf 1117010363385823248) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 9150503904843137646664) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867061) (lf 134149546344496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 819742003734659206) (lf 1008900885470511148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466539) (lf 8265105202209998159902) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 138005084962932) (lf 778333) (lf 778333)) (node (lf 136905775554745) (lf 7674584201973245181964) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100617059360903) (lf 1008916280780783688) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377182341) (lf 8264961095818015064110) (lf 125908377182341) (lf 125908377182341)) (node (lf 843843) (lf 138001863180336) (lf 843843) (lf 843843)) (node (lf 3473695) (lf 8560117990604973473806) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 1062939679261065252) (lf 13221601413)) (node (lf 35737416622125) (lf 963865983540641808) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707800064226900869260) (lf 8265042165009354391606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478765) (lf 675621317093015572) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911367) (lf 109962102112272) (lf 135247849783344) (lf 96217938911367)) (node (lf 105015642742935) (lf 7527055295275178770462) (lf 105015642742935) (lf 105015642742935)) (node (lf 990909030104334484) (lf 1008918473160114252) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641205941) (lf 1071964472581406788) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 221203) (lf 1135002774548742190) (lf 221203) (lf 221203)) (node (lf 16980091061) (lf 8264952087519248678956) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 1130493675953225742) (lf 1728715) (lf 1728715)) (node (lf 1139548161054703836) (lf 882782498684698636) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7046832165) (lf 116553870327875) (lf 7046832165) (lf 7046832165)) (node (lf 1035945575462789314) (lf 8265060175009817395246) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 1130537659237564472) (lf 1925283) (lf 1925283)) (node (lf 3506477) (lf 6125057704176870785044) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 7674737337554715590692) (lf 11208351879)) (node (lf 12148170899) (lf 954863182198259728) (lf 12148170899) (lf 12148170899)) (node (lf 44535523156041) (lf 9298167919530025418806) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 82472499609622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 82814444134824463330082835) (lf 138551552344080) (lf 891820484265033796) (lf 82814444134824463330082835)) (node (lf 4362543159) (lf 819741998834958366) (lf 4362543159) (lf 4362543159)) (node (lf 103366625961301253300994070) (lf 1008923970718318670) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775538391) (lf 127552476479576) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14966579343) (lf 1008906383028650038) (lf 14966579343) (lf 14966579343)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 1130512368053829652) (lf 16980353237) (lf 16980353237)) (node (lf 8389599297) (lf 6789077437138304417806) (lf 8389599297) (lf 8389599297))) (node (node (lf 8633859947400709554314) (lf 1117009268907638868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460473106039095364) (lf 7084369478396991160372) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16443613413) (lf 1130537660177088582) (lf 16443613413) (lf 16443613413)) (node (lf 3522871) (lf 7305649325995941199894) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11476787339) (lf 3195253) (lf 828753594659766310) (lf 11476787339)) (node (lf 134702859493557) (lf 1117002666804314128) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 963875879145553984) (lf 14027432137) (lf 14027432137)) (node (lf 15973843152) (lf 828753600028540966) (lf 15973843152) (lf 15973843152))) (node (node (lf 1237015) (lf 954849988058832926) (lf 9076843028238220197958) (lf 1237015)) (node (lf 1116998273120780468) (lf 9298059819944828796958) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 48934106603593) (lf 137998105640972) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440393817) (lf 639588118806249484) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3557138469) (lf 1008911880586788928) (lf 3557138469) (lf 3557138469)) (node (lf 1630403) (lf 8265105209906579554348) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 1130533259848810532) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 9076536752677232869390) (lf 3211535) (lf 3211535))) (node (node (lf 130303739076749) (lf 1135030262339436640) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 9150485879449511854132) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040927463) (lf 1130534364192292972) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 1098960780235505686) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 828744800714293270) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 1135043458626453624) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 9150503893848021368884) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 639588122027474956) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582149) (lf 3252619) (lf 1044926379994775590) (lf 24740152582149)) (node (lf 6936804533563976614036) (lf 1135019264605519888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 8265096213702441074752) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1044926382142717990) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838725143) (lf 1008913529518686238) (lf 9076843033735778336848) (lf 5838725143)) (node (lf 499755) (lf 9150503881753393463326) (lf 499755) (lf 499755)) (node (lf 8120901719) (lf 9127198747) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295481) (lf 675616913140924428) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125906229502117) (lf 1116999922857476160) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 9298276000423524368428) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338137) (lf 1130511269750145062) (lf 6510338137) (lf 6510338137)) (node (lf 3490065) (lf 882783596853985294) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3539279) (lf 7305658340891777351716) (lf 1089541)) (node (lf 131403384971407) (lf 864785690750451728) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 7527136373262611120182) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016073) (lf 78074452770830) (lf 16712016073) (lf 16712016073))) (node (node (lf 25840603766799) (lf 3473791) (lf 1062950674377408560) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 6641602572536254922782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 1135017065582280776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434528969722038816768052) (lf 101164197281848) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7896026205551422750854) (lf 1135001672419401772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 9298275992726942973982) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 1130494775330652172) (lf 778315) (lf 778315)) (node (lf 136905708437688) (lf 747674507178983436) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1035927981531652258) (lf 112155421147203) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172895966150788) (lf 7822284274044454305838) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 138004547862576) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 936826793724870670) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3277145) (lf 7674674287159932289060) (lf 1543626759)) (node (lf 4362477613) (lf 864790088797028368) (lf 4362477613) (lf 4362477613)) (node (lf 61028331806791) (lf 8265060179407863906358) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726093) (lf 81372987981844) (lf 15906726093) (lf 15906726093))) (node (node (lf 95668115988614) (lf 112163272884240) (lf 8707746009480191049784) (lf 95668115988614)) (node (lf 9076653869361651925158) (lf 9297942726354516951070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9150539935839179931724) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 1044943974328762438) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1810573) (lf 918833290969448500) (lf 1810573) (lf 1810573)) (node (lf 4362592311) (lf 7527091331768779194412) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 1130511268139532302) (lf 6510321749) (lf 6510321749)) (node (lf 974959) (lf 1062926485121859596) (lf 974959) (lf 974959))) (node (node (lf 1333122668064800804) (lf 136347495546947) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 1646665) (lf 1116988373153202222) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1130531062973005892) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 747678905225494548) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 9076689887159191650340) (lf 7305658333200028598407)) (node (lf 1482805) (lf 900825483422728208) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 7896107289032050409536) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503516619794991923246) (lf 90169080676388) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 945853788350218387) (lf 810734798842003486) (lf 1071964470836396100) (lf 945853788350218387)) (node (lf 466997) (lf 7379562407478526738462) (lf 466997) (lf 466997)) (node (lf 135804116164807) (lf 1135043453861691470) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805995245751) (lf 1062977064535949416) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1843393) (lf 1135014320695902262) (lf 1843393) (lf 1843393)) (node (lf 1581121) (lf 8265060173910305767468) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1130537656821645332) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 6125057700878335901710) (lf 3219847) (lf 3219847))) (node (node (lf 59926672416781) (lf 1008923977362178134) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 9297978767246163886132) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 1130534362313244752) (lf 15369543845) (lf 15369543845)) (node (lf 3506491) (lf 9002749780780306956310) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 891795195497594902) (lf 1335429)) (node (lf 26941189349391) (lf 819741997224149008) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162629) (lf 1116991671688085556) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 828739306377379852) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472331) (lf 3187075) (lf 828753596807315494) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 136347495546896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 9150548936441364922432) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 107761266884656) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488019) (lf 1134993975838007326) (lf 1108015258624950360) (lf 100615985488019)) (node (lf 1564861) (lf 1008893184392675358) (lf 1564861) (lf 1564861)) (node (lf 5973385289) (lf 138001997955142) (lf 5973385289) (lf 5973385289)) (node (lf 8121131065) (lf 675616915825278988) (lf 8121131065) (lf 8121131065))) (node (node (lf 1026915284114751620) (lf 918844280247222339) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 9150395804158429397038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321425) (lf 1130531060959739942) (lf 15101321425) (lf 15101321425)) (node (lf 3424537) (lf 1044913185855242254) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 8781397866791225835556) (lf 4630683653)) (node (lf 855780147877691534) (lf 1116987273641295888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 8265006136212335362102) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 936826796946096142) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 86865915133968) (lf 936857579513495600) (lf 43433863667727)) (node (lf 135802505339063) (lf 7822194193255813709854) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470319301) (lf 8265105225299742343240) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 1098979473275912248) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5973155861) (lf 864786796906020910) (lf 5973155861) (lf 5973155861)) (node (lf 8389107757) (lf 7822203208151649861676) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 1130517865075179532) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 76971719917580) (lf 2072827) (lf 2072827))) (node (node (lf 3288653861) (lf 963882476215304259) (lf 3288653861) (lf 3288653861)) (node (lf 98530627489893313900199942) (lf 9298023799943902789678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876131) (lf 1130511270958104632) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 1098956382189322254) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3473755) (lf 8781478931584518651940) (lf 4764917767)) (node (lf 1466419) (lf 963869282075574288) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 1116992771199713334) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676941) (lf 738672811387944982) (lf 15906676941) (lf 15906676941))) (node (node (lf 44533509398541) (lf 123156241842192) (lf 9076689898154307928120) (lf 44533509398541)) (node (lf 9076653868811560468630) (lf 7896017198347805163550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 9298122895628379537484) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1107994369112064070) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 1008905279020490804) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 7379562415175108132908) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1130533258372415502) (lf 8389369941) (lf 8389369941)) (node (lf 1024121) (lf 5534689832924518449166) (lf 1024121) (lf 1024121))) (node (node (lf 7181017131) (lf 138551552344142) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852103) (lf 9298113871936450363438) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 1130538759554515012) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 1071938082557329428) (lf 3424565) (lf 3424565)))) (node (node (node (lf 109960357789828) (lf 3309929) (lf 9076734923155465437220) (lf 109960357789828)) (node (lf 93091568025198314593337380) (lf 963875879145439248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750363153) (lf 918839882334961728) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960233) (lf 936838891574001700) (lf 16040960233) (lf 16040960233))) (node (node (lf 5704687637) (lf 864777994370547742) (lf 936857580050448454) (lf 5704687637)) (node (lf 8120705081) (lf 7896071241543333707806) (lf 8120705081) (lf 8120705081)) (node (lf 135804116066455) (lf 9150593983432754987092) (lf 135804116066455) (lf 135804116066455)) (node (lf 1117028513516011702) (lf 1108015259832991852) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 352291) (lf 918839882200670272) (lf 352291) (lf 352291)) (node (lf 12953559225) (lf 1008900880974069804) (lf 12953559225) (lf 12953559225)) (node (lf 6510338079) (lf 1130517865746268182) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 7305649321597894688782) (lf 3449251) (lf 3449251))) (node (node (lf 90673421184014633310388236) (lf 1135024764781297750) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595131529) (lf 7822284277342989189172) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 138004547862616) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 8560036930209727168534) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 9076734915458884042774) (lf 1335431)) (node (lf 61026049777679) (lf 954849988058529808) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 9298113875234985246772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121032777) (lf 76974941470732) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552835717) (lf 3416479) (lf 9002947947960004640806) (lf 112711552835717)) (node (lf 65424767508519) (lf 1117009263874179088) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 9298276011418640646208) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867123) (lf 127552476479536) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118208171532423) (lf 819749701120606252) (lf 9076897092324469669996) (lf 118208171532423)) (node (lf 1564851) (lf 8265096195010743402526) (lf 1564851) (lf 1564851)) (node (lf 8120967257) (lf 138004279656552) (lf 8120967257) (lf 8120967257)) (node (lf 8120901689) (lf 6789140486433576091660) (lf 8120901689) (lf 8120901689))) (node (node (lf 3691372583) (lf 954873077803057219) (lf 3691372583) (lf 3691372583)) (node (lf 112713432342661) (lf 7527091332868290822190) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 1130538757541249062) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 1107963581577953294) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 936838887815643172) (lf 13221568645)) (node (lf 1071961176664227982) (lf 918829986595848208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 900819986267308086) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 1071934785767456782) (lf 16040943787) (lf 16040943787))) (node (node (lf 81605370723245044590043146) (lf 100066497314832) (lf 1044949469739221040) (lf 81605370723245044590043146)) (node (lf 100617327796375) (lf 9297933719155262193694) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 9298276015816687157320) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028053) (lf 107761267048516) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 153937533927446) (lf 1008901984982138926) (lf 153937533927446) (lf 153937533927446)) (node (lf 16980123837) (lf 7084360466799689891884) (lf 16980123837) (lf 16980123837)) (node (lf 1827027) (lf 1130537656284774412) (lf 1827027) (lf 1827027)) (node (lf 8389566573) (lf 828739303156154380) (lf 8389566573) (lf 8389566573))) (node (node (lf 7046832167) (lf 1117004865827602499) (lf 7046832167) (lf 7046832167)) (node (lf 118210990497927) (lf 9298059828740921819182) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 1130531062167699512) (lf 1892515) (lf 1892515)) (node (lf 3391789) (lf 7305586274501646270484) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 882795692824231972) (lf 11208302727)) (node (lf 3691405331) (lf 864791188308672528) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644900102929432590) (lf 8265105215404137693238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906480301) (lf 882787999464062998) (lf 15906480301) (lf 15906480301))) (node (node (lf 1225023082331250702) (lf 136347495456784) (lf 1107986671322464312) (lf 1225023082331250702)) (node (lf 3825655861) (lf 7084369466302363254814) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 963886874261880910) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986798647) (lf 1071971069651173456) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671546511) (lf 1135014320561684532) (lf 10671546511) (lf 10671546511)) (node (lf 516143) (lf 7896071249239915102252) (lf 516143) (lf 516143)) (node (lf 16980386013) (lf 1130485979774369812) (lf 16980386013) (lf 16980386013)) (node (lf 991297) (lf 666610816082149390) (lf 991297) (lf 991297))) (node (node (lf 15772000427) (lf 1008922871206674499) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 9150593962542034059310) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1130531063107223622) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 738672805482364950) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597722763) (lf 3285391) (lf 8781695104366632828964) (lf 9597722763)) (node (lf 134702591025331) (lf 109956397858832) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644407632502259728) (lf 9150503900445091135552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 130857723298000) (lf 1098968478159634468) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14295408773) (lf 89620801503262) (lf 1062958370959065158) (lf 14295408773)) (node (lf 136902151184567) (lf 7822320294045380313118) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108003719927611542) (lf 9298167937122211463254) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 6789041407241773760524) (lf 2039929) (lf 2039929))) (node (node (lf 1400995) (lf 954868685058244672) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 8265096202707324796972) (lf 614467) (lf 614467)) (node (lf 778319) (lf 137999715532836) (lf 778319) (lf 778319)) (node (lf 3195149) (lf 8707601871202370748430) (lf 3195149) (lf 3195149))) (node (node (lf 130303739125925) (lf 1117015860944044099) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 9298023803242437673012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798663) (lf 1130534363923857512) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 936831191234248726) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 9076861016248450646038) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 1134993975837704208) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939107644646129676) (lf 9150593965840568942644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835915977) (lf 666610819303374862) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 25839664226315) (lf 3359103) (lf 891813885987192880) (lf 25839664226315)) (node (lf 93694038668630720082395158) (lf 1135024762163740688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610133) (lf 9298077857433082495048) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305913909) (lf 135249057988656) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963857191810515078) (lf 1008900880973979692) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056371) (lf 9150548917749667250206) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 138005219180662) (lf 761939) (lf 761939)) (node (lf 136905775456441) (lf 738667310608580620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 127005875364007) (lf 1117002666804314179) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 9297978763947629002798) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843811) (lf 138001997414448) (lf 843811) (lf 843811)) (node (lf 3490079) (lf 9076626824669780443150) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 1071946878650023972) (lf 11074183301)) (node (lf 26941189365777) (lf 1008901980485435408) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132620) (lf 9150485880549023481910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 81372987654164) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 109955995164688) (lf 1108015258624950320) (lf 783713206178758790)) (node (lf 135802505322663) (lf 7822203200455068467230) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364884) (lf 1117004865827618892) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641074869) (lf 1098986070345678916) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1220749) (lf 1135014320159031342) (lf 1220749) (lf 1220749)) (node (lf 1548461) (lf 9150395803058917769260) (lf 1548461) (lf 1548461)) (node (lf 2056403) (lf 1130494775464869902) (lf 2056403) (lf 2056403)) (node (lf 1139548161054703804) (lf 7674737324360576057356) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7046897701) (lf 116561319460942) (lf 7046897701) (lf 7046897701)) (node (lf 963880284776317062) (lf 9150503890549486485550) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 1130512371275055172) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 738671705970737172) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 891802892078989348) (lf 13355835527)) (node (lf 16308936883) (lf 963870381587218448) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412365) (lf 9298276005921082507318) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1044917586049695766) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 774708756708950046) (lf 9076689904751377694788) (lf 10134659219)) (node (lf 466999) (lf 7822239229252087496734) (lf 466999) (lf 466999)) (node (lf 103367511432038939215151126) (lf 1117010363385823310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538359) (lf 129751499767896) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 999903581552427150) (lf 1008906378532118582) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575583) (lf 8265042159511796252716) (lf 12953575583) (lf 12953575583)) (node (lf 1810645) (lf 1130517865612050452) (lf 1810645) (lf 1810645)) (node (lf 8389402689) (lf 7305586271203111387150) (lf 8389402689) (lf 8389402689))) (node (node (lf 1417261) (lf 1135023665269669972) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 7379517383576880857140) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 1130538759688732742) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 7674584207470803320854) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624270987) (lf 3228021) (lf 882796790993518630) (lf 13624270987)) (node (lf 101716973625493) (lf 1135017065582231568) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 1008911876090347584) (lf 15101206733) (lf 15101206733)) (node (lf 15973810384) (lf 882796795557085222) (lf 15973810384) (lf 15973810384))) (node (node (lf 2080563219) (lf 963859941058854942) (lf 9076861042636729712710) (lf 2080563219)) (node (lf 136351858475188) (lf 918821190637289502) (lf 136351858475188) (lf 136351858475188)) (node (lf 5973401685) (lf 137998239858702) (lf 5973401685) (lf 5973401685)) (node (lf 8121147497) (lf 8559928838321111941132) (lf 8121147497) (lf 8121147497))) (node (node (lf 3020201989) (lf 1008911876090257472) (lf 3020201989) (lf 3020201989)) (node (lf 1663171) (lf 9150548925446248644652) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 1130534359360454692) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 747675606690611214) (lf 3244303) (lf 3244303))) (node (node (lf 846771849111306380) (lf 1135030259721961539) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 9298059832039456702516) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1130537662727225452) (lf 16577798375) (lf 16577798375)) (node (lf 3227973) (lf 1107967979624464406) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1106053) (lf 3227975) (lf 8560117995003019984918) (lf 1106053)) (node (lf 1062952877763625100) (lf 774706000279355408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 9298077846437966217268) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 666609719791747084) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3277175) (lf 1098969576328527910) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 116553870327824) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151123) (lf 9150539929242110165056) (lf 5839151123) (lf 5839151123)) (node (lf 16443662547) (lf 1062940780652232742) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 1116982328389730334) (lf 9076861048134287851600) (lf 5838921751)) (node (lf 516147) (lf 9298077834343338311710) (lf 516147) (lf 516147)) (node (lf 53332287332425) (lf 16845439024) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440164409) (lf 6789077436038792790028) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 125905692565637) (lf 1135012670153392192) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412128261) (lf 7084360467899201519662) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510321745) (lf 1130512369261789222) (lf 6510321745) (lf 6510321745)) (node (lf 3522833) (lf 891790796242944014) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 7674593222366639472676) (lf 1409392645)) (node (lf 131404458746023) (lf 954857684640038928) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 864791189248278582) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020816129425608) (lf 828740405889007630) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 43432789811215) (lf 3506559) (lf 1071957873766367280) (lf 43432789811215)) (node (lf 101717107957927) (lf 7084324430306089467934) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974708232082422267924) (lf 7896161336625625464904) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104933028083) (lf 1044936277747367992) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3825393685) (lf 1135014320024813612) (lf 3825393685) (lf 3825393685)) (node (lf 8389140541) (lf 7084333445201925619756) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 137998104920076) (lf 680011) (lf 680011)) (node (lf 1121531563521933496) (lf 8707610877302113878028) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1035923583015338118) (lf 112163272900684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 7896071250339426730030) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 138004682096688) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 9076734911060837531662) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 828752497295687716) (lf 2617368583)) (node (lf 3288702993) (lf 900818886352863248) (lf 3288702993) (lf 3288702993)) (node (lf 44535523106831) (lf 9150503894947532996662) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726061) (lf 1062930885047582740) (lf 15906726061) (lf 15906726061))) (node (node (lf 26939175854093) (lf 10939383824) (lf 7674737348549831868472) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 7084360459103108497438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 9298113888429124780108) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298276040563618513076) (lf 1062958372838277190) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 120958896734348) (lf 918833285130903604) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362592303) (lf 8264961094718503436332) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 1130512367651176462) (lf 6510321741) (lf 6510321741)) (node (lf 974943) (lf 1107962482066653196) (lf 974943) (lf 974943))) (node (node (lf 1400875) (lf 136352529055822) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 1135002771931119662) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 1130533261996294212) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 828743699055116308) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9195012228) (lf 3342691) (lf 936838888352776228) (lf 9195012228)) (node (lf 29140480991253) (lf 918839882200645648) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 8265042170506912530496) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 828752500516913188) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 819744752982736926) (lf 1107993268392230980) (lf 1220629)) (node (lf 8120639541) (lf 7527136360068471586846) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 8265105231896812109908) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 1071984263790706792) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15033958558) (lf 900825489529700416) (lf 15033958558) (lf 15033958558)) (node (lf 4362543153) (lf 9150503889449974857772) (lf 4362543153) (lf 4362543153)) (node (lf 6510338135) (lf 1130494776001740822) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 738668407435853838) (lf 3293443) (lf 3293443))) (node (node (lf 59926403915789) (lf 1117010366271782998) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 7379562419573154644020) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 1130537660848177232) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 9076536757075279380502) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 8560181045397803286550) (lf 1597573)) (node (lf 26941189316623) (lf 864777994168942608) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 1135006070466002996) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 882782501905924108) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 3219847) (lf 8560118003799113007142) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 138546787237904) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 9298122889031309770816) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 108860778528816) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532435) (lf 1135014319085289502) (lf 1108019656671527000) (lf 118208171532435)) (node (lf 1548467) (lf 1116979577060179998) (lf 1548467) (lf 1548467)) (node (lf 8120901717) (lf 138002669043792) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077785) (lf 9076473701182937939980) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1026919682161262724) (lf 918844288233209928) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115941660810297348) (lf 9297969756748374245422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 1130533259983028262) (lf 15101305041) (lf 15101305041)) (node (lf 3473689) (lf 1062927584633159694) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 828752495148138532) (lf 9463472261)) (node (lf 1071961176664260774) (lf 1135001672419213328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960662733) (lf 9150449851752004452406) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 78074453098510) (lf 15906726091) (lf 15906726091))) (node (node (lf 81604190059559036492267526) (lf 94568939094032) (lf 108857557303344) (lf 81604190059559036492267526)) (node (lf 101717107859607) (lf 7895981169550786134046) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 9298122893429356281928) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576181) (lf 1107986672530669624) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 153935386165268) (lf 900827139535339566) (lf 153935386165268) (lf 153935386165268)) (node (lf 12953559221) (lf 8264925065921484406828) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 1130531059214909452) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 1044912086343614476) (lf 2056435) (lf 2056435))) (node (node (lf 3825524773) (lf 1008918473160097859) (lf 3825524773) (lf 3825524773)) (node (lf 98531217785703672605851654) (lf 900815588220796974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1130512370469748792) (lf 1925351) (lf 1925351)) (node (lf 3375401) (lf 1107963581578280974) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 9076626836764408348708) (lf 4765048839)) (node (lf 3691421747) (lf 1008905279020367888) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 1135007169977630774) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 747680010642702358) (lf 15906676909) (lf 15906676909))) (node (node (lf 1225005488064806924) (lf 123151745310736) (lf 8707800052675719594040) (lf 1225005488064806924)) (node (lf 1515577) (lf 8264952079822667284510) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 9150593979034708475980) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121147479) (lf 114358336815184) (lf 8121147479) (lf 8121147479))) (node (node (lf 10551960982613777399830) (lf 1008913530995081268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 7527136367765052981292) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1130534357884059662) (lf 8389369933) (lf 8389369933)) (node (lf 1024097) (lf 6051198666989325418510) (lf 1024097) (lf 1024097))) (node (node (lf 7181033515) (lf 963886874261880899) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874311) (lf 8265105211006091182126) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1130517868967493702) (lf 7852564549) (lf 7852564549)) (node (lf 3473717) (lf 1107966880113164308) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13422895238) (lf 3391851) (lf 1044925280483475492) (lf 13422895238)) (node (lf 93091568025198314593337364) (lf 1008911876090232848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396644407632502292552) (lf 7822338327135587500096) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040960209) (lf 90169081004068) (lf 16040960209) (lf 16040960209))) (node (node (lf 12147925139) (lf 900806791725080606) (lf 8560226107782356140102) (lf 12147925139)) (node (lf 991289) (lf 8265006123018195828766) (lf 991289) (lf 991289)) (node (lf 1108007568553951430) (lf 9298167936022699835476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 1108016359344619630) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417827) (lf 105558351282211) (lf 417827) (lf 417827)) (node (lf 106115624304824) (lf 1116987273641574444) (lf 106115624304824) (lf 106115624304824)) (node (lf 6376054863) (lf 1130531059885998102) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 7674584203072756809742) (lf 3482023) (lf 3482023))) (node (node (lf 90673421238059478307651596) (lf 1135024762163740739) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 7896071253637961613364) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 138005084799064) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 9076545764274534137878) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1044917583902081046) (lf 1597575)) (node (lf 91276186993368266130636814) (lf 963857187447488528) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344237589254090412032012) (lf 8265105214304626065460) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282196222757368004680) (lf 1062926487001071628) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13758734477) (lf 3441021) (lf 1044926379995103270) (lf 13758734477)) (node (lf 65424767508503) (lf 1135023662652096528) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 918844280381472840) (lf 1744981) (lf 1744981)) (node (lf 68727329415221) (lf 129751499767856) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782210711) (lf 864785697394393132) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 9150539910550412492830) (lf 1564843) (lf 1564843)) (node (lf 8120901705) (lf 138004548092012) (lf 8120901705) (lf 8120901705)) (node (lf 66527500640313) (lf 7231862344203410636812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3691307015) (lf 963880277192015939) (lf 3691307015) (lf 3691307015)) (node (lf 125908377215173) (lf 819750794927980590) (lf 125908377215173) (lf 125908377215173)) (node (lf 827459) (lf 101158828245019) (lf 827459) (lf 827459)) (node (lf 3408159) (lf 7674674275065304383502) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 90165859450916) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 95662746484752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 7822320307239519846454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 1098956383531728910) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81605370723245044590043142) (lf 105564055535632) (lf 127550328864816) (lf 81605370723245044590043142)) (node (lf 135801968418983) (lf 7084333437505344225310) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 954875276826361932) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028021) (lf 1044942874817134660) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 153937533927444) (lf 1008913530592428078) (lf 153937533927444) (lf 153937533927444)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 1130538755796418572) (lf 1827019) (lf 1827019)) (node (lf 8389566557) (lf 8707691942095406694412) (lf 8389566557) (lf 8389566557))) (node (node (lf 7046897703) (lf 1117004870861127756) (lf 7046897703) (lf 7046897703)) (node (lf 127007083520135) (lf 918829986730311726) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990891) (lf 1130533261190987832) (lf 1990891) (lf 1990891)) (node (lf 3440941) (lf 7674521155976508391444) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 8560172045895129923620) (lf 13355786375)) (node (lf 7717969971) (lf 900819985864507408) (lf 7717969971) (lf 7717969971)) (node (lf 100949364644899552838074382) (lf 9298122883533751631926) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307497500845) (lf 891795198718820374) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023082331250700) (lf 138549404860432) (lf 9076861034940148318264) (lf 1225023082331250700)) (node (lf 66524279136309) (lf 7379517371482252951582) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426780905495) (lf 1008922871206674510) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 1098992667415445584) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095703) (lf 864791194952532022) (lf 12819095703) (lf 12819095703)) (node (lf 516127) (lf 8265006130714777223212) (lf 516127) (lf 516127)) (node (lf 1843421) (lf 137998641790996) (lf 1843421) (lf 1843421)) (node (lf 794689) (lf 6051207674188580175886) (lf 794689) (lf 794689))) (node (node (lf 11745452171) (lf 1008922877850550356) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 9298167915131978907694) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1130533262130511942) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 6789140491931134230550) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11476770955) (lf 3309935) (lf 9076861023945032040484) (lf 11476770955)) (node (lf 134702322573461) (lf 963880277192015888) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396644407632368042000) (lf 9298077853035035983936) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15973843176) (lf 1107975677414391844) (lf 15973843176) (lf 15973843176))) (node (node (lf 14295670933) (lf 86866653634590) (lf 1071965570348023878) (lf 14295670933)) (node (lf 136902151184565) (lf 8265042151815214858270) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108007568553853078) (lf 9298276023513268551766) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147509) (lf 7231763265011608305676) (lf 8121147509) (lf 8121147509))) (node (node (lf 1466531) (lf 954868679756505152) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 9150539918246993887276) (lf 680003) (lf 680003)) (node (lf 6375989279) (lf 828752495148040219) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 8781388847497343172622) (lf 3244301) (lf 3244301))) (node (node (lf 130303739125901) (lf 1117015865977405536) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 7896107282434980642868) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986798631) (lf 1130537662458789992) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 82469278056470) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3408207) (lf 747687701318516772) (lf 1335443)) (node (lf 91277957943849737030778894) (lf 783720896249823248) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114897932) (lf 9298167918430513791028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016101) (lf 675618018558132238) (lf 16712016101) (lf 16712016101))) (node (node (lf 43431850270731) (lf 3383707) (lf 936849882931986480) (lf 43431850270731)) (node (lf 93696104730989123407855654) (lf 1117015860944044048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 954873077803106376) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 882806691161735224) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963870386419851410) (lf 1008913530458210348) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056363) (lf 9298122870339612098590) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 1130481581190922252) (lf 761931) (lf 761931)) (node (lf 136905641238713) (lf 8560027917512914272268) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127005338427527) (lf 1117002671837872200) (lf 127005338427527) (lf 127005338427527)) (node (lf 7822338331541218279556) (lf 7379562416274619760686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876611) (lf 138002668585008) (lf 876611) (lf 876611)) (node (lf 3522847) (lf 7674737325460087685134) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 1098968476816900132) (lf 13221666949)) (node (lf 4362477615) (lf 1116988373152940048) (lf 4362477615) (lf 4362477615)) (node (lf 8707854107422429315212) (lf 9298059833138968330294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590604) (lf 828743704423890964) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 86871016292486) (lf 109964249595920) (lf 1108016358136594480) (lf 86871016292486)) (node (lf 135802505322647) (lf 7895990176750040891422) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098995421161226388) (lf 1135019264605536332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664461525) (lf 1107993269600436292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1548437) (lf 819754099167117364) (lf 1548437) (lf 1548437)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 78068547018766) (lf 2056395) (lf 2056395)) (node (lf 1139548161054572732) (lf 891789697939456012) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7046897713) (lf 117658683621454) (lf 7046897713) (lf 7046897713)) (node (lf 1035937878814244998) (lf 9298077843139431333934) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 1130517868833275972) (lf 1990819) (lf 1990819)) (node (lf 3408175) (lf 7305649324896429572116) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 8560181053094384680996) (lf 11208417415)) (node (lf 12282388627) (lf 1008906378532012048) (lf 12282388627) (lf 12282388627)) (node (lf 44535523155985) (lf 7527172407557188288576) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960495) (lf 1062931984559210518) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013707411) (lf 774706001822973982) (lf 936856480538820676) (lf 12013707411)) (node (lf 8120639543) (lf 8264961087021922041886) (lf 8120639543) (lf 8120639543)) (node (lf 103367511405016791359471638) (lf 1135024762163740750) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775440087) (lf 130851011412056) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1581215) (lf 1008913531129298998) (lf 1581215) (lf 1581215)) (node (lf 12819292335) (lf 9150485875051465343020) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 137998642118676) (lf 16980353229) (lf 16980353229)) (node (lf 8120967233) (lf 7674521152677973508110) (lf 8120967233) (lf 8120967233))) (node (node (lf 26941055131685) (lf 1135023662652096579) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 7527091336166825705524) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 138002668650576) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 738672808166719510) (lf 3391803) (lf 3391803)))) (node (node (node (lf 909820592747806859) (lf 3277173) (lf 891803990382477350) (lf 909820592747806859)) (node (lf 134702591025317) (lf 954875276826345488) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 1116998268757852224) (lf 15101206729) (lf 15101206729)) (node (lf 15839592656) (lf 891803994811842598) (lf 15839592656) (lf 15839592656))) (node (node (lf 5838659603) (lf 963857187447791646) (lf 1062963868517204048) (lf 5838659603)) (node (lf 136352328261814) (lf 7822338308443889827870) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348809) (lf 137998642511892) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147481) (lf 6051198665889813790732) (lf 8121147481) (lf 8121147481))) (node (node (lf 6778363941) (lf 1008913531800387648) (lf 6778363941) (lf 6778363941)) (node (lf 1728707) (lf 9298122878036193493036) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 1130538757407031332) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 6789149494732342476814) (lf 3375377) (lf 3375377))) (node (node (lf 1062952877763674276) (lf 1135030264486920288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302231115) (lf 7822338320538517733428) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863)) (node (lf 3260741) (lf 7231952421693516349462) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p34756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24005802f1e36031c7b78155017a046c8cf8209052248c440545959cda41a42ca83bf86f617fc1f383be898705cc8ab44bf897e14bc2615251806201a2911c12b20cd222619881fc8efb1b8c27a4595a0b60dcc736906924e249d47ee923f204e013c2fc806f07da419c829806700160094018802f24463f0478d83b1093620144058807111e214444287fb11121df41c7859524a2484c0a481551ede40d4039820f015d494614882b324a241b293ad06724e704a49335217a42e201a911c4c50996488c0905217910a1df405747638bf2013c0b5837300e6083c90b876b0ece1d8c3f48851111e20343d5877b0762066408580ae87470de41d15271a08a419c0969266a4df0ebc936c0b324d748544035231a4620662934c53b0a6e13ba933cfc124cb00c40335263805e019a930c5d50c4d497e188822ca4970fb4925525586f200ec92a524f9016493c36c525d85020c0292dc2b305fd4966314864090c318a4430525782aa02fa8cfc373076213148cf5255886a0e82929c4e50a81494637f86d8857b1a2419042b7856e0af4190524f90a222223b4c7691001220e4468882a49b17fc1ef924b8bae189a332c80b0cca214443b5249896e0a043645247827a3c6a922c2110cc9490e15881a8a4830764190523f8c0212ca91ec89510aa162a91dc173035148e61b985f509960ec291bc6830db148d68ac8804a4670a0407c523190a21eaa917d22b101548b629b8436a45721444368616a453180c37992278b6e19aa912c80310d1488e159906ca4430dc42e78499071d472e0aa811e89ef0dec1f091ca89eb13d429a84f6a2e3018c8b8521f891213ca90ec6850bc2170290dc49b071d1e961bc87a4859717d426b83b085930b2418a82caa433175438f8626a42f01140398004a42b22143be52138016001c08d5211800e0472907c6850e361bba1ddc37b07750a3e02e83be85170a3c187828aa2af018c8ab520da41a2fd41968b34a41b0c9c1918325167d048e01780670022026208fc1230026047a905c17100720622904c2ef05d62fca903c8990f7321e43dc52058d361a7464452038392086a900c5e5032112be2578540a3ff1a1436351fd8d0a178436351fb855a0aa419051f986be0b0a8fbc0dd023947d606e80f8a3e703dc14451f180ea02f2378c07501311bb637685b10de147be1ad9166a3db0de42a88553074947ae45487e786161fdc3f351e98542228c3ecc88b0fb1479e2458690a3cb201443dc88f10f5478e03a80bea3c305d40e98022a3bf00542e051dd8bf20ebe1b983aea3b70dcc02783b090ff21d443f51d984b20c828ebc1730c0e17028eac60700aa069a8e9c051238147468e88a530d32292a8e8c69b0d3a2a5a8e7c803104d4676009919ca39b07441164897912e20c64458830a39700d41d151c98b821cbc3458540a38f05a401485c903010e361b8838c87570dcc1d54803911a200a8e2c05300d11a1e3978686a3870dc42e383d507191a1e3438540a383074403d80bca37f1b0c39f51bd87fe151c20b51bb88d6034a8dcc559072210e28dbc139069e040c0a751b582720d4c0568150a367189423d867e883f1afc35685c08833106428f841e89bb13748d8c76d0f311d062af8740a35f1cb439f87410d0a176c2e0407182e200cc2f1827f031d01be038800700dd46b601f839e8ecb00143b28762a35718cc20343c380c20f0a8d4c8570f1b222c3c643c386f613b430483c2a34f175c1ce44b382e60abc0d444ad895a12cc2a051a582e618040d351a380f6088405e51a182aa467e08e919d803202fa8cdc55702cd46661308320a32f1af4393519584b20b128c9c03f01f1464606e8120910312242a047698ed22202273c4e70a811e863d0886aa31f179402083a0a31b2144400518b82aa046c00c80bc8f43223c3d0518982aa030a8c3c3e3230b17fc8be518381be0c82893c155224d211643a8844a30301f405f517f8a820c4c0a343bd86f60ef28bec37b077d45ee302860d045d45c61bd9170a2f31d3c5b051778ada15dc5b6516b86b60dba3cad16b0f2945d622891738ede1e6a893c0bf0032046a411d127104545c630683bea2df182c0d441ab82e606aa8b6c0dd023545ae44f8852a2d303d40788022a2cf074411951658ab212ea8b1c37b078545861bd860d0785457e0b9860d035545762a9847908711dde3fe88850eed207644f881c90e3221443847d38aa610e23b9c7730fa5456e3968740a2b3223c3fd51578c1a06a28aac871110a1ff241cc89f10711dbe3b78822a2a721543dac8950f6920fe42e883e8edb1db441e515186624502421c7fb111e210a430c5a310c21fe28a7c1d1045d45362d286eaa29712c42a051498c061baa8a3c2cd228b0c6c11b514382ea05dc190514183a2080a89fc72d067e19643a1513d801202fa89dc059017d44e61a291288f0b1dbc3c180d28ee31dc43c2513784de1fb43e5c8950f9544d61be837f0a8144ce127826ea263121426e512f84e644aa896c2592257074419b8320a253093c15047a58bc20e8a062c88d0f49030e061801101891fd63b987f48f8f1dcc3e3512790f22292892c21b224722943e1c8790f851ef644f87bca2430374011511f891212f2449c895112544763f5911b913e1e523cec85d0f39227644f889ca2330cdc0ff4861911a218288bc401086d) (ReplayFast.packedGroup 6 0x3dda91bc6f50e3a3dec14d9236a577173c1c752b981fa02ba95bd03702523ef295ad037099e4102959c0352563175c1d052af8d1a0a32956c5fd0e3a189a953c035254d4a8e7eb8fd303663f527f0cfd31fc206d47ea527384b60392938c5350b2141262fe87192445408612f80e49117222c8249021036a40ba933d2350761491e41587fca47f3c0c2668f1ca0c711242239062a46712dc3d2522b80ae0ef290ec40300fd451e1af91468ef7111c02491c32402419c30081a7041202dc3bd921522b2201c1d785930bea4164791840f0719480602484471e22408c8df80730162479e3bd921522b2201c832c38d0b260eba3d4d0331eda3c640398291204a479c023820f056602bc83292150bee1ea28f3d025208606cc81951dd8196032478951c3809247544039215016202dc039820f1e25417e82f9025036a40ca3d4c7a9033146fe788840f2045449e893918ea37b17b41d7518b8c0a0f0289cc5ed075e449e8e784749eef103c8e14f6f8e561a14394489fa0ba04b47df48958bba0e82013c0270ec9223e1af82c4911b111c2228f769117221c81c81b32055221e0db81bf203d221630381a690f30a4408f48758bfe0f023b1c0c70ec521be02c918a90cf016489348658e621502431c3791edd2176028806690b70de490e42cb86e60b2a428c72d237d060622e91bc829704e40a54151827205420b4c16903010e261b8838887170dc41c5484f85a244e20a9c13902a5053e09c814e829b04e40a6419982d606621d8c37307610eb61b983ac8fef0f5c95140db8fee036a3edc7f70fb51e7e3fb879e8f271fdc3c947878fee1e1a41ac85d10b5206642e88348fd3217440c479190ba1e423b5c7e90ed51d9e428876690172144405481790f2205a3d8c8790f611e0e43c87828f9b222c3e6462b912a18aa3f0c8950fc11d8644a87609027225440947e3913e1f8a3eac89f0fa9213643a8886905722144154775911e1dd2002c88d000918ae437862a8b47219c2d1484b90ca168a424c8630b4514ae427852a908f212c29547e5909a14aa3f1c8470a551f86424852a86171f9418547df8fc20c2a3c4c7e306151d863ef830a81b71e2406d40058ec200123b3c76700091dae3b58004a3ab17e40278447075d46d630283ba9e37012478d51ad80a6498a147c37b051d46ae0b89200a34f05cc8ea51a38e5e479a8c7c04f23b945be1be91aa8e831cb43a0515f8aee46d289fc379235941b61bc91a68967017c259506b80b6468a348c72f0d21076e0ba81da834f05cc0d341a582e60692203c37d080d06460b88190831f05c40c7418b82e2062a0c6c1710319068e0b981a2873f0de41cf43a586f20e9231bc7310c6d1cfe396873e8e7b1cb439e473b8e5a1cea1e0c37b0781098e0bb8262892b0dfc24a418982e206223a1c72d0e850e861bc83a0873b0de41ce506780be45ba82dc609248d414e02f923ea08b018c8af503586f2463a813c55f227d3f06024804f1ec93dbe21683a09cdb0c6c18b82c48fbb0bf419782fe840f081c82d92331cda3f0402980490fb9165624484ee840f081c7368fc100a616548ab92708fbb3dbc3ee80668b2b3f048138e6d206a0f848299067078a014c2ca92669fbb1de43fc45958b2a171c2f78801a54613b69158800840f419c7e085950e2e1c0c387904520da41ac27686090566483a100c2010622081a393c6e30e4d3f068338e6d1f8201549398fdc9f833f74813906702523f0402592331cda00c4955c05700cd486e1eb921aa55318248be52a780ae01a2952c07301654a8e016921aa543015c948c60522f948ce91992910b294a7e91a83aea53b05240b352339cda165430892331fba014c037929b80ce00d41f85299857e055c08d52338b2a416c83383d10bda0dcc7368611099a04a409583b11f824114405803110a201bc033886d07e2004c30b85c520d612dc91952558bba495294bc05300cd44b61af912c835301540b991d50c0e088c11381a8a52b00c4949c05500cd4a463889066a51f015492147ad8fd21eb2946d12b25170d8c0b3528980624712943c403087906a60d49285854e0c82941c05100d14a06028806724ff0024060527d80a604840058066a4f71a14379516f82e60b048b751a180a6468289ed13d00cd49de0b982b10c160692921c173248520be44a882ea4931c6c924521b86e2171c90d44b586e649da257c4b5095d0e3e1b8838ea4f30cec190515782e6455a93bc4cd076120f626c852b107a222c4255157855e455a93ac05d22c548f691e882ea4931a142f09248a487182c921525380c64582927c4eb24a5491e1bd806109da0f022cace6d0b2a48c61e2806ea33f173c24f86a4a0d3052408e503580de39b23bcc88d0ef11fee0aa811c8fbb002492b47ab913e1f7418545958b2a1eac02b8e6c8f571654021906920b6467c736805300aa3f7481387ab0bf21bd438e871f20ce41b483584cd24721a0c14d924e8f57015481380511ede40d4107804300a63f742fc816b06e6419c26683b1100a202c44788510ff61eac0cc829105360bf483685fd2496414c0948fc1050241ac910802b248d488e34286e8a33f39b4822805324463f7278dc5f1089a0eba2cad0691cda0efc2ca8e6d20d2416c9388067233e48fc8138f1b2069467e736806700623f0483381291fb93c6e2fc804f02d6)) (q (ReplayFast.packedGroup 6 0x17940c7400581020f841f383e521d6444488380b306e200ac2078f77118228443fc80fd00091eb603480310ef704a47e845cd862e080a2cec03507d601aa2c9c5e503190efe02b83be896b00cc0c4447580ae0f9c035444180a202d221dc01901f10eb61f280688353498c7a540b58066019a059c43b0a621102058c6550cf1011e1148884804f0d841634001808e00040138055040e019c0178ef3019a3d9a057c04d0969011e000802701623db40578f571ee2133405980471a7606a4094813f1e9d02ce00080af1eae3dc40958f68815f000401380551ee2164c8298f6924ca4b02023c207111a2a22000c02700aa081c93191dd004e164c02a92630c02069c104806f07da0f9c1e28207008e111c02480b5015e11d40008f1d00e6103c01591e68003015430081a70412498c22384750092167491f8f031a460eb4402880722b24854059812900023bfc9108f2102563c5438f828103520db4180459d8092111c039802b01664af490a84cd100e0eb223ac049104e173493583ac815f02d40238049040e111c013859300aa498c30081a7041201bc1e280af088e012423a8807242a02cc03992dc816b011c0248207088e009c2c9805524c618040d3820900de0fb41e2905320ce02d478e907300e617d493740b58092111c44f859d23ee052405a877b242a00ac40392391e4516762ce8049088e01cc01580b30f5a485424d880724723f0a44fc0491e2e4164039926d247102be83880af1e39167678a812d1dfd02be78d807324d9011e013859300aa498c03783ed07ce0f1410390511e32103c023859d206602bc3369060808f0fb41f390510c22011c1e2805524c63c6401582070c02069c104889f1fb601143d6849b252a3efa44fc05520a6410c932889e90f313347eb4827a0aa13347ec480d83ee1f7631880768f5b01cc2078fdc8f530d641b747798056103c2398829104e456440190648427012478d821324d91bbe12c82848b9b3f6478b8045254902de0ec85c0816b02dc00180b48b3b45848314593804e015403780b1253511d60248f1b075a13347f14109a45e0eba06cc4b7074902c6013805522c101de03b81da808f41741f3906e804f009c7b880271ece081c05880cd1de646b47ab8f6500de011c7b685f91f820f1426683b11012203442687ad01b23dcc0d98f691ef209040cc829105361bb47bd40d9804e3d940da8f668163009c7b880271eca081c03780471eda3f047b383c5036a3dcc1f68f6b016222342c485fb0bf206cc7b480d90762201c4158477081a19b47ba40d9899a132c7ab8f7b00a61c7415987dd05fa1bbc9079191255d02c62c49126808f3d9c1f381b51ee5009e0139029040e009c80f80cb008e111c03780b125963f4a058c0cb078a014c8d680b107da036481540b19e2201242239023237e00ac900814923ee3eec24d80b10716167494f40d98196012422385ed25aa0eba013c0470092081c223806f078a17e48ea8807101a48543d680270196083c05b8199021203640818fde81b3011c03783c5040e475401388071056036406584470a2a11d206cc047009201bc1e2820723aa20343d685f9004e083c0cc84470196201c90a80b70206011c024806f078a081c8ea880d0f5a17e4013820f088e032c40392150166000408480d907da20148ac92a31fb248847f2871f1519009e03783c5008e081c0138fd50b2617323bbc13d1f791736023820700de0f140138fd5206e13342238a8881b301bc1e28047040e475440687ad100e48542fc8049088e0364065820f016e066408481031fc1036603783c5008e081c0138fe101b2164e8ee8471827a4ada06cd03700de0f14023820720720e9c0138fe1036e40bc1f880d90e061c3c820903f24924ada06cc035099a0f148ea880310d2202442285f9088e4b3481d85dd0b1211c428c840925a1009e8ea880502d60124223837300a646b48ee91c31e26052403991f7023a3ef406c8026821321e405b404780de0f141038047203e409406583e700ae0f84816902b24c6408c8df8f1108e6491c7bb40af8b9a01cc01581e501121ddc1c64047840e01bc78f905f07da414482e9033041e032c023816b078a02bc0298fdb025216247df92d306e201cc015840f20ad02be78f905f07da41441b8905d2066083c065804702d60f149318f1900e600ac20787a91fb6162423b8829104e45643b28779018a0e3405785930212066282bc4771052209c3b2877925711ea678c840f005601cc1b8903301961ea47df849b07161fe43bc800520d202ba3d4d1f701ba05243d481209e3f0f141f3805707c2498c78f906f036a40da78fd1dd00ae4b140da820f008e41d482b8f1f00e6103c0598779104e11ca962d03920623c4c2f78711207248de9628f7690f3052443c81989ef348dc38f8f7888e3463c8e78470a5bb48fc54452db8afa164296cc5550e754b5e2e1922ea5ab201c415858908e94b4e09e8f18a5a3125c1d252cf8b8a185a966c5c30c2d4b2e2668a88a59318148b152c58b8e13b2058c371019201cc20780b125894b1e4358616a58b1fe41c540b18ef20014058906981b241a238ac715205d4b0e2a884baa58304b47a752bf8aa610da816c44922c6181481650758892458c30290749fbb02cc7ee838aa57b3f6c7ec8f03088e0124039840f23cf479c0594f778056) (ReplayFast.packedGroup 6 0x42f4143533989963d8299bc6590e814cd62c181668867197433d4307807207ec0c842a5884a10cc2a042a3854a0c1c151533381be3f5a06cc03f01b146460299190a663388c71281b51c614cbe71181ad1c412b86082810715c14cb6003917ca657016c8f151df802e477a987c3dd261d4ca61ee9327885640d28cfc039264d1da63b4919ea64f177c0fd818ca64b0f9c2774f7b8bc63dea991c57902a14c860d88206a63f4c745378755153d4c763ab931b8ea629c278dc0631e354c663a88bc6a617490c2794abf8ea22a3a022c3cf0089225e1f5806e90532afc0548b0a8eeb177401a83eb261511ce0dd82068007103c001408981da225a001c3c7005611cc3bc882900061dd40445317999e1d54639531585e60a22141c03d050516de2db865a842701cc063844d04254c4e31691d6a6230de41bd83f6a61f1774985530d830607f24f5c4d713d54c2e21583a0a613019c1fa53078d6a1cfa982c5af0cb54c0e082814c90a3156c19d8850a603191432685c0a5ff17742ed84b8a5fb15fc371811709e54bee1a0856325a6456c35392eaa5f31f643f746338e6218cc2a052f782ea05cc11652f5821e045401152f388f619442af848907224b8425c9117083d4bc624484ba85070a0c11a52ef83ae08ca976c547242d4bae32586430b814ba635786c10b814b9e3c3885ea5cb091c06b52e3828e3dc405952e18c360ecc1f852df8bc23dc41d192dd8126051a0f8c53b0a6e13ca0f6c1f1060a07b296ac55d0d6a4b4a44bc54d0d421ce444b92d0a5a70d0439f52d1890a13f425250598a9e416492b523f8ac648fa967c32504764b3a11ac5e3032108c611a831704614b3e0e481eea597194421b4e6d9cda08ba962c6630435418e0e39062a3d715548ad51258cc644943a5417f82fe47aa960c60b03494af624880e4a5770cd48ad52b980b6068a95bc53f06414abe3e6826ca54b177c0c647c784361f1c22952a383360bf2345c68b09294a7e3d587b303d54a6e35b8286a4db49b410d52218652093c169817b04d648840f852798bbe062a937c7610fae0a72936c79d0f8949ae184826ca4cf062c2f185df0e85206612782d50a5309bc3e487d10f56206429484a4a4af18f42a78738a47f0d048ad52338fea206a910c7cd0f6d48563da87cb2429077e18481df04d9486e183826ea42f0ffc20d521583de0c24137520f8d6e1cfa900c19b23f147ae3b3884aa3cf193c32385c0a3ab067c1175161867e45828e1c259051146fe29b843ca37717741d151738fb21e628b0c55521ad44e62f083a0a24f181c0d2512183fa44562ef818ea2231224278510d8e9e1d346585107832a0a7a87ec3ff08a543ae02d8022a1af194c8ad5069a2e6114a3c4c24f032a1e243e18218914b1b5c1279068903f180c37444d58c120eea0a9c0ad0aee198c229881f104a1dbc3f0879f114a054c26a874a9047208c22750bd863607fa84cc489097141de18b81fe9047208c3a5507590621282834d1eb0e95419612787aaa0c7064c11747c78f8e209241fc83f114d226e3f4889aa0c3178c0c5505f880e150282cc899102e106a82bd03520a2080282ac4bd0972414601f8894a07700f40c4502d8ede1142815c5d9031540960c581890b4a001c0d3502380c20ef280ec087014a08f40a891bb1fcb1e0c3cd4f198bb23c627f1c05922413f7e36486c504b249e27eec0df04c53f6e02e92909ddb127c95d404780b6011a002c0051dd93f6601c818c9ef317947bc4f6b807a3daa7ebc68904c53f4e0d3912d24753f4641d84d89f8700ec1cf4fc18bca01041d24fbf84c616a40c74fbb83b60c827d8c03d05063c427bdc27f031d3de602083a29eeb016492b4f738666051a7b8c03f2465218e01d88629ed717647b2c27d031d3d5e03091849e3f17fc78f4f4f880218da7a5c259058d3c8e0aa805923c53c8602e91849e3f0f8c1474f1d80be1d8a78dc60d034d3c66019818c9e2f20c44234f118bc6063a781c05501693bfe12c835f058d3bce29684f29a7716948be48c18b4a063244fc337228122362ec818c808b111c89c4005808a00121c7c49b071d011685e804520ee06a60199296808b06ec0d681b92222426482990d6800b011487e8057000a06a2022c88d221a0e9c27a806f217a23048888045036a4262022c3c5203a13347d88045118244442f683b1100a456402a889f220e0fac87587f724ca3f4244fd01d099a3ec444f90bc918340742668fb1217a0fbc883889f888e032c544488d800a3d2c3d6c02f10b9167626683cd0761001680e910d000a3ec42ce87ac910b00cc03447ad80a21eb23bdc033040116760028fb100a242f42ce90fd07ce0f948888679036a011c84c459da21a40740028fb100a216741e283a7009a133427a8885222217b43bd92250761221604083ed07de43ac88380b3081e2a023bdd0bd037e06ec86b907700e2445438792ce8b3b0f1485e80cd220e0f942ce83ef24ca43f487591111fa20134266802b0bda499c90d4005a03a443485e8073018e01bc1e2800502921dec9328045217a015c02a90fd213213342fc820f242e0ec23bdc77b20391d8e30085d9005348ec0d3818f225a0632002c06f078a42f40638073203a0114886800521fa13d4266812b142e435c09480fd1fa200a43b19295213100a60188029005641dc875827d104f))) (q (q (ReplayFast.packedGroup 6 0x324a8e3c19d045d44ae119822d0c0e015491d50eba4c64c323d7c7c10cce19a49ab872f27950a7e1b2829e8f171f543c5429f8ea227fc4fd829f04960bac3aa8cf90f5e27fc4fd91c702ce1f044ff89fb03a20cdc1b18ce3225607f40ff8081012e024431c8cd108be035c3c08813242e10642a1854b070233bc35e80f709820a34245935721d544ae3e081d1030609cc895872f0e62341c9ab85c123aa019a8e3c7c103a23664a1c928ca2630d8c89547c18c9e4d7a3d7c2f328751e8604881fc853f51543a88bd704860cdc175829f04b24c541798cef0f421e2c3d787c10326059c1b082c301f6045c09a84fd19e91f061798259038607043088179050a039c09b84fd0e521b8c67a47a1866e0bcc12c9417068e27fc4fd911b27562c8c1b087a10326506c16247a1868e1ef4121945c8dab13f4898429f97ae090c1a382eb284a316ca2f8369060a0c0c14f45c98f3602943e18216853f51843d781c103861dfc37a81dd04ca51743e087d9053e1b5467185c90152513c06786170f42471aa30c7bd0faa08643a2829ea8bf50945eb834704861fac3de945d843a338a9fcc7bd068e4fe210ec6630439516e0548ce2a8b31b8c08b82c6a8af040c15054558ea250d29c7c55d271d514e2bc91b6839f073c32f8218a8a3122498152c1a58241140d1805f09e9513e054944d88c6035210ec0a9043950ee12c9417225a1cbca1d544b820e1b5c1515449842e511e184829ca88b029c2bb9340a88700c4142538197ae2c8c9c08c5aa84b509462d544195624eac597543f86761d02a1ec653267550ee12c912d06be1cc49b95439862a09749ab90a7045e4efc3a2860b21514fee9fd81e8a86f180c37953f9843a1d149fc54358eaa33e2a19c6b725a550c60408087028e1584668542f8caa08029f8c08701364fc2a16c653247d50ae89a91aea8532f240ca8c50a84f0c5c102537ba2364e523a0c6510e814d8e5c1937b26c64d329bdcbd71706338c0e4937aa84b06545eb542386924e52a10d17109e943ae18a831b21d5507e2188676a79b05dc9e650c1882643028dfc52d237d4f469e8815ca83b116406a541ba6da506639881d50641505e19b81850d760a1a9d5c57927551fce3f980d4a82b025c9e354138cde07fa3c2c7850f3550463b887baa81b50341d4852709c5503e04093c6a81b118c1d48450a7f31f543de819505b24fe2a05c35302a150260548c7ca80f096c89553db81764f6a44dc89b27155016043856118e5500e07992dca8030b740ca93ff9f064ae483d53fd8306019a9fdc17905094e16052835327094fe68838309042d4fde23d80b0a3e347c400386f0a7eb0e4497853f38d061be43b453f188be034a9f7c3370c9e061410253ed80be069a9f5c4fd19d9455636282888c83455432053e981de03cc01153e7872202ca9f2c593097d47ce19c91f2a717153c31e938aa67b121499e53e383a24efa9f0c19505b241ea9efc39327354f7618d8311016d4f6e05c8022a7b331540828adea7af097434847698ed23bb29eac28705124f4e01e818ca7a3026c06a53cfa7364f041d253cd84b6008a9e5c3372256450c12e85c0a4db457c1a9926ca68b01549a253c990261e029e3c561028d4f168cf828ca78710d41fd53c1a736001c01a916307f11fce3b887f2a77f08bc9d98232816f450c05b8320a77b029c9a053bb8486092459753b9807222329dbc78301a94ed602d9242a767016c91d53b1a2e60a8a9d7c6250cf94eb612e8320a75702940a853a98216052a9d3cbd5014a2c829c9c33727254e96670845f199d4e8e9d18bc3014e2b029d1c0a501522c329d0d29705994e7e1fc83f1264300d494b5103a23a0da284ad0952642440a9cec03b07494e6e1fd83f100ae458a9ccc055034544be0e88337225e07f29cbc391086d4e56053857702a14dde2ac9376a72707fc9c8c27306414e3e07b8146a71b04f4146538b810e485e22f9216a6d318f49b45389810e034a9c3c1d51e9d4e162b98150a7070cf404b8202a7030294081814aa6ff1fac1b4537d86c20c82952c289050e03cc952537b8152086a9bcc10b0ae6053a9bbc33701ee025c0a3537581ee4dd288cc1d122314dd61c884bea6e717049b6819d05894dc63c68134a6df18c4190536d8dba1b842e0536b85b64d229b4c08703dd4d9e175934ca6cb1fa43dd53638f7a1faa013c259004d4d7e19b935ea6c3117c9ac535f830a4d760e881fea6b70ce41465359810e4b929abc6670cd217029a4c24b06d14b8e2b092e2a03b0d4c80e4779878e1de2022c0cb0089077e19481dea62b1af498a52df8bc24b7a981c55d269102261958088a5db117497647fb8ae64c0a2cec04d0b390e3e02c87fa827700b41c740db8276036a443c1bd110d4cee19d933a9ddb00b47765257865a495a999c5d9031d0b2e02682ca860f177c183427784ee4cca06cc5e101b1164e0208592a3d70cd48f552d38ac64b4a959c3ed256546ae02091aaa4d749ac0f45355a06a49540fe535381ea051a98ac25901ee4c529a8c6dd0dc24c029a7c55308fa16429a6c32504920da296fc39d0ac24b7a9a5c60909ca0f029a4c0f7268f1af425e534580a208c2875c25b21d54d0e299814689bb13740a7534182a23f9406a533f8ae604140a7533d87fe152c295533b8d6e1cf2875c22f046601d487550bd866e) (ReplayFast.packedGroup 6 0xb74a24538186de0d64a008b46a40f0d54a508b228b932c8c9c094250b91382ea4d833902be0dbc18a83591c1651cc9038b22a8e7481c3a68b20a40f00941aa9485047a528285ec74d199d382e34980250d76525ca5190bd23660ce40378e0b027a024ca3950bd839252949038b2318b6509405290bca94b311458180a52801528e1aa8ab129430294a4c93aaa937526c5eb549d8fba0c82a4dc0250672057ca4b949b01024e3c5e4854d165e021c5dd8081065a2b043498bc301864e8ca4e81e70e72224488d949f86ae4e52a4ec561028e0a0c7b3549b82be2b041ab949715822f0c9d1939529333f940675497804a510aa4ac243047a2d5aa49c1930589524671393991efd523e02c811aa91b15fc0ae548b85ba04baa44c6250e55521e01294859706520e3a68b80a9031d545c0547f8eaa2f52a3ecba90ea22f5a962c35501524b1231ac6350641481e1969257240e4da2a3bc57f022e0572a39c18d050942160de9084a8df176c2ea8674a8d339ec73181bd1d09519e39486c4a8bb14f429984baa88709041238b2ea873143c09b541b8c161c8a9ffc41b0a4e12929fec48509bb15cc26e512fa25e3a520d0d2e90046068408985d0a7df014402a822ca7af0bac1778c90a6bf0d840b35343849609045d441fb83f6051a986d07706dd4ae6140814684e70cdc139935ea25f39940d88e789fff0e947e0803b03f91e8619b81830f413aae19b818326190096a1680248387194c33b4025804a070c1ad928a853f4dc43cc41c3804a0a7c0e18fff1d560aac71a4eab9ffe0a7c0e180251e360c540b3944306c20564616912705ba3aac7138ea1089a31f27ffc29f038600947ff836102b230b4875cba904820654a048f7c9fff059c0e1c02506d600941ac81c32572068c9cc805f06b20d747ff8b9b15be257e052895e9fff3ffc9d1895e9fff51cc560495f848238920e1c02506ba0d641a1831503862e6c56f8241014a15e49d5879b0f064ffc1a18317066e4d04067808104064fbc9c78655074a31142078e8d1f0a01444af41c3804a0d7418a81c328de2b0416e81031fd650e473d47af891e1b6c35593d6838700941ae831503860cdc0ca8ac10e9a2f54a0b93ff05ba040ca2987990f1a04d409780e7282a0a2435e8bc9074a126c74f94391ffd00969a1829f21d6070ca33802521d6059a012c29f21d625ec4bf80250f5e43ac14f8c2d268644bc01281d10466016c26193b503a208cc4af8155276213d464553b18dae041c7305343a1d64d0c0b353a7890a13729a1d0eb053e25ec4bf802503864d0ca1d9454a68743ac14f912f12f625fc01281d1185a1ebc9df8233033e18044bd897f03a2257c16e94751d4e3a2ca0381bb274e4f6a897c29f21d625fc4bd93b1004943ae01281d1066e43aca3b815f27fa181c0cf91ef23c607f49a1912ea7fb0bc40b981d124764efc00b87aea74f060c733512387963b02875c025038651dc17b914f0e9a27cc4fb87ae92bf0cdc87545d184b20b0a012c29f0386448c012946902d30bdc17881a32572017c0b4946d04821d3462c93a71642040c7ac41698346017c95c819302ba15fca3682410e9a0d5462c8ce128ba33ca012c02502d2059a012c29f02d22ea489181c328aa077413282f3185a1e8ca3c93fd004905a689181c305ee0bc40b4895f0ba21d34a0d547b84820654a3c805127463df2a0dcbd5274e09040ca947900a23df24afc2f105ee1744a3687a384820654a3c805300a23fa40ae8f7d020e15fc0548cda82d3448c17882f7038617440e1912305e21e8c17b895f03ba09940b44fc5a236514a4afc337030609fca0d47a3866e077413281770636096c13981fd011602440118937004a257a2e8c74d18b105a6a36802584820654a3c901f24ca01bc0338fc5078a009401a907d0ba205a43d1918d0276420aa3cc241032a39e2a0dc06728360904a36c74d17a9506e6838e9b26bf07d41904e9b9d361cd474b5123853e51dc9af946d28f2059c12c8ba90482064ca0d805f058e31f436683552245506e12c897b12fe069c305941b058d51e65d4824125725024712535f853e51dc9af546f848251baa3bc33706dd51d66838d09037e3452a39c2dd0206394aa38ce251c160324748546d80aa51b2a37c2dd20f551b619b926524c6019c0c1828528d70c6c0fe54699c6a519e17994549c6b4ae49cc9127175238d463e534384fa4d0a3c7c7830f1d5196190853f00fd518e0288067001202f2a2fd213252d38de71b87351c6550e619b80532872019aa2ec6d7224551563a68c90a247198c2ba821d22461d2a71ac663015238d2a0dc10d2835510e19b92932873060ca21535f92f625fc0e1833726be096416294190e9a3244a0b936ca8370cdc9ff91e100460c84045853f02aa01fa9ffc337030603cc142535f853e2ea4616928d250230b416e819528123dfa946c19505ba39ea8eac0530241070e14f8c93251a0dac14f8c93251a0bc462d91d51646040c17b8cf9059e4d7c0e189ff13f64ec63d7914ea6bf514c368819327614c3601781fca1d743ac03341c3853e324c94682f105ee33e462d82cf17ae5094120834d23aa2c8c9c081030f361e643d887d903861bf4151528d853e324c19b87a923aa2c8c14f8c93066e316c1b7835b17ae50940528241217b0b749ff4185830a42f28eac29f02be)) (q (ReplayFast.packedGroup 6 0x510c35586bb0672170430c86770cfa196c218842f02fa051ca2dc0ef27b64bbc118819f00454a2e440928b0139510e0ba8173045d50e611781d7017d50d6852902f03ce3ca2a14c339271e03dca27532b84664cac1175405817e4bdaa01c2851c16063285ec081010e051c2b090bca7f301448f153ad8dae1d2a9c4c2590d761aac9b952418e6249029b1c4890ab20e4425c52b98226043401150eb8cc238d602f822c91030274197916a8fbb0d3c9ca47718e5e4eb2330c233045a095e303923a839f0cec90741698ab22202050d3fb014102760b48167013a009419d872d0ee2073c12c836104ae0c8214cc50f19cd095e2b1833b247e4b4c3ee92b8839f1dc40b4809d28660bfa0b4c09d06761cb43b8802506d6158c91f92d3050209d4a4e8146813b1dc4167802502d2057c9dd809d05e6095c5c18bd7192633e41a3832506d21fc43f787830f1a073a12bc16902be1dc404e82f327f509569c48cd084330ce40bc827d286207a20e7c17f28b6033a0bfc02517060ce40409431271e039ca1c8cee82fb158419c9402814350d4649409d82d2057ca3e8355004a1dc49dd82cf2852072414c89f913fa324ca128c5b064a0da43f587f10f7a4fe4a3087b10432073c050809d04aa095c0e0866102fa05fa14cc16902be0a64682c75118591e8e9329263028d0a66012816902be51f4a14832d03924eec19c82990f461d4471a47a3832a057ca3c87a324ca498c79281470ea2501214cc16902be51f41aa80250ee24eec167815702b243ac71a927727320da46828e9d1ca21fac14c87aaa1d71d4487545c98ea22d5a0b4c0250ee2059ca21836b05e20bdc19c948526c607241aa85c902d251eca378c58a8f70654a3d947924ca498c0a38f250ac2021c85e546f8e9a316aa36c0e7026151663cc878d026551561b09458936344d42b089b0a3e71af48f953a38aba4e8aa27ce0b1fb20a129b1d46d17ad382e14285e305111dc619c87710e824d8c1a58e0b25a61adc91f8639004a4eeca27947f290207249a687eb0fda1ef43da92c5259e021c65d544f8d6e4f5a9b1ce0b004a4eec5d48b5703920ce43a08c73281231f23b8ce0b0ee2324ca378355004a4eec671866305d64d8aa04c3550152198c2ba845f07fe1f1a3b8ce0b0ee24fee3a89454a24b0ce4040813d27f51dc60128e0b277651bca1481c90ea20d54a048c7d0aea4b1489287c50d9a1dc4a2794a318cd51be5eb8e0b0ea22ea29bec25926f9512618593aaa7774eeca4a8ba8a8532d5ca0ec75117054e2622f93889c170ce40af941d1c164b4c35786b710a200943a0942906de08f491f8359289224044828b2116062b7c36892eb010e0b7c79491f121523e0c8a490a721520854305907aa8930d641aa93ab0f361e0c052823d294a510604380cea8530d545588b751702510428787990f1a1ea45a3810305be04d2a0ece0b25a61adc428833902be2b045e48bd50a1e0dbc1ac8b9b0206514c16f829ea74f15cc27e93a6a74703dc88f430b8f3a0c2a793c65d0cf9382e19c8e0b1e4e00949529207862a0dba793d2071c16057c0129443283a2b0459183551e4d3d262ba91249e4f0ce40af8ac103920094a148259050e0a249ea803d0b2604f40a085d91e4e2c0c059843f27462c3422c83fd0cc615d43e34f27810e18f47a48f371c2e06dc9498f26a8532b0456f819505ba030c9d19490a83b50a4052833902be0d5490381c91c160094a2193ab0f2e1e6c3cc87830f861f6410d865d283a096414393d50bb25282a0ec7b5014a072409c8339004a172419693690ec2512412682870512164c09e941d016550a67059207004a510c5eb85790672057c012942928de1e5c3cd87990f6a1e0c3d8878d292e0964143828902f2164c09e949b177602cc22c93a301a9526e043863d03d9525e5cd946d02060b7409780e705161cac0bc8611038951be1ab857928a6053c99f8b9b01f62f3c12c82c70dc651b2a14c31506b20a245cd80e7020646dc16e94018f321e340975381914e1d2a903c025165e0ce40af8ab106a60294a20879b0f321f0c3ec949706a650043d48b469c17382c31c949b02be4e0411e81c9240e2c8c196942911221ef49628b0ca8531a4c39c854d0e9a2c5435e8b20a40f0ce40af86932936382c31c9381240e02049c78087014a072411e83550bb650a412c835927561e6c3cc87c30eda085c0c982c50ba21b3434280fb0d8a1b8c370946f0ac219140a391df23ed51be6618cc90af21b52a14c0a5039208f41aa93ab0b921e5c3cd832d11261f0c39c82170a9a50a2903c0a5039208f41aa9207065a07bc3d987b9223622640a8851b0e714b8e28683830942149c20a4e0b8672382c040949b02be0d54a4b93810392021ca378b2316064e8c5868575258a44943e286cd0e9a1dc459092e32947189439454739f1e079c7b3546f9c164e04043949b0392525c19c835501024e3c0529473294609641ac93ab0f361e0c3e182170436064c32e82c50d0a1b14a0e946ea94702940e4835527561e6c3cc87c30fb250049628c4aa8e7029419c835528e609641ac93ab0f361e0c3e182170436064c32e82c50e325286a0e8674a8e702949d5879b0f321e0c3e187d904361974a2492e30c4a11ec33a5449a8023112971d41d25c54e06a4b949b004a0ce40af8ab1014a4e02a00c103032a) (q (ReplayFast.packedGroup 6 0x1e5c3cd87610f860934a498216a80b006c00a9404909f0b4442754a18036005405e549d8032004c06042a185aa0a82a4bc69d19dd41961a690648d1f1a3c24882628cb30cfc32c815b204d5256329815b0e795246127826ca9170d7c8a751e986a24eb436b810723d149ee394927b0e55521ea3b8cdaa75b15c49d65337867e4cdaa42c5a70cd551eea3d89faa34b4694394548385fa0dbaa3fc2f506dd4c1e2ad9306a8ef0ffc22f8452a7f7446c9fd52afa55e1f7aa37c755183951862ad873ea8b70cd439f544f8bfe1702a20c2e306d150c635a873aa8370d84a3b53fb8fd64d329f8c34f0faa446c14e814b0326026c11647fb814e1fea3e8c34526991e4609b87910fa14f9e0fe93e58bbe4be29ecc2b504594f5e0e89141279307fc9d2c03926654de613086a923454c8e39285d50e514be6019818ea2e711ec9f34fdf910214ec8dc484f909e4be41b4497b8d721caa413c34f26f11b062d286c68d5f010441345c9821615cc1509173029d09562ea86c683d7002c009806683431ae42e0415b840607fc079c0391e21027619281ea804b00940ad8851247e18e496986b706761d042b1809d0502051c04080f30eaa1722079cb8119da4e946678ce125ca152c9e49216813b02740ad872d25a61b04428897b02ce0d8c35786b704aa3f7c0eb833b04b2490401291430ac64c8c2e4814701e603bc9eb81a084ab056c96986b70b9209549ebc75513ed095604e815b12f6059c969833b0d821abc3968363228648fc2b192eb26ae0954a2d814684ab056c19d897b25a6009435b82ff0e824f5c12a93c382463a2a2e4c15b06761d044bd8025247e18e44288b57190a31cc043854b18fa117c2e49216a64704f4a2752f78022001c04c528b8af20d5c0a7520186761b0c2ad8742a2cb0d5c991497b813a0d6c0ad833b06de0bdc178815f02b60cec3969143059e1d04428809d004a158c91f92d30c96190c357828104ea051c19081d70132003c00392e926ae25ec012815b06761d042b192d30502051c091809d23c608c43058e990e8a3a724bdc97b048e2ac45a38b75217f514c081850f053d42f62ac843f0a7613027fcc2eb05ba30b2682c53502b926c668d87351a2d228e1d983f89143075c046921c8b93206c3c392e4885f140c645417f8132051a0adc15b02fe0bc417980a08433176c32d417f82fe02840ad82cf004a10bc5c18c5b02fe324c1a2934d0fde1e343f887830fda1ed43f587d5064a09540b3802517060ce4671821901f6522c073943101ae1164231845f19663344312856102fa46cc0a39297278508660128b8306720b3c2e48cf5020e1b5ca458ffd0542039c38d8309049a086414645c9804a2e0c4ff89fb013a0d8c2bf89b102ba4fc4668442f82fe34140ad817f02ce3fe40aa80fb004a027485e85c9065a51ec12a8363059e1d441a8857512fe459464586d7085e42fc32e86690e9612cc45088a3045a1ed43c681c726d204d463984fd0a0632149ba8c66a17f08c4261906721623e5422690be885f0d8c19c82750d761aac9209461085d45964bf832d06c6045433081c703ae4bd40be8c7327164d949b44ff9804a09548b281071ca201bc31287510dae3fe47fe928f0e363fa47fb81b109fa3f54642827d27c9459685e80250b9251ec3a8802504aa02741b1897f191615fc0ae809b136231cc9c593c9288126c61b1857f02ba02ec05c817d1362008c07792bca17b1d4463e45d1a7b2041c0818b1a86db039c0a3417f82b6057c2e882f7059e02741b68c5b19f22c8c1ab857928a61b4408187990f3a1e343ec88a702fe0a8c3a591650326197404d823086db056c1b682f702be174401294830e9a42f28b2c0cf1fcb3f940a550bd98b22c84a2981030f361e643c1878d2916039c85e80cf014e33822e8c2f70ba13ca63c6879892f7091c5c0489b891222061c891648ba3091ca43415b813a0094440815b113627ec4ff816712f6174244dc751113517462e88259224a0d7c19c828901e603bc09e8f290b564f52794c02327b6075ca32497b84b20ce41af9241271202822e8c35f02e64bdc0aa85d0913722040ad889b013a059c9fd8259224a25ec4bf833906be49049c4828901e603bc9ed802303ae3ca2892c11324013ca61af8321045a066c0338d069137009412ac24b048e2d5a0add28b110202740128f29049a0c6c44d8b8318b6324c1a2824902ce0b6c671934d0fd61fc43ea878302b608b40c9944b053a33d407d948c82b700945c1809d0136056c12a89b184b60c740bb840902fa26c49ed489b9e52220444d91250142027412e947f013a09740bb947d26ad449644d88811e520c6c94580a1013a08bc89293be91372204050809d1e52220412e86bb28c23ca4349809d063622040b3928b004a08cc3a8825b02ee2d5c4bf8c7d27b605f4639889b24ad449630c941a9e534a2c4408339013a0094a3789fb13fe2e0c62d8c93068a0c94124816705b636649a683210fda1fbc0e387b50f1a44949c78f2919de50c404380e701e603bc66893db1f06032484f813708f61434659548180be08c2a37c88128de0282a3fc5ab28c151be012946f06724f54a3ec61f0e5551be440809d0d761aaca379461a8f651849ab547b8ea225eaa37c88102ce027419c928b24820094a37545ba88603cca2d546f885e51863a8897e885f) (ReplayFast.packedGroup 6 0x55c468183c51ef2125c3578265289e345492c887310fe18540db86a51a1209fc68d484982e256e468585e52ae2340c0b585cb0c0a346429c837b0a661cc429f91c91a3a179c1e28041289e3454ade8d0f2652496468b88710c5221243418d1b1f623dec6848cff025a344aadec3d91a2549662e586051a3240d4204859303ba4ca492c8d16ab7356e41e283d72a42344aaddcd03036a341aadcd44f1a2a0f14a90544f82e21764a2755718e621cbc1bd9570ab6f0f2c77654d58e5e1cb413f94d4ab6b177c33f55b38e620c7c18c86051fb608b4335438fa33a0e3aa27c7310e5e0deca2755b188260e32ad7cd131a160f2468655ad9b12013c6e745cb8e621cbc0b883790bca17021c4c5cb093210341c455ab8bda17bc6c355a98b8e17146e5488580aa2212ad3c5e12b11569617b916aab47132c2fa86d8a70315e41aa915f0cc61e749c053d986364f62ad0c6550cf5483e19d8555241d567e08191b705aa5162079c27f01e513ae27584d4ab3b1b8c08d51db8bf2476aacdce8d07923a3a73fce9f07923a8273ece7f079239f2735c17b05ca40ba734ce69079239aaaccce81035e3a8aacbc53b0a6212e2acac55124e212e2ac9c55909714c36198930cab233b7439a8ee0ab1f154484c558d8aa648b42c8523d8a8a159c91e92d0ab17155c0a355898aa2447aac3c651209d561619a8740ab0717fc1dd465983a21962ac0c61d07e109ce056906883f709cc29981faa6eb1af49ba4045809201129d4c34f27514c5619c93148f130d343c4526b865249aa90ac329242922961a888a482a70d5c0a9557f86724fa49e6828ca12706ec0d690928bab54dc74941858baa0612abec6e309dd55ee7678eb507aa3b6aabcc1bf037239c2163c30d058d55de30486f293a313fc28389d0aaeb17841d2557386924cfaa05c0a52815384ea3880c70196384a702c0cd1c0955c630685c0aadf00ec1d0556d9d265596ab28e2ea73b10d49ce556ba0ce13baa89d5131c5d552eaa58e9283f70cdc13e81faaab33ad4aac8edaaad33b6c0da8e82aacf3a5474683cb1d1d0f062d283c0aacb031c70a5059810e4162ab1c01900160262ab0c1ad1d01556e0b8955aaabf22bc11c88b0aabb0c6c12c93bea71f0ce49c7553d8a26145453d46b184ba1ac2462c8c508ce22faa8dd53d2a35556e0ba81feaab30f2c76155578a8e1514637552d8a8e15145dc4aa99552092ca9655558a9215144f055538bbe196aaa8c50914d5553e1218b2894ff151c2a28a7eaa9b40d41ce913f0bc20a2aaa5cea5037e3b6aaa4c0cd1c29551e2eb83a2aa8b15242a28c88aa871b4436b8c8caa8314242808c8299d714242808ceaaa7f383474580cd1d4554f6a9e81b5037e39eaa9ece8503663a9a2dbc5a90b6d54ee3258651074954e619c93cd05120a1c0b893e8aa6f3a0c0d68e6eaa6b158421b5533874200342e055318492090c488552f8b5a16ec32d53058b4a4c12a8bc27d2a2d54b6503824515511ac635891a2aa5715242a38a84aa534bfc32d55278012001c05e552588d6317a860d0c1219d548e2ee839ca73b17749ce552180ae22129c8c795029d09e613c9390aa3f05540725469aa3e548473381b128d15486a8f81b728d1547e7388ea7035e51a2a8ec5e10d89546e73c8e95036e3a2aa8cc5d9255950c62a48547160d287e50f9430aa2f40d413f84beaa2b11b464e551381963b3aa18d431164e091c5184a1f8496287aa88c5150a122c5a504ca0904965442504ca09047e283aa88c241156d2aa65538247141d142e5548aad0a162aca883c34d220d45562a485470a8a331a705ce0b22a933a628085150a1233a250fc23f048a287aa87c56709b1543628085151919416631e832d20b150c612082391449068635481a0a09f156ca18504da09a1d14827550b8b2649e490580b2aa13156c20f873eaa0f515c12794ab0fad54160829459267d540e12794aaaa0305ec5f854ff82f63f52a56c34f295953562f186c6a92f5354a4b8c1ea9ab1a6ca6a4f9ba9423e6c2e054fd899a3e1aa7dd1ab0322177c21b54f98032002c0bf54f78aba12ea071c2b901c5213e1a2884ea27b014489e54f58012001c05f54f3831e004c2d482629f37477c00e80bc9eff3dfc7b481b11f3553c60bb801f002a047416654efa33a098aa76d06124f21ceaa74d0370e2240e2071c0e329d153ae60884fd182d53a634682628b930d3c2e454a98aea02a4a5454e78ab612e2a72c5db0d95505619e9414a7e3040c9f854e3825e3ca40a554e1a52e3f529a9c55d067a02449a954df828e3ec40fe53ad86a24eb2a6ec0a526814eae1aa93aaa9b703b4a6654d98dce13d2a6bc57f243d42f68309279241646ac81d90bca9ab1a6460854d3a0c249e439e54d1a4ca00c4a67c01301f153361a8857902065006a00814ea44303b491054cb866a51fe1ac947ea9930cd498354c7864609baa62c03d03f9530e1918325167552d636d94b4a983123c2a054bf8db6123c27754bd9d263a541e88e8ea9771a4c39054b98db61b7c8f354b781da09baa5ac6df2601082e105829ca39318248e454b388d2035aa58c0ed25a152162d29484a95f514c36894ad8f321f64a2b54ab83920ca43b053838caa4e0aa2bc24f05aa515aa54c66328ed529e19587388617093c18554a58b62489a21dc0090875524e0488146849b))))) (q (q (q (ReplayFast.packedGroup 6 0x17642fd91df0b82003c446866d063e0c4c3968203018a103409d40c5a4c6345a016c705005a103420780c51be6467c69740c580061c14016840f0e621cbc3968779018a467c2ef8d270b9e347c8eb8045088e3512062c0030e0a00b43bc85ed081a184c6d28d17075e06fc0da84471b6e363c084928f00e2001437c8dfc805b000c3828613005a0e348cf8d2f018a1de468f43af8bda184c6a683af1a82181c0df8cfd1a864a3c03884b31aa6354469c86f925ae0b2a3bcc0470ef211046814779836a110468345cf9a4e06d4692438d815e19fa062c5c70bda111c6b18807101620ac436846f0ea6185a016c0af0cfe1c142f8802b0006184c2ef802d018a368c066838d1a96011c6c6438d8e0a02bc21b86130a661cb429e81b31a2a36d40388f650b9e37dc2608d61071a127c3fe8cc710561d3c23b40c58bda48da016c0af086e177c001802d10921de40da80c51a29212637a8d8d0e121c4c6c994d51b05031637a8613036a06cc6da80711eca37dc9188d61018a37e23bccda31b02341c0db87091b3201c46d445f18092111c0648778875f352c6a081b51a7900b6397872d26261d344dc40038e0a02bc21b86130e621cb40b88003005a37ec8cf85df0cb634cc6d3840f1a320ebc6fa85ed0b8e3ddc0df81b522b236e46c8886b00e24a3c4248616875f1cbc396813b23ce186c30c8c9d0e9a326a09dc98f137218943a689b6805b000c68c8705081a18e400180af086e19e430987310e5e05c42ec8d55088e11046a74003815e10dc38283a710ee111430987310e5e14cc396853d02e235948cf85df0cb60774001802d23ce264c4d383f5081e349c0df8d291eca01c4260813b1a6a127c4de402d8e0a11148cf80af086e1cc439685df0cb6077400186130b6600b42078d27037e06d46948cfb1a4a3d9403880330c1604ec69a818f1a6e010e13293f2805b1c14222919f015e10dc398872d0bbe196c0ee80030b8e0e9c3098c9707ea00b41c691590085000e6978da3019a000a016c5df233e00b40158d211ab2349c7b281bf1a51010e22285f10c2620141d7804301693596057867510ef111430987310e5e1cb40b885d91ace1114309872d0c361864652874d19451c1605786130e621cbc39681711b7e1c146e285d910ee371c3368dc9088a35942e085fd0e8a373243bc0af1b7e35bc6e484451ade37242f886131ad221dc40583af008635aa6b7c7051b8a176439787310bf6477c6b5c0b51a1535a63828dc50bb2184c0b88d9b1ad2179c2fd86011b92361431492449ad31cc4397872d1acf17046b2c9cd132618943a689c69aab325c4d38d549a8b1d3c4e64705815e36fc30985ed1aca35146b1880b10da366c30981bf036a36b46858d8500e2015492195a91b9a1c1430b4d658882342a6b1c049088e46f26afc72f0e5a1b1438f8ddf025a36c26acc7310e5e05c48cf85df1aaa34ba6abc7310e5e05c42ec8d558c3617022e7c5c70b9e37da43fc02b2b6104ee206840f1ac6467c69040af90fe02bc68a80af1abe04ec37a870f1a3606a62f18e00827702bc685813b015e1cbc3968d09035226c62f18fb1100309fca2e86ca835302bc2f6813b1a12171c30981a90bbe3d9468d8cff09da3bb20d4c0af1abe14f429984b910fe0e9c1fb86130e5a346c24c89b1195504ee43f80af059e51d2057cd5f10fe00cc0578fb100e204ec40081a91ab206fc6ab480190fe357c01980af00e204ec6d681b7252636120d4c61310fe357c01980af0bc63804038813b0bda1bd42e38800827736d494b812b1add02be6af887f0a6614f425c80af027635540d48d6e9aab04ac6da413ba65235840d481291add02be6af853d0a6612e401986130bda56a46aa8dcb027602bc94b8d708277184c4029159027635949948dbb037e36a26aad5a90bda357c309870f1aaa48bc0574d559e06357c38795a90a7a14cc25c80331aaa4a5c6b381b71ad135562f680331abe184c6b581a9265220046aa4d6ba52e35aa928c58b10a6370e40e94a89abf21fc6f58d5f0ff336cc0df8da0818b371477687f9018a200c92885e70c16180c6c68df5009e476c8c784c51b861bb2928c72f0dd21bac26282b123b636326afc87f074e37ac2f68d5e9b870a4433181989abf37acade8d131b86184c299853d006601c425c8def2b72357c928827d299d56e62e395b8ab7b370c6f585c70c2614cc29e83f700e212e46f793291abe56e6776915910d64ede3848616a65300cc13e81eb01f104266a68dc70092171c0844f65807a3d9292cd3b710b148c637e86f71bed3806397872d1f625174362487f8ce621fa6ffc7451a3921fe43f83ef00dd21fe2ec86130e621cbc299872d02e219c468c87451a3a17f42e0887f1f62412438c92f10d8921fe3968d1b1362268c3128a050e16344a309c3c50c2648c443f90352b5d21fe1e292310c2621fc7bc95ae886f14fc2998439233e10da43fc87f1bfe4ee49bb93a49bff14fc2998dff0b2610e4339843e9bff0c7c1898655040521fe43f92311a2921fe30992311bfe0f1443f90349bff34341e58d0a90ff184c91883c51a1a0f2c68585930d5e4ddc7bc4613878a54843094873863e0c4c0c4818f0bbe080a382c6f50e0a1be46d694d51b95212670086f91bfd184ea278d150c26513c68a88492b7a343a424c8490b4256e468581710bca) (ReplayFast.packedGroup 6 0x1a92021c0f30276000c2f285930a6614f40c383ed1be6010c0388f65097a19547e0404381e6000c0c383ed1b4637ac0218dd508b2172c35785e50b260de4398872f0a7214f46da81b31b1a475c3058df51bf213bc22287070996337405891971f81061e03780f38006061c2f281711a1a513c07941878e62000c1bc872f0bca06a48eb81870b9506a600185cb0c2656ec18f83191a0e340c68a85fb045e346422282110c362eba079cd071a2a55c407941878c1637fc68c413b8c7204ec22c867e8277000c2e585e70c26513c2fd8601027605ae1f6806e827734346838d191a0618a422282110cca463a062ca8308ca32f2057c75514cd00b67b284bc800700b422c84370006184c398872f02e202bc2ec944f1b7a34340b58dd7081a04ec6ec8d550882031209dc7310e5e17ec2e0872d027505ae001944f1b7a17640168459086e184c398872f0e5a05c48cf866d1a563764207813b0b8217f43a28ddc815f000c0578d0d000637546ce8f03030d03162248d46815f05c4057816b018a345c2ef95712b7503ce0da8d02818b015c13e83af035209f41c483af1bda05c4397873106f637ec30285c10bc637f424c80f30426171c0168459086e103c7bb915910d605c4397873106f618142e085e31bfa015c30986170bde03146c743af86f61cc439781710bbe55c42e086051b4e06d46c8438986f61cc439781711b8e37242ef86050b8109f60b8827d1b8e177cab88d9b036a361213ec6130bd200b42e380f30c2e21ac8ac8f7700ae05c40d4919f0bbe55c42e741a9a4c634c2079c37b005a116421b872f02e21bd40d4827d0e1e1c0c6fe8e0301e618248f3427d86f61cc429f85390a6605c46f68def0bbe1be48e48df0842714cc29e945d1f6212e20b5c0af06f600b422c84370e620c7c397831902e237cc6e2919f0bbe34bcab885c11b46103c6c68605019a37d41178211146902be02180ae818b05c4ab885e3098618348b180c50ff21c3c3938cc4818b14e429e9157261502be057837b005a184c398872f02e2345468c8d0b0c0a17042f18d1b018a05ac966886b22b20e24689416b9a2a17bc2f58d031a3a018c9219474818b1c3c68940af805a197431c84590cf1010e01992aa805b000c0168043015e05ac6ea40afa89e34341f78671075e3762021c02d0c22000c05780431b5e06fc6ce4043808651d2057c0c50086341c13e80ae818b166406285c30006184c6868ddb042645644358dd30e1e185c2f595ab251e37722ccc72f0e5a26c21d7c0330cba184c18f853906322214941806b1b0e351c11b8053042a2ebc519815d014e2ae213ec5390a7a1834261806322ae0ac427991628427000c6de86130a6614f40388ddb1dda356c25c9328818b000c30980c51b7a375c2ef8d9d0ce637546868033031e09940df81b51b5e361c947807104fa37746ed93f31ab5061e0da8d86818b513c062816b80863452084d1712b6503160b880c52ae2177c8b883e51a2d031605780431a0d02be0da8d0300870f94a90402d800605c46e7944f1bc200b46f185df2ae2367c0da8d88805b02bc0018dcf289e37840628de7005a36fc2e3861300863624261915705220ac46b68de90d0617ac30b886911061b642678dde8087000c6e780c51bce010c6df8109030e4aac6874109a89e37842f7816b0b8e0dc41bd86130e6214fc39785390a6605c48e48f650b8237a46ae86050d063bb44308de4818b000c6e7944f1bc21cbc39681710bc63ec4ab888011b1206dc6d84043886e010c69680f31bc603140848de6818b36fc2098735018903ce398872d2aa503163498dbf0a661cb429e8ddf0972126466340438006373ca278de11b7e184c01c920b031a09942f18de7005a02bc13e80431ab902be0018dcf289e0e346f040438b8e3bb43b491590b324b1a016c70f1bbd000e0578705000600b46f085c7018a379c02180f3042634b4905838d04fa3574adb915910d617b430993b6842702bc21b8705000600b46f080c51bce010c0798de30bda0dcc3098213207609f41c6cdb1037e367a109c5c710fe4564435918d0826379c299872d0a7a3574260849f16c626a4663863b10961a5430b40438c26467c2ef8d9f037e06d46878db11b1200cc9478f6510e637a40218d5c81e7077438280af000600b46f085c70c26378c1098de50c5203cc00180af005a378401c8d9f036a343c9498d888427000c0578705005a37840628de70b8e17b43098d9f037e06d46878db11b124a3c3038de909661be46b68617244a0b2a062c0c51b3d04262f1818d0066343a062c1bf1a1e01c46d8402d800602bc2ec802d1f623574a2e8d5e805b02bc00186130bb200b43368de51b3e467c69682131a921cc41d3872f0a7214f40b88de70212180402d923b0b82003c0c780c5276a414c1798de91ada13e437b89ea818b367c18983191b620dbc1b3870d018a25aa084c003015e379c016866d1bca367c3828613063e0c64299853d1b1208bc10881b31b623dac6ae84c1093e2ec44998d5681e734b4209864110fd00b6057867b000602bc6f185d90c261cc418f872f06260c6439681710bf61704007888d1b3e080c0168db106de0d9c4c5896b0e9a03163128984805b000c38280af0a661cb429e8f6b01e635742608de7093e1cd44f040038e0a02bc21b86130e621cbc0b88003005a)) (q (ReplayFast.packedGroup 6 0x247e2b4858a920b000c18f831303fd23460539476917f0cbc3fc489784b2500a442c379110a3b441e58eb2910b0dec1bc90d9224643ba441c37d06f219c4336953490ff4bb443bc58b102e2162439c0ed2b3d21a63ca858a90c3158489a47f985ee0dba386c35329b91b6691f86530682158c386814702be56141bf801710c245ac36c92650ff11b6636c856506fe03cc45f8919131e23c480e892e90c34b4c91f86530682158c3868147050616cc0108017001e0a0407980f9260e019c3fc899f2432145405847f986f60de41f98673262100a600180288713194491f437f871209941bf85ab001e48fc32987f890930cfc329873c90570cfc86b4629868e0da22dec55f0c510dfe1bf897f07120b8413289ff0b56005c00785bd00ce20ac4fb86c706021a6c756482b802e003c03380f31336201e3129310900755cc08294588c770df41bc86550c7520063f6934c8ffb0724056926c86ff16ac007838904ca0dfc3fcc91f0322234400b800f00ce1ea60bd8707848e39921bfc38904ca16ac007818f02be24144688333002e003c03387070aba0dfc09e81fd03a247044af89368ef30294712437f86f20dfc25d470784ca27fc38385ab0042003c2de89d70d9603e43508e488ed3156c393c653257501b6312806c8e27194c9ae470781ce0e24076870713ad1c36007801d2b0a50b404c470786f20dfca7b47058682051a380c2f10f510a2619782888df7157c0e746f98ab612ea36cc72d0ac644d2144c25905e20a22352c24112791a56312867e8ccb026c0a6465991b611944e646418f06034231dc561012e10fa288c09b01a10e361c685108c530df41bc92ca8c27005c00780668a2303cc288816512d517ae2bd84ee8a2303cc010800f003a1d443aa89a3133e15548b0920f0a220d0407c874102fd173e0dd81ad212d172e10990ae8b8715ec27845078e9e262a276c35b239911062aa84378af616420b7c4d71e1903ce07983c502dd03ce21b844101e613b42e585c30ce6145c4fb850713b6156c95d87571309172e27683c50b6616ac31385ce89db03cc21b84ed0b9e19cc91f44ed81e60dec1bc84370b56003c2e1867309da4cec0c7871f1cd239fc2e583c903723a322e5c1b91d1d170e1bd83790b33166427dc3c907a23ada276c44101e6144427d84370b6616ac1bd8017001e0de41bf867326761cec0c7852d1cd213bc276871d247639fc0d78e7c8a231ad42e540f3888203cc28889f713fe0de421b85eb0b860f241e88eb70ce619c475c8ebb0e6a1d1475e87191d7d17ae22080f30a2227dc4ff84370b9e19cc33895911dbe1c643a28ee28b870dec1bc8eb107ae3b1433986711d8e3b2439a87451d961c647664511888203cc3a689fe81e70f142d985ab01e6189c2e785110a671d3c50240f38e9e0f142dc85b30b5616f428985cf1d2614cc07988db048e249a299c5cf06f23ad41bf85c30a661c7c2ae84b88a673a9416e82e512ca4c544aa4437886e14ca2e7c37b06f255622e5c37906fe539a2e1c9e1070626e227dc9d113ca13ec4eb45999d620f5c76244418b3210dc1bc837b2b5e11022ccc37906f656bc299844186fa0dfc220453386f60de475a8ec3078e3b3a276c37b06fe55f2220c58f0b1a150221bc37b06f20fa475883cd1d650fa61e983c91d8105be00b800f00d105b60b6816f0ec10ebe19795a4871b0dec00b800f06f211fc03383f287132344012894e855726dc22e89c681e7189c00791df0caa344c74982ab1cde03cc9998e83287a0e240d98ea487130de475a827f1ed63b8425f8e452b22127c4f042ab86f63b0c689865502f206e4a9b8ea5034e3f4c91d82b10966486432c8ee31cb613d4ac884d713e1084e85d84d71fed08467bb83d509d9061e155928481e705cc2e091df001e00a2058cedb1cde06ec7494071a73a03640a340439ee6059a016c55528b5000e021802d00e236c46ef80030b9614e418c831d0a7a02c46f0944f0bfa180427782c5025604b46b68d5d2322343a058c043005a0e34038c071005a010c6ef80030d5e09942e585e50b26184c299853d04fe3d946f384bd1aba3f0424e80f31bc2171405886050c0e180c6e795ad030e37a2079c0030d5e09fc2f28f650a6614f425e8f790c36172a038c02d0086377c00185cb0d5e03cc6d8827f1bce1c3c37d807081e71c1c38b80719bd217f46f040438422084c03880431f6203ca13ec6df09dd084e00186af008609fc6848211912e000a079c12d19fd01c6079847d00e103ce02180030d5e03cc35e827f1b66172c309821100e3000c038903484231cb41c882110e021c4c6f885fd1bd50846658813b8e9e32d2079c0031ef201c61f58d128087000c2c980430bca3d94299853d097a50547e040438006010c1f483eb28e9010e0018593264e0c7c18985e510c6080a016c043005a18440d4402d805a010c00185cb0c0e0844109402d827603cc00185e50a6614f4038802c8353116433e413b8006179409d85931ef2010c3088fc10e620de439791d727ed04ee0018fc11ef2010c308859327ee010c09d8da1036a362a09dc0030bca03cc27b85cb0c063f0402186110276179c2c986130e5e1cb40d4807128cd084e6cc81b71b0108460da81bf1b0506a60d486551bf906a62e2870f0c2e19544348dd71b1e0014401804f2471061e341923923ca) (q (ReplayFast.packedGroup 6 0x4a2c3cd87990f3a1dbc3ec876d114e34cc4ab8d450d9a53c41af8067294224b40528e1e9a8b23ac1ab89790ae622dc2da801500361d2c6a280bf12e2458c0538f5d088a3d7a6a2c57308fe25c44b380a7281934ce36b82a09a5305846a087511343254c69489871216235c4f68323069255cc88d87eb269125063a889408b8f3514006801f092e03e42d685bf1a821b2c00a81611a66171c4c386a11a8d171e6a4890b05c616d400a8579299a258c4d085c701f604144f686e30efa28148be49a18a1a13f44d089ed0dc628126a4c6a1001a00546a3c0671c9134ce6a08d329a8b35040768d339a6625026a1c5510b21350696a83410aaa003400f80f9028e34f6006801b22c21d0404c4d3988f2164269bd3fb272934d635a911e9a671d444a94d318e9e252a697c17702e2258494d893e9a5b1cb41a091429a572484489869b124534a64a982e3130d349e123824b0482245c4888d2586b65012150c24f0541348e1af81d104660cf4190825f04c20e34045809100453486a388e131c0a38b268fca9f0da2297a509ce591c86049c7514a119426117450844fb804a29e21f4d57b07d213ec75846d38466510c4d442d782160b5c369834f225134762a687e09a3715bc23183a908a9346622f86409a1f152c9714d0d8922043c27949db8032004c4ed4d038ada502a0fcd2d103f24cfa1c6c1d1045a45041c681fc90630e0c20a45c7869211bea2c814e84e709cc8af4297820a4e9a0fcc8310f3107d60fa81f906410a4e14b829321110a567fe82951fd101d62f685c70796185a01bc3cf08de473c8de400f80ea00dc0074cff8b5e0bcc12c85b10b4a262a67ec05d07792ebe31686050b8128d634384ad0d9528ce05991ab040d2816312872093ff0e54049843893ef0c74396831300060a1436545958af616524f8c56d2722162a4f5c03b273a0e942f0874293cb18bc03c8406801f003c7f149e1801e54ca4edc00f2a71275e007957e93a3003c9e649cd801e54224e3c00f27d1068600781a0937b003c95c49b9801e52d24dbc00f297126c600793889353003c9ed49a7801e4f2a05bc00f016d268e00793dc933f003ca1d499b801e4d424c9c00f2625263e00791e69317003c9b94985801e4d5a4bfc00f26d925ae00792f492cb003c97d495f801e4baa4aac00f25e5253e00793009287003c974492f801e45a2487c00f23c1107e007841e91e3003c8d745c1801e1702011c00f0045236e8be85af080d11262248fab088e43da224c44508923e82462c2f32329221601a839e90c3000c68481b91a01184e00186131aea349c0f38da4900f000c0dd81b51ae51b660dd81ad1b191966470823911b918ee0018d0103c6345a309c0030c76184c6bd463b83c60784698461383ca348a2dec1ad1a0516ce29c853d20a613c22d5c5a50dd114ce0a384bb097a00ec2f084270741141e18d8311050907b60bd81ec84235504108438d801e177c989437f801648421bec7530eae31d21bcc37906fa3d0c2068f3a86fb104420990de86f343fc7a2840f21c5084664284fd191500764188814801f0e341bf800f0a0e22141a087410039070e31c923e8357171c10840f386b20de2010c2f12329005e1ad914e801f003c2d585330c260bdc0c7801700ce16cc079833128fe0df40d5838d06fe008431d8625038616f4897463b871a0dfc36c88da8c27005c007806701e614cc2d9833128fe0df40d5838d06fe50b4a8d862511b50df6079833128fe00842d9835b27c50dee973858a86f30bc47a540f391e203cc3098459118a0e341bf837b002e003c1bc9555100e1584430847b0cb21594034863b0a26162c42c890f0f060df433982472acd0df61be8379087e020497240f381e623c4403c38d06fe24bc309838d002e003c403848092330d5c99f48f1871a1b62079c15f118a157489a85650c260e341bf86d90cb211ec22c80f31232264c4788357127b029c445c247268105fe445817f037206ec0d6908e82ff05fc0d79084924f04e41ab9448921f1d3c4934613871a1b64309838d06fe236e079863a8c270dec1bc861307ea1894299c38d0a660dfa462c0f30e5a0e341bf863b118a005c007806726212316396838d06fe2314312892e918b03cc396838d0c760dfa352c2072ac23a42010c021071a0dfa2dcc1ad03763a12155c00303f905fe83d81b12145008615585b90d490076010800f003a05fa352c021001e0074283888502ff0d042b19433285a4c1c07c817e8cb31d3c46d42ab8e9e057c2c186d9121e236c15586a5002e003c00e80bf139a019c0538e2c8a671d4c29942ab8d4a16e43a988c50cb20aaa462c8c508d611b44c7465986f6005c00783790cb114ce2c188850db214ca49bd1032ae524ce79781b11e491c0619787008d4b19bc352923f0a0d22163ab875313091a9635285830db11a9635287530a66005c007880780ce201a441c24702f63c4a352c5b90b0612022dec74f0d4a236a2dcc5b90b6616ac1bd8017001e0de42de867108f619bc335874f247e141c3a9863b11b614cc0359567048e249c19881d12b4a063c0ff46598c4a4c2231dc74f134516f62de87530a66141c32c85b90b660df41bc863b11061584a9a84390cd60ccc1bd801706f256948cf9263040e22141fa894302f6246232cc4590b7a1d3c32c45078eae141a497c7530a65) (ReplayFast.packedGroup 6 0x54c4a5092651a4219cc6a447d7a2c205844598d2d100e1f5a454c01524ca22a23ebc3430fae1d544b0890712424feca2948b386824b4c69e8341100e15540068175002a05c40a3816503fa260448b806705de091c92e8e8a91530bfc7454495892a417a452c66f0461201e90785c68d3f340c05287848d2f4dc442b45a38d3e1a5c2d147d785da0b6c4b046eb82e605dc37182c48cb327743ad89d88c771d543a88a008c2715b48db443386920d1447342d78e9e261a14dc3392b15086e3a2821a852b119448f42938ac61c12092c1250c260d6c1ae8d272abd0496309835d06b2049414a830d02ee05c417b8287050a0a6c16b817305261c640bf429b802a45b214ac5bf0c260d642da86eb05ae0d6c1ae8015003e046c14a865902e605c414d86d102063f9c0d68fee8537248411c8938852b05cc14a86d1120e24e40ca81031fd10a560b990891ffa065408188e0852710cc14982951fe10a4e14d829320f510ce85482931ff90b5e092861306b224541ac8265061a0b5c37a82f71a5e258c3a7816512b50b5e1ac835b125608e421983590b7e16d43758171208225840b8874d05ae1bf43a2896323d640e4336903c88670d644b085bf0b6a1bac1ad892b047205cc21990890dfe420a219c35906b624ac11c830d002a05dc0b881af06d60a149328e8a824b184c1ad83590b5a16fc0b8812508661ccc31d86c70fae245449f892b047205ec81f47d78b5a16fc21987330c761b1c30983590b6a1bac092835b02e21f5c4888929127205ec36890788faf16b42df87330d8e05cc0ca9087213608e436889208c7710cc2e38d530866171c309835b0fae201c2e384330c7634c2403c5c70866184c1ac87f98e9e256a3ebc74f126910ce309835d08660d6c47088dd11c60d64473863b82e605c411c819502f6407a219c1250c260d6c219863b122110ce309801506ba0d6c00d80bd001a10cc03387d702e605c411c81951c4a407c052817b11651f5e006801500ce05cca3c88ae886710cc309835b002a006c1ae80bd06b2003400f8171122a258c49f88b5039208f4a648329014a249c7b380f904ce3d42219c01f0c260d6400a835d02360d6c00d80bd068616d42df86eb086624544b0893f116a08f405282e906d63e0a219c1730fae02943fc823d0866244a3fccf7d1f2a0a6c7ac47d78272234c45988af0da2541a31dc35906b624ac494813906ba005400f811b020618ec36cc797251518ee1ac835b12560b54127832906861f2c3b081df06d63fc2219d4af12410b5e4b0875312b50496309835b06b20d741a182a5024a248c4a9890b12c624ec0e483290272093c3b087972756235a092c74f024a171c309835b06b20d741a1891b1202256c49a894b049e04e4a55879728a50a9634992d2824b1a4c092802d054a24843a9891a854b0494309835906b60d741a182a512a2241c4b089390272093ca5587972756234a152c693005a0c343a9869312961a74a3089d2824b1a4c309835b06b20d741a18d2b1a9a10cca9781251402254c48589631276093c09c94ab0fae1d4c16b8d41054a27b2092c43306b20d6c1ae874d0db204e44038d4d0b7e16d43758693068605cc00a801f12a224e412794ab0f2e1d3c6a082a5024a279c08586d727523fbc1078ffc854b156418c8489213215ec152443386ba0d641ad83430c7610cc3fc874f1a81201e4b0869b127d1fe62dd85b508fa19ac33d46d9920e1a6c4714433940210cc23e87531a8118ee31d86d91a9a1a4c2dd85b50b5a16fc4f090990ff2254c4858963127627b419481390af20724452866313911fe62df85b50dd61fe431e8005100e258436b89e68c7735342a8863a8db3353434988a908f60e4436c80b30a7604f426048a9915211fc31dcd410e9e18ea454c5bf0b6a1bac21987f90c7a001440389610dae279c3a784371a81201e34d86d1127d1fe64d98944886728044a9890b12c624ec19481390af2093c36881c90fce22a4219874a8db311ec9cb461382ca184c36c874f0e9a27ca36ccd4b0c2605943968a010ea627ea31dc7531401184e3fc8d4b0e5a171c6aa8d4b002a1b6431c861324c618ec68346d99a961fe440386d90e3a355c39681711ab6254c3a28d589ab7352c3fc85c7100e1b6438e8d5702e21d3c3a2894b1ab305ec6bd866d1af9201e6a5831306dd1fe66a583130ff2352c189836f100e16d42d686271a9614e429e85bf05e21bac6ab8d591242258436b89e71ab64c946834d5b848e234a6accd4b0b7e16d43758d570e5a1d3436889629aaf05cc0b88dab1afe06b46ca48079a961b660b981710db2368c6ba81b11b011b660b98171100e1b646bc49b38d3626ca035c00d002a01aa6aac9231aa71d3c48d4d4d9a9a28044a9869d13b935366a689490d3225426a8c1b51ce1353e81481b520dd078682590a503c23cda6a6c69b0d4227626a5c333228535260b98171225d351e006801500cd35064f9894b0d3627ea694cfcf0e8a3f32447c17302ee223a2e4c6d70b91171e0b285c6928311fc9d745c782c2351c2e38d4112821d444ee4941928215ec8cd8d291a8b35142c84d47928215ec2e389750aa216440b08d291a8b16d400a847f22f934a62bd8015003e4444ace85949343220409e91b8928305846a089a11282058400f8015023a05cc0068d29116e23ac4bc810506ae)))) (q (q (ReplayFast.packedGroup 6 0x2eb23adc8fd02c21d6c3a7802483e74e3c07b8339285207cc142475b8eb623f40af8161262a29bc3ac8a708eb723f43ad88fd02c24c54485875d153d242e3ae802491fb4e3c07b82590672058447e89170eae242a490ca8508ba2a3a48bc0251541245609a878f01ad242e0af833904b203dc9c788fd02c2324c98a88f891fb480436193c491f31d4c64a428d84b23f6414648f183a20c3c12f81ff228200e401148ebaa2a3342473c1d102b523861a681950482085a46ec37506ee1f8246bc62508f60fea469c1510c8319043cd48cd85aa0b6c5f9487580ba21d245dd497183a33b43508cf8916f072411e9408916708f40e4938b26ca245a457c4cf0996400227dc4fb17f1223e01e933290b70c548a24807a00240242659004801b00344ec400f801a003a3fec00d175d1fe60068d228e83003467f4705801a275a375c00d1399196600689c6834300340d0463b801a26f22e3c00d1371170600689b68b7f003449045bb801a26a22dac00d122916b60068928893f00344cd449d801a263a219c00d124d107e006898485af00344bf42cb801a25aa15ec00d12c905de006895e82eb00344aa4173801a253a0b8c00d128504ce006892e824b003442d410b801a107a05ec00d11e101b600685c080470034011406b857a1cfa00dc17b24d5005633187fc801b351c0068741024a006c0b98171002a44bc03588070c4a233445d85131d2501ae00d88d2802b049445b8245115d00360068175002a498c00685bb0b6a16b42df806b02be34947cd406b80d605c40b9932f001a0494276815f0e0901ae006816500d600340ba801524c62374092833106de0d6416e87f912c501ae0068d471a0e0dac6a5401f836606e4731400d80d62384500806d05ae18ec0358015003e171c1798957001a23ac08d8103017900360b9800d002a05dc03388b7116644c42de8930817b05cc006801502e2019c72781ad1c9901b6035824b0ea2235a035c63b02e6003400a8171093e01ac03682cb002a007c38e8a010b8e15ec179811b09ea155c6a2406b80da0b2c0b9817102fe18ec312806b11ba042c37586e3111e02f432c410b85d60b744ab406d8c76127416782cb1402171c179806d11fa27b44df895912f20c9c2bb834f06d244748db406d893a0b2c50085c700da0bcc16780e7021610cc07b890b064e0da43f587ef22361e34ab988e711f2041c27e81329217242c4ee84fd1005042e4b888eb12ae15dc1a7810b2801127e033912e893b16d400a916302e605c40bf849d093e18ec31282eb12ce25c41d489788cb31c14712449f8c7623740b9817102fe1894035449d82e605c4819907f035e4272165c161140101b6500863b00da005400f85c705960bcc0b0811a859718ec2e3817702e20ce4142406d82e605c40368d47225d01b60b9817100da3f2481b90831fee06bc74990a100d625241e283ed07ce42e425f90ab215e127c4ba82cb0cb21c7485d406d801a005424e8e3d00da18ea463c5570b21127624e88c692931c7c31d48c782e204a47ea449d893a22c6094812d1fe1127624e88ab8252394224ec17702e201ac1f688ab0d2609a424e84bf26b62522455c63b0e3e04a47fd48898af6458a382c705118e22ac05688b082eb05d40b88889024924ee7398ee503623a1a31dc9810c76261a496c57b269d0b5e16b89ff11ad0b5e50082d71276261c4c085c7125a16ec2da85ad02e6003400a85bf02e205840338f9b11d602947118e21032a06bc4ab82f31c4d24ee2dd85b50b5a05cc00680150b7e1d4431d89fb1276242c2e38f9b014a019c1758e231c4e0654179896294030b5ca3d49818c761d344c049ff8ea222da4fdc16113f527de127876091a722dc3aa88d285af1d5c16b48dd91ba3a2a4f9c6e328a20be24f3c593007a12fa4f2c4c32ad5230633e862d0cfd0aee0c189d0856b0aec15a8320834f05c401181d7121e23040d3427f84fe0c1a4f0c25f2579276e2f28f6493b3156c35a904f0c96190c39f8721061e18648d185c092f7187c4bd44238a9e0ffc295407980f2108c8b7473d86821cf2090c00b000e0482165c2cb246a3bb24e9c2af054e03924e4c6af01652486179892093671cbc4fb41f5800607d24d8c56113fd268e1ea9122933f0c549ec498b80063c723b1c0030ec525862a8843692b7156c69a49538afe34324a8c33122d5252e00589da80430d640104907862e241a4a2c42913c924fe2ec92f8927319249c3493587ca4a82498c0031a0124ae0018d7492531cb4a15492786be262a491c33d29bd24861af89b082a704e40a9491f862a5572427c323109d246e1a794ae922f0cb49b4421d86aa087248ac2f3133d244e1aa8f48830b174c0c24279800609e2488c34f28ad241e18f89a29203098434848f59e360b22471c1d127051a7e11e869e8e830cfc3a048e191c2003400a806711b923860b9800d002a05c40d981b900ce398a46ec17302e222d673381ad1cf522a6168824f298d1d06329955a8e270cfc38947058e0a02a405388e08e0b24c405288f4803750b4006801b0e0a02640a18740817b005400d815901791f5e2b6901c8e0b003400a80670ac61c1409288b302e605c43eb912f1cf239940d788a91d161c7c96948b38496091c48b47d7824a1f5c9af8d2c8faf00542aa8d2d068222cc8b08d3d028e48fc0b087d706be) (ReplayFast.packedGroup 6 0x125c2cb83db06e2057c423897d119e25341a582e301da166c3f6882f054b0a94253459b87b64d3499b891c8b2f0d042b189eb052600fc06c83a50bba1cf220cc3db051210642cb854b0a9a26bc1c489fc8b2f0f6c1b8837711de20b425184f781da213a20cc3711b810f06012894c85130dc414484191b820a2420c8497098a0dcc27b8dd10782344227bc28908320dcc6e883e11a2110662a28571092e13142d0837106ee166c2cb859f06e623bc41e8419105a128c25080ed0e9e1d14351887d10f621c4435863f10ee13dc1e2861711ee0f841ef8eda91ef3b0c1f690f289ef0dcc27b90f51d8600d48dd44f787823b7c76e918b000e46ea1e0c057078213da43bc37106e621dc87290db1d6a015c8c5487786e2166c2cb8373078a185c86d8eb507ce4382144c5450ae20dc41ba828911ee21dc20a48f788d620ec20b88ad8eae22e220bc15f11590a26144846b0c721d3c91f88d8851315142b8837106ea0a240408877082d0a2614485450ae20dc41bb858b10aa20bc25180e705261d3c474c75713110a260af85450ae220ec1b8837706e6162c4298855107220bca8784a309421b5c07380ed0d260a22472c15f12f9213e4a6884787b6009446742a3832a0a8a41dc3db06ee0dd409c884f0ae624a441d876d108e15142a5897d13fa56144d7428991d20a2447248ef86ee0dd42b887e2907b0ddc1b9896488330ddc1b983750ae21b3c41e43db82ca0f6c20c896911de22e4231897291df0f6c4b983db129e0f6c46588b88fcb0ddc1b98375014e15dc3f248cb86ae2492461c57b243d22f6361902689c71a9c20f43db82c20f6c20c84e3117a230c456934f0af625fc46544e387b610641bb837306ea23dc4c688ef13224d3c1a48579272a029c2bd879b0f32265c3b7876d020a115c3a284e291ef0f6c20c88f708c625d4479847d269e261c2bd850311fd23de1ed89a511ee4d3c2bd897f1381261e1b883731d9e43b495390de930b0eec1de85a5000e0e824c0c3a12b1d255e030917c901f44fc7e1958a87b726044c3880f07b6102420c8755131e267448489c512ae116c4c2498f8aa2164429a86b5209e565482884bc930f0f6c2a892da9303058422c880f07b626044c292d50eaa23524c2c34b124a4b543aa89c493034b543aa890892ff140c427480f901e058420c897f11de26441a58151814e117c0a8497f88d20d2c3a88979921a24944e54975869224924b8c609051d258e0038d3a87b705841a583db12c60dd41bb89710272152c2bc87e10f2e106428688bd293e26424b8c4190a1a23ba1edc34b07b6258e47d8419132a232423489bb124b029c0a8480f8ea223621edc54b08320dc41bb837306ea249447788f70aea116c1ed880f0fc637046e892a71a2124962a5837106ee0dd409c857912e21f8c408882d0946155c2a5840908320dcc4b1892512ea40d41cf839d2a46001c2d2917d21ea3cfc0f3905c92eb0dc479d8751010e2362492c0e70aae152c4b18147067a1d44492496386e20dd4040841708b21d442c8857b12c525c609c837106ee0dd496986930942257c416496591ba3f421edc37106e60f6a4b1c9ef109e24324afc5790fc5237e78b84a2909f15cc49491b12ae5150e083884e883311fc4af854306e225944ba8555071225c445688f3069623dc22f916111be48fc1928249010e18e420c87551036258c3fa81cf06d20b8c47249718a8625944b8897582c224324b8c55525b51dce3fa877324360da24b3c25928a925963a8895e92c70584484495f82ca150c4a7c16111d905461b983750aee45d40a84543929e15e41b983750a86116423c89a512ca230a2a1c5430aaa253c2c8857b12c6259c4af89ac92cf0e242a1495f8af20d5c4af496392ce150c2aa85910af614dc29a894f0af20d5c4b893950f321db41c489ad1356258c49494c90a0a26d24b8c9a5134226ea4afd33f09fa257a4b1c57906ee0dcc4d6896d135604144b184e3136a1b3400649678a86253c1c488c2929f150c4a7847f12af15542c8857b0af20d5c1bb83731196041499f89670f32152c3b688c909c6136c96a86ff11a9253e2a1855508fe16442bd894f014e27042bc8357020a4cfc4b387990a961db44ab494f8af204e48b287970f361e6446e876f0eda152c4a789c112af26ec49492d50a0a27124a7c37306ea117c228454388fe150a41dc57302720ddc1ba84fd1a3a20ea2a1c96b129e04e41bb83750af2150c0828957139e34743cb91651196029c4e0495792d6150c082857906ae253c09c83770aa216444e085350a6e25c421189571195252602b92628a8715e44a7835712ce153c2a185910a6a14dc4a4816513421d444b64971934226b24a4c94f0af20d5c4b3854d02ca25224b5c57b118d259e09c837706ea14ac3cf814e929f253c4f7857b118e0dcc1ba8459139623642bb8965814e1144412879f22c9253e082857306ee0dcc1ba8357267e1e6c3cc876f0eda138c3a289cb129e115a4b1c5732ae614144afc7990eda24a24acc48d011a024c02b8022907720ec49449578f3e4e524aac5531a71253e05388d88fcb40b43f249498ea225da4a1c92910821e7c48c492fa0ea211a494c37706e6041426d49278afe4442485c2e5026d129e253851d095523e609e94c501f10286050875701421d3c47c45cf8b9e353a47eca730482)) (q (ReplayFast.packedGroup 6 0x15ac3a9874f19ee2c7c5bf947f18ae047c8db81030f361f0c3618bd3075e306c408c17b048e3f5425a8e508d8702940e488e08b5b127447842d98ac61c9a105c7970f321d843ec820a85a3065416c823f20f5077e2d6882d153a45844168a9d0b5a28a43618a6d0eaa2a6c9078a4d06960584969923f25aa0af41c48a170d26176c31c8643152218645408139106628ec334883b14ba0b4412781df10220ffc54448118a9616b433e894108b220c453b41df864a204440a881b0f561f343fa81df06d120ee3348755153618642d682d7033a20ec307483d82f60da43f687cb01da09c241dc231128233f2419c23b002a2a22416c75114da1b0e0b285ad95321d5c53685ad0d862a7454c875315360af44198a3b0cd220b2419ca990d862a743ab8a6d2b0a2a043f28a88905b2a643618a9d0ea62a6ca168a292866293491f864325a61acc3ab8a6d29922a442b5850901da567c52e82f505ae4184172817b20991f962b587e388ba1cf61ff873ba2be02b433190688d871d3c54c462fa95a46da164c301059116b60af8a168b43528c312867f1ede19f4301849c89b3062483089e6895303c444044a78bc20e72079c6e301e5128635e936287b70cd437543c18c4219fa1bbc55b02161cea1bac4610b150dc6827800d0c96190c0bac6df0db601b20a8c5ad0a8218bc8ad401d82ea0f6c00e89f502a2240c0af837082a305d41ed801d13ea05441b8c75512f905461ed8175003a27d445683db02ea56144d788cf07b605d41ab8150803b05d41ed84a113fa007448183c113aa213c2a6837106ee03b435084a906ea20b2250c3890782129c0ba83db135e007448189d509420dd609c837706ea257a250d23f0c724b4c349837106ee0dd4408882d083a12a404080e7052500761ed8175078227540af884712fa233c4a680ed0ea227f400e923f0ca6194448e8087135d00761ed817513aa0dc41bb837525a648fc34986390ca226bc253841d003a12a21e0c3db02ea0f04481815f094225f21e0c17507b6270c0ba83db25aa27f41e084d9119d0f060ba83db119e05d41ed83c1282a24742ae8025129a166c4be83331196051c1e083db02ea116423189990c4a0e4444083fb12b20fc22cdc2e3069234da26cc13907b626bc2cd845f0fc90f060ba83db09b225f419988cf02be240c07389c3014e0d5c1e0947f12ba040ca71459f8afe0b2c0ae44f783aa074c82f44d982ea0f6c250d2d510750a2631287290b8e46ca0bac2890e9e05d426c84f709420e2425344a18a1215ac3ab84a102be23ec09c88dd0f2e527c4dd44f78a12277a26cc1750512142446444a18a1225da20cc42d0b2d0dce1a084f725be20f414942a5811a024c011417582ea1d3c96a82a5121a057c47442a586ae052415241758e9e0a240ba8515140505d614483730ea6144c4ce856b06e20ddc1ba8175136a151c3ab8589247e260c31c815f082a24242d0881086e7145428089e885130a243a78372882f157488f437385121064361815f06e6105c2cf88fa882f0d942b5837106ee15149698693094220bc42a858b09b211ac20b4373ab0a1cf409c856b06e61d4c4da4373a99250cc4d5894701da0dca39ec1390ad60dc41bb83750a8e1f8c3a9882d10a64b4c2c5869308d6128446494c911a91b0e20c828902be24341ab82a488330a2447482890eae106227bc03f1ee246ec39e441985120dc41bb8375071225b42a3875325a648fc4c186930c724b544bb84a11066205c20a846b11710a9620c88d885130a241ed89e3054a0f061ed88cf05ca0f02152c3db054a25f441d84f707b60a944be834110f913de1ed82a512fa1b0c481857902720dc41bb837513aa1d444fe92d30d260e24253892e854b0f6c361890310e2275427b82a490e30f6c43886c31206157497883db0aba233c199814706ae21dc1ed88cf27ea10b44cc887b130d22b63a689fc90f7118c4e1487187b6233c1ed80e70d86240c2bc82a513aa03dc4a6959f12ba0d5c4388877935e05460a889c290e30d5c1ed837110e20bd4861839113862664231892490e30f6cac289fd0e9a27d2152c57902720f6c1b8887113fa0a9441b8793026d21c61bb83750a9a3c5c43846c387b6239436183db10ee21ec46783db06e248fc96986530ca2036448e89af010e3cea43ec3db0eaa4c1c4fa487b87b620ea43bc13d0d8521c61b883770a9a128a361c3db06e21b0c4ea815f12fa211c4a680ed0ea227f4149923f273a3f2a41ed39d0e791b0e1ed88e507b61b0c4ad883b8ea227f2361c3db0eaa27d2351c56309121b0c07b84bc8c7f124408780ef24e5070e0e1841c8b4304e43f1459b87b615242a789ae894f0f6c25389d50a9626ba253c5450a8e26aa20cc9cb08ca25e21b9c37106ee0dd42a288de85130a2420c8373094e1d5c2cd874f1311166e2cd8976894f04142d0437388320a2425383730b43057c47d859f0e9e24322cfd4c90ea624221b9c28908320dcc1bb856709b61db442b88ad0eae25dc2cd89890a92162c23289728b370d04983875313051366479958511d9129e1b983770ace136c420879f2515106614483db13aa0f6c2b884191286240a20cc3db0b360f6c20c92d513e910662b883db06ee0dcc367875509b225f4420815f0f3e2464481428987b620ec14489030832129c2cdc9fd07b6057c3a8897c894f) (q (ReplayFast.packedGroup 6 0x50cc15e94cb0e3e1c6c9ce866912ca305c5bd85d129fd259689784c32ace0fdc6538bf70a1203b46944829929a1fd404a95850ac61c9c2d181df23e2048c4148e248b4702543fa856325a61c9cac28165066a077c14982830b4645ac140896512e61d4c4b6cc1716f625b4664497398322df4665896d82f6021c7894965812a1fd49698293066a168c8b58281059e0d6c2b187270506561406c80e702ca253439694c929961c7ca6882770642259458d94cd18a925960ef912f098641acab383f72ada142465345a3812a0a4c3fa85630e4e56140b2894d03be25b44b287530b4525b604a87f525a6158c3938283299250cc15e94cb29a218644b481a3225d25a6009800701f1259658d8bcf0af220b24afcd03014a52624aec50916e5248e0e8892292b7006406f8fba929f46a4485494d82be1fd214ccce9053233ca481c41f0cf51fd604a83890fe923963c6890a8feb02543fa916103be23944818161129a09244a7494d929a253c4ad87551286332a4adc75519b9253e3aa8b7c929b1d5458e490391ca1fd40ef824b012a4b540b0920f25a61a4c91f863922c2077c1a5894d1206253c171859b269a32e466a87ed12b3021c0769214929f30046048943810e1e12481c34b1206250c59c494d96022c2c5578acd1626021c1ff845f05c6152c20d92332699239604a87f522c2077c6388b55010e31ec0b08aed11ca1e124a5c47907220fca4a3d147033a02da4a1d11b06460b8c9bf48e78f064d623fac0950712250c645809503be332466d88e7004a305ca168b7b010e09241a5832325aa48fc67386390a96485c40d87f52881239e3aa8cf2867f0cfc32988e71091250e04a83890eae31c40ef80950ac620ac5aa808708d64b4c349923f0c7215ac3a98c8d25aa50cc5f78c830a8e5504076858b10aa204c41793fe925f15142a38cc092530244011492584c6558c14944a981da1292246c48d09512476172813491db550c61548e58496091c5aa487790ee2daa425c5a5031d1d9e3b3884a86170cb40e4830a91ab1abc21f482991ca20a22d1cbd116fa2c743eb8cca812b077c28885a3012a05941258c8e812b077c2d18925012a2474647834b11aa2c7c66f939522361fac471936716fd02562d18bd303be02541a388d5163e02949d587550f36446c67b87830f861fac66f9381258a51343668305195e0da431282cf0e5102562d18bd3124a14440ef8c8f11da2c7c05293ab0f361e0c3e1847d19be00549c0944d258a08745bf86cd195e071c0c983310caa20cc33f820303fe33dc3108095031e1b440108c56924b168c0ef891d191e092c2d181df123a323c66688d5163e0d2466f857908be4ef23c2c45f014e1e1248ec1650a21244603794689207240c557490d8e5e46622d1c75111a5007600e85a28ed700743b5484b803a212a3b3c01d0ecd1d9600e8764921315dc4164903a93e2daa43ac8750cf923fe2e9833112a207448f780170c8e18049d9806d0e5e061a47dc33128fd23de2a686a1294d23ce04388ef839208f40f748ed82c61442474c47f0d291b4e1b18655066e07443e0889f0ee2241404a841f280e1b4a469c51102ca234a472c0a5014e2f02470c64122c91e163c2916491a7235428881df15da234c23e88e111c62d541ab8579065a31ec9ca87970f3a1f2c45388e50e9a3234312934f0a6a14dc4d08c8312821974334874b27361b341c98a050e52107c34982cf0d562fbc076817b04e123960ef8357014e238c5aa857918ca118c44548e18a22234c23e81df11aa2bb45d38c7b269e237c5aa823d0029237e32a8097237d234e0ef88d515da1444638854f11be0d5c2bc874d191a234c63d80a708be0ffc9ca87970f36204c3b7947708a219744a0867b18ca18e4037841507923b3a469c57906ae31c409c855708b211fc6328c7b014e0ffc9ca88d30f2e1e6c040808710261f843b78b550906114419e81d1228207f431c86470ce6163400184150a820f241e5840700fa3ea246fcc7103be23545768ba718f623762bb845f105923661f888d78c124e6a46ac1610a211e861c888d68a231e8467a85110ea2322a45cc655012e45ca3d0c74f1171096e0e8833d06c61f043b887a1083e08cc36980ef280e096c29e951e919f05f419c825905e6470c892894b0cb216ec45048cb812e50ba464c081271d22e62888757191d22b6232846b197122061238e6a90fb19a49cd487b8ea6332a43bc17b181114460af851102cd21c608189f0909f2df43d48c18908f05ec732483b8d721aa420f48338caa46ca418c465105b02941a986c384824d02288c1df0d86144467a8333105a2f3c4718cc916360d5c2bc8025182e1d344a88cf3059e51fc62a85d128a6093c3cd87990ede1f64488829d0e8a064c276809b290d20b60128c1716360d5c19993ab105a1d34679482d8f321f64a3f8c550ba20b541278811832a0a72288c6c303be20443a78b1f11c633342a3846b06ae0d6c0e88333102a25441d7947f059e306c62b824f0206514ca6693f113e21e64073877f19d61f642ae829d028e064c040851109d920463a78b1f03be2f4c9d587990fb21e6c3e1835706662054a3f8c5705ba2c7c199947f18ae040c0ef8bd3014a0654a2388e08d871b0c67a81df004a305c5bd83330e9a33cca3f811f0ba2204240ac7530e9e33da361c33303be) (ReplayFast.packedGroup 6 0x1fc4d6893880ff4d4c2ae8489076a0ecc1ee84b909760684078807e93bf18941fc83b312ed20a62448625252e019c02b84f50b821c6c414867e936b4b040618625078a1bd4262915513be23544bb845907ca0fac2c28927133a15b44a789678e9e2e3a2c2c2410b0a42bc8559083216e476c91280748b0b0904284858512ce20b47be819515b925de33e88c10cd5235646a84592662259cab48e9292cf14242c28927105a02a458448d58cfe34849ce83fa8bc7043c0af858311aa0ebca2888bf01860c5c9c18481133201bc2f188ebaa263a4a46ac10f02be0cc42c188d522d60dbc0618317270623ac9a9806f136923ae037810f066223541b78317270645544cc858309020d0c0af916b018623ec2d18d21073e04f42f18a1312ce03ec4f8897691ab043c47d815f0b0601bc475935311aa12044da80c306b6219c4ca84f50b8227ce38e867e91ab4d4c2ae8097282a232c46a8fb113b6565a4dac55d09121204690813d097644e488f48eb821e01bc47d815f0b0623ac471848113323b3c4bdc5090a261d3c65548eb91d61954a0a938311963d940ea8f6b0b4a26d2475c0c300de160c24089990b460e7c2f188eb0d4a41140d2860112f526763a78ac492ef1d3c4bb8b1915a62b8c1c182d51d3d23ae8aa858312ce11ac3a788ea92cf26744348966933b1d3c57d48698ada21a468149678e9e2ed249cd12f0b72354473149278e9e2f32352c5a31a421a949d291150cfd178e28485130ad62ec44168af4880b3f2485081271fed06ce0d98e8082eb178c0ba407f83aa008c202807e91fb04f450941b59d223a040da8ed090cb07f42ef8f648eb34fbc93145df8406177c0fe468f8a7a1a3c190407f804624a403f4633a83201b22d1c0912a4e3482087c78f285a043a299c0a9014a2c3a087c10f0b06028212dcbad0eb22eaa087d42d021e096c9bb874f0eae322412d87570e9e3204232810f0b065054471816701ce2eb44b388fd015230c416e85090b46035212dc10f0b06096c3ab874f19121514640846514b9096e0b3899d0dbe24e2087c10f2669055e3a78c76821f1d5c4bf810f28a2096c8aa874f0ad632046448c77175a1424928410f867a15fc53b84890aba4d4c4f9899d0b82043c0ba892703aa18cc4328157027a14cc25d862507ba19d253bc75712fe455452e4a6d8e9e2fd252ec7570e9e15ac644894f17e927ce30f86b90e4227cc3954793906e1e4c4854a4d87ae3aca51dc5a7031d27be1d389ee929f03b4284894f0b1528a64b4916c942f30a46128383184527ae50b89eb15d1285e05380a9156d280e1f8803507f1280633e867b0c3212724ffc6bb28f927f63f28a8c93f718242fe83f893eb12242778061243d27be2b483ff08ba11424f6c48925f927ae0528ba293d3535c4cdc6df1335279e30c8671277d278e7bc820093bf16c42d286df0d961c824dfd1d1137e2a524eeca3122be29a24ecc3f907e6175c1d249cf8406080401e890e939b01648b648cd939e23344e68c2e92cb259458b49cf919a273a4ebc1190222008a4eacbc7014e2b124e7c2ed05c62f8a4e6c2e917b5272e4e58bf3192a1a8464349cba40a2fd434c8bec84c7098c2d8923a92cf0bcc4b349c7867a0c84a0c81d10cd527162848a969387117454649c18a5e3bca4dfcaa30d4229424dec3a507ed26ee28485151529233616f88cc8caf096416646498cae192403649b98a92151454b49398afe1584244899d1272266a46ad11511a926de47180c2936b19ac33b49af8dce1b948ef4403880604ca4d6d3330d5e0fda4d5c6e70c1d26a62e089a58e420a0439449a3880a05d24bdced113463aca102c61d0c4601b20abd353067a08144f9897b031d043e19e810f022a055c0aa82cb01c6243c0459464933b122497e93530afe0cf490f8953022a055c0aa82cb121e2674045807f1fae4ada4d0c6af1e2212e24cec2f90e4924e63198938933712240d081750732564a4ccc46d08ca11ac64b499788da54924cad1711fb6453a4c4c98900d926460188292931b25a493f80f89313123c34849878032124482f4929811624a21d6c0570759260e0e881fc92ff11942358c6c92fb15142a38afe92f311942358cbc92ef50b45834975830e06744b9c49d120925b63a78af292cb1a8434c8ad092bb1d3c3a98aa2909f1d3c3a98b2490530fac25c478fa85a1de63ab874f14e5168e3c7813684ff168c13f80950fea158c393816503be20a43a98778908f061c486841f045d20a61238b7c8b47025415e861904fe1fd4a1994c90ac64aec393958502ca077c4148293060e048c2d14829812a0af430c827f0fea50cca6492d30ac61c9c0b281df050625a493285a38b461de61238b7a8b47091c4ae80b084ff02543fa856325764b4c393958502ca0cd40ef85a30ef245ac414827f0246213c423494da5a60af438f88ad8cd219f23bcc5a3012a1fd42b187272b0a05944a681df105247c4091884f16361de45e7484fab0a22b2414c5a3012a1fd496985630e4e56140b281df05260a0c41488ad12d920a645680248b4702543fa92d30ac64aec393958502ca253419a81df0b4604f497b9563023a20a48b5827f024625944278847804a305c4238b7a909f4aec19a916b04fe1c9c4b98701109e1454749497385fa214414c8e9292cb4b4c2b192bb066a45ac13f87272992)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d4c3039331105229dc51d817e8c0f1d3c5208a1d015a2a3a2d9c35d021e1da424480170aba4d4c0fd806f0b4626842ea45a38e9e144c53e435d821e005c2d1835d05b225721aec10f002e22fca1e831706ba4e0c3a78a41143a2a143f28a8e8b47043c00b847505b2257400b810f05b20cc4a3f85078ad60f8c3a78a1d14a62a5c4398a6287c71d3c4e2438d806600c42838eaa854f28fc0568a8c83f73c6c960877d0dc60bd402f91a4828b0514103403980720a4a03fc3b30c3a01fa0fbca7f299254aa0dcc929027a4af203fc6df0c1d019681a935503fd005e23a810f00ca0cc41ad895103a201fc0dc81fb05fa25d403f810f00ca2544198835b08ea07440dc81fb05fa07dc00b8669083e12742ef890523c647ec02e805909e907ee4a8835b03a20cc43e083dd03f6107c995898283ef25448f7866906b6074419881b9071a127417e8905272506e6486877105f906cea0a809710c906963a98b7280cb043c0328655120a0cc49c1941511960c6c18b836f1ed63d9433b85a5138d04460d291270c0219da032c10f00fe11d4032870112f20b644278b1d0b661dec585938f01022382032c475021e019403f833103660b64427811112f206e41f283ef0cee193c9f281f706b20dbc1678607054e13d20fbc2fd273205fa0dcc07f00ca043c23a867b036619f430d849d091e044449f92b307ce188416c884f0b66030c7c48fa5040e2c2c0dc855d09720a9c54e411180fe043c23a82d9109e16cc06181b3066207dc2d1835906de1a9499886730c420f8c30384f502322a6c08889cf0dc91a9678d9277055e13d22d9c0a5014e1d4c5e245a388b20b6458e82fd0ef62c2c49392c126a6029c4af933083ef043c061806500fe0cc433e867b0b46348430d911503ee127458f82fd034a25e44da41b38b0611d4087806500fe0cc403784811332030c690867d0cf607dc0d986a505fa3c6c2d9818692bf19cc999930c926b1d3c5ec49278a2a2dca3bdc56d16fd1b960a3956d0aba2c2a319c75316f9181e37286e70c6514ce2998bc5014e2b0a23ac15f021d080e5268ed080cb043c032815f018505362b490fc828b424c59c4065821e0cc4032866d0bf60514380866b03aa2a020a2c0650bf619b432e807f021e0cc43388bc1294a19ac0ea81ff040600e49d283dd06ba0514a2f847509e90516087835d062a01fc198836b05b204f40a2884f1c164bc42f1924d029a544a1eec90506624e4c1b74065821e0cc41ee835906de019449a86070cde24143bd84f50dce0aa44e3460787ba0194087833106b20dbc8d382cf05b25294a0d870100fe19fc4bb864f0c061b1c9f28607010204f420b892708ca11ac4af4927a2aa213c2b68b09124e253c84a8b8d0d322e3a303c84f03fa0c6c1668979054f15b458e80fb252e4d4c58586970b1501961ee810f0b060cc41ac836f294a1c0458984810cde24145e789e115360ed40328607054e271a5e7c9050402080c357831b138e18141fb4baf86ae27c2589c67f1a42193c4c987fd13c22a6c03243dd80fe2f041ee8935021e057c468d45f09e90f76a52807f1782043c32e833102be0b645d7808b07ba19fc32787fd109e2c740a683f9133223421eec58308b212044278b1d11a22c2c0a6855d07ba0ed409992f0926b24d4302897691a315b42c5886910a6446c40e91b7162623445cb4bc1a292180c9134baf8cba348422c866f109e2c7448282030ada0c6c18b89c70c0a180c0a68b7f90d2162c429911b236e527c5cb414d8ada13d407d851516e6029c0a6879b0ede51dc5bec74f19a52dce3a78ce496d714542848cc492672d548ee80c912652d567b38f8d03623df259cd081036242d209dc5130a2a04ea58fc35912192c4e2b68b12963b15242a3875319a52c4e68191b717292c2e3a9874f0a1233c24d7c9af05992c2668180a50c8116b60cd85ad06410e361ad833123de13b41c6819b13c11fe6276819b0ff116b6130819d0b591a7634e8b188c670aa43194afd8a3654b4416897c95db151c2a28cc48df3122437c4add8a5a48b24afcbb712be2bf24bcc75312f11dee8d6877b252d2b362d4914c92bf09044af41b39d4606cc5668ed10c02189c2ec820703723a42566c1bf1d212abe2448acd155e01a24d5c3b313551d0e44a8f710e852b3601a803109752abe029805722212a768ff84f4953704644f04a2982be28a414949e1925204f408889e09533270425e45cf8b9e40dc84181b1216d2a46232846d15131d3c65245a1814a168200cc019001652742cf4a81a792080a53bc17502fd06ce75181b31d2129764ef872a937b517c90989bc93bf0fc449183f882eb1ca40ba872a936b56641034923806a55d246acf5709dd20ce0e88331224245422f1ce931d1604b471e45a1814e2f1a03fd42d021e057c47d85e30c4a01fc1d7834310ce16842e0872109ea270449183b523c516861ad81d1066245442c2c1ff01221d648f1805d13590d0e1ad81d1066219848f7800727de0ed41fc89ad282501fe08785e3106618941e288fb02be1bd419884c5018601fca2882f7117e27fc8aa85a1062e0d0c7ff92c108b223541f28585124e2674284856d0b1627c4429810322364e545cb407f821e178c312833100fe0dbca51872b062e17040ad407f821e057c06185e31066189447d92c1136a15749a9882913be) (ReplayFast.packedGroup 6 0x1d3c2b58bbf299221945dc8b890a12057c15e8abb0c321b7c439895f17291d0e37288f5015653240af923f057a192c30c86df10324b4c349923f0c7202ac0af81f7126a15aca6485471052162c42988552236204c417885f06ae053ca2980fb10d61d0c6878b92926b11742358a3691eb07dc05588f502be267247ac74f03ee23d45ce8a41002e2ccc04394530f362f1c0538d1891eb02ac3728871866651fa372c1f70dca1d4c5de46e583ee085c3a98017147e2cc42358087247e18e43728b8d10a22f2c28487d78a4a4d62372c46b08cf021c1239359282207b210bc753126907de10b85870156119c37294c902be2bf40fb46e5842e151c00b851b01561b940af8753047a151c3eb46e58a8e1d4c54146078ea62bb228dc75316cd119e10b85870a3602ac58e815f11ea20b4a95424d90e22d2210bc46706aa02ac1268607299221944bc821712ea07240af92d315fe2b2456c86930a121b924bac01702be2aaa10bc01706aa15ac4c881c912ea142415e89a1047a4eac05288690f361f0c10b92030326197403f8998934329244398a5893232d145b18b3712ff14244394979849a181ca6580aa8c0f005c233875301562a0c5b389790ea6181a4bcc15f1609181e11e8606849b119c3a780ab049a1d3c233801716d22a1411e8015197d09360af8b0680430d640e4823d06aa04e49d580a50f3609343e18329042e301c0c9802092eb04e45b18c4117fe514c3f187968faf2c14303c0151979119e3eb8607057a1b7c30c923f0c9602aca64815f08ce206643f87e5876626f427a446781561f5c303815f057a53242c1848108ce25d406187e5258220624bac6df0c32257e17a872888cf119c22e846b14e9181e05580170fae057c3a7856b12de25d430380c3047225e4312887f258225fc17b945112be3e047d481b71f3125fe5aa84b52661181e3a78607014a22dc588497981861d3c4b7856b0b0612044bc806f0a26162c716885911ce181a4bccca50e7a2bea4bacb710e7a2ad21bdc51306f652ca3f2c5130a122bd43f28c9e92df11ac490495f8e9e0f8c2848b79116e336249fc46708ba3292151c2dd05451f5e055815f0ea61d3c3eb80aa8fc70d54a8147d78fc60b6449f87d7156622dc58747d78fae1f945b7493f93fa286a3f1c56b19ca1f8c59248d391a632fa43fc6e310fd23d64be94c92861234ea648cb690ff0bd4a5145158a2a14245bb486b8dc60bd447a877c90cb0cd435b933b287a22fc17b83152549217e55c8d0f157920a6289850917611f9e30d867c8e872af4a298b9883670cf40d94741807e1d0a352c6a52581053622e814c8cbf1ccc46941f3863607ca1c2c35107090cfea1e833e8c57005c13f45e787c24a9a283c35f0e8112ae2f08a34870f140491e4385820e34ca055c757015505c622e87be815702ac087c97f0a0d040619d81710e7d02ae3ab80ab021e2e8455b877b0ada151c3a9835717560dc45d2850913e2162c07d810310aa2e44409882f25a648fc15e86930c72343c5cf83b30ef902ae3ab810f015625b408087be84a71d3c63541018fca055a07ec2d5226502ae1c3856d105202ac1b8955718de14242c588532236457c63640ab870e20a42b1834125a648fc0e793070d2618e43f2854706a615b409c896f17d631e415e942d01da14242f38b5113e2162c0e48329020203f4429885510be1f9c88d882f04a6459425584a501560e14293865f0c5520a63a9837d0fca31fa3b3c50913e10e1e0878ae70a8e15ac3a98af106e22bac284858b10aa215c417878d28660e1c5638ae501da0af41d986df09ea03ec098438786e22bac1c19433158e03b4969869309550e161c383850ecd20668598fa5041e4242372c0ed06522062087c7570dca043c3dfc74f1901043e3728157021e1b943bc874f175a22dc5ad477b8e9e2eb23b4c74f19111b962b18341021e1b945a78ba118da15ac1aa866303920df453380a9047a4b143e392d3260e073c3df851f0a4e1a4c6378be9105e12a628484a88dcb043c2b1872d0afe151c3b48371057a50cc91f92d30b5e18e434989870ef62e8c5348b5118f22fac372856b039208f4284832903de454c2c5477b8a8e15a43bd8a31174a1c4c284887e8ef71dec2849551116e2d4a3bdc5690a8e158c396858b10a6215440e8813105e4bb4040829301ce03e400484070a82120c25294a914d51da630e87690ee31d4c5d547698ad2151c087931b0ed2162c28a88b716b11da6429881d29524c6a292c5470f021e0c4098859083614942c54713964e021c5d046e598da021c5a8461d8ea631fa283ca6708ba29a20c8c7af0d7601b201cc191007a00e2259c02f132107ee3b2886a802f043c0fd833103a2005c25988fb0e0252544ae44b383f6043c198835b06de074400b84b30c3a09e4283461d821e07ec198835b06de12cc17e45078e262572259c1fb021e0ebc259886702be4674a7a883323c6017428385c109e9141e1ad81d1066224140ff8fbf064112ce0fd810f075e0cfc00b833106b60dbc0e891ef09da198433480110026001c25988330b3e14b429c813d06423f5c88f850689670d6c17b868f0966130c27845ad83a216b22d9d4f30cc10d763a78a7c83f7043c1ae8769002e07ec23ad45112b907ee087835d0ed2005c4ae810f06ba07ec2d9862508ea030c3b480170aba)) (q (ReplayFast.packedGroup 6 0x30c23ebc74f191d14460b8942d0b0611760af80a082e350b401c856b0a8e160c22e874f0a2214043eb8829020a0d5c0b889f08faf23ec28085470fae2b8c4b6846b0b16204642b878d067d1f5e2808547020a0d5c48c89f10f3a1164235893f114e25d43128f2727591e0688d87d512322b8c1c28ad28d471e7445393ac88bb15ac427881508ba0692332c75318411176280854708ba162c429911b0ff625722d6c107020a28321b8c34d06e114a652282e914e1146e0eb887289530cdc0e882ab22610276191824502f60274184826a894b021c90b8bea88cf2d4c043921718f1069e0d3890d0c9e127420f91c68837460c07c41a783a20d8419e9141120a022c2d68321045a02ec478418386c20bcc12c9417066e506416b8f4b021a044c07d91950262039c8e182850d7a26cc0c181a726f90dc616e8810867f041c0c042f181da0e1a07ed43325aa282ca588a148157550c3678c2e80ff1b3c570400da09e0034325864305ad00e63ab80ab01fa00e41be815706e24b4ca19872d06820cfcaab8c6f0d261a9c5f48b4f0a120ca4076807f184a0d4416a8515049e2b9c2948363038e1994190407f807203f4055837d02ae50cc5f482bd0cd20dc463795570ad60674533807f132e253a0c0c2dd026900e6199803908b202ac07e818122d625343a7892108ca32fa0c0c03901fa1d4c062403982be1d3c055803901fa160c199887122d60604a6482f08303005c2b583af150a2c1c5b48c49180e0d5c28a841a8073057c055875301fa1d3c669833522d62a0c2b580170a362c14969923f06ae190c01c860710d6042c33482310136222a01cc75301fa1d3c66980ab160a0d5c19a916b0072311c0c0810316d627c201cc75301fa1d3c66980ab247e192c3218b0506ae0cd48b58a830ad6005c28d8701180a00e40bd8207129e222c3378cc5013621ac118441b9116029c46941818d460bf207ec8e701fa1d5c087414d8e9e25ba07ec18101fa239c0a680ab0eae106c2528371286648fc31c84a90a12119c5f644a9810e1f5a252c1810156053447380fd0836021c3a9875718fe48fc31c92ed10361e1c9ac441b8ad61d5c1b18547263a29a41b8955114d6162c4298855103a20bca19923f25a60af452286390d261b7c076841b094a045c24184a8830303f44738017049a0dc42a38757286623d207ec8e70ef2005c49a80870b0602840a685470eae15ac3a78c8126b21e043c187cb102621640c0858b070214243b484890aba4c0c97e92f1097229b461880e70d260ca407e49358eae1d3c5ad48e782be0532372c58b11ce2162254c57f02ba13e404d89ee8837151c3e58813105e1b9404392ed0836149c5f584a918f11b9652a8a6b0dca291247ac01716a623d459a45a3a42627021bdc24703d905362c1814d02cd0a862a38a0708d624d20a6c0ab029a005c2c1893d075e21c44af85a312da15ac3a78ae315a60d44194824f05aa021c2358547048e4d640bd837b0efe1e043c18afb0faa1f2c42c8625054209ac094858a92db1d3c50e495f8a8e281c235874f156a532449a493d909e1f94493923f0c721d4c292c08708d64d64233852515a22144a8849278ea6286a3f2c753156505362c1814d02cd09363ab875316b105360558583049a21c40a685a3a9920cd48b582f1a47e0af44a6864b0ce61b7c3f28480829b02ac126887106b622fc2d1874f06ae0534235856d12be24f4627414d8e9e15b400b8b3f169618bc8db87450f362dc43b7814c849b168c0558927049a4b4c91f8639066a45ac00b875305e20bf4140829325ee558c091811b010e11ac9ac82471c7a22ac29242f1a5a648fc321864b0c720cd48b5872d06b60bc4423831b03ae25b4043846b26b2119c2928509182525b61ad8990849b0cd48b5846b002e151c3a98357133225b41264999a47e190c32592d3066a45ac396835b08d615b400b854705e2211c59e831b03ae253c5bb8991821621ac33486e712ff0b3489d8230924f168c00b89271249257e8db88e70f35249e043846b0ada151c9ac82470f0621642c58785124d24963a787531709168e2c185a302cd19967ee89248b4702ac2d1845908ba19944908335129a45aa490c74f124119963a98a8c8b470d6c2b680170a8e199445f895f10e2168c1b8833522d6534c91f82bd25a60b3c4a6871f0cde1b7c4bf91b702060d3c3cb879913e21f2c3ec85090542292a4bfca4314b605ec28490730e8a41c22d1c5470cca21c41ad88bf12be15b44ba91b702060d3c3cb879913e21f2c3ec85a30c4a0ccc8b582cf054225e63a78a5285430ca4150824f02f61b34a5d826c92eb1d3c531495f802e28843a78a2f06e2532c51385151445199600b895d247e4b4c349895f0ea60cd48b583570cca298408189f1137625b642882fc8ccb190c325833522d60d6c396856d002e1c04423927914a20c6c194817b040e19bc33986650b1626eca9e83db10d626aa332c2cf10a6215488d87cb0cca09c40768a9492bf1d4c516414d814e053249acaa5155a23d62b5894e90e70d7c8ec466586b60f6c43586690dce0b3411880fb0cc921ae42883db033a0bf23f3c6690fcd067e0cf82308dcb0b54372485f800616b2414c75712d920661798efe8e870b9490446e5849e0ca4a5b45158ada25fa126c515049907de41a87c4815707dc05586e50e86) (q (ReplayFast.packedGroup 6 0x5614427410d848204323b8c46d10d11d9e05680a5151d1d7e30f87208ebb15242a28b1881fb15242a28cd881e703cc07e896684b7140412d40fd81fa56143b840fd8ee20d9407980fd171103ce3a780f284b71d7c3fd40f38f2a009c12d88d3041e03cc5e9810512321e643c68021041e140417b832f02fa1d745ce825911f651b4a01475d8a020602079c0f306ae29044769451179a1d743b340f381f6040c0798b9c91db11945e348d3841e26723cac02726691dee3ab877a84b7096c0109585042d1d7e3ca82948ebb15242a28bcc84b70084a1f825b0ebe1d7244ec9eb1461009e0af80270ee31d5c5c380210ee21bec3bd46c18b621b02332c74f0cc9215699b8020906b05fc25a951a8f8b561401040278eae009c0af87c48fcb1d3c59f47c78e9e303a3e2c021071229b2391c9d128050f0631093de86db11ec1e041f7847a07242b480a908ca480c3e387c50a3e20d414a4113815623b2013c15f004d043623280a924b20a52013c021287e1d5c010877903ee02543df874f06aa160c05086630152009c9bb875b126a30c40e4823d11a5009e23285010ad6158419c95451912162c3f2885310aa30c444e881d105e0bcc3a58d1b0d9a31ac01386250226043439182a506d907de3a787790b06028400b9451126a551464481c9047a1efc28492c503ee0a52473c6cf0dae2982391c7e525a230c434982f30e4512862bf84a10e6210040b4437586ea29f2469c6d712251d763ae8bd883a7074c90e44a18afe1af44f484890942266c3908115230a13ba455c465189d222e36e93788abf039ca0a420f839e157c010420d87120082105c1390206082c0a5820f041a49ba43dc349126d21ae93c902b0ced1e3e3c7902f0c2212d4812951a9093081c93c8a32840755ec10183d307b23ada41fced11d9e0f4476048298a1a140c6734827807e0e8240dd3c12ae92006558817b159d12ae25587208fcb0a8441f93ac8fbf3a4c4558e3c885f10bc63347db8c0601b214cc7db05310a862b882a08fb714149f547d786ae1b3c14b47d586fa45f230ec3210c3a03e239ec5790e791e3e851902b205d1e2e190822305991e2617191370a491cee1a094d28dcb15d439d46d5849e1e243ef87450fb2441a351c5a70c4d18ce30f841e8c3b00240ed46078aa212f22a3c6a3104d129630f864f0cfd07b60f682e10f6a20021c3c387077511ae12785c888cf47bc995846687bb07441ad83310ca621241ee815a88cf53d4419438799fa0df6302833fa2e208c20fcc32b13ed055e794833e818b041c0828ad880430084062815703f24b540af87572aad07e625281f902af008406285450a3a129401c815725aa24bc4be8501020a0d5c26e86d718821d5ca65955682af008406284a5007221ec28087530c0e151c42886d51809043e3cc878d030103163a984a500720084087943304fe07e428080c4821f00841a085630e7e1a4c3ab84a50072055c13f81f925aa057c5f48c6f01da043c1c341f982be0df20abc0210ac60d0439f86930eae12940ab850108d64b5423394cb17d22b9c637835703f1119e2338ac915fe2b64a5883850fb620da233c10512320d5c30e8bff08ce2f7a30ec7990fb21e5c41794b1070a3102235c1570a021d4c25280c58a8e03142354157807209fa010c74f0eae129401c81570c66333428086e502be0ebc17b8b070c3a2efc542810506ae23ec98a8b69198e008436693fc8dcb057c37247818f160602372c4a5180e00e46668501160e1b5608289190d6f1e643c6891c867750f419d461d820a24643a78799177e31243ec86d70545151e3a98b048a4b0b8c1918368894b1d5c07e41f981da07e2235c105175d119e36b93fc85e3093c1b8424d8cb2051a0b8cc270752308a0a6c107020a2b5207ec03902e2093407e815f0ad60534a1987d728661de449a846b0a8e140437242a1820e1b5c36a414d807205c412680fd02be15ac2a3827f0a02053491f92d325aa18e434982a1021e162c1788855148a204c25242f18d2614042a3858b10aa204c41794b108ce29aa150ca25166a2d4c23582f0829b00e40b880fd02be09fc280856b0a8e24d43c7877881fb05c41269335007209fc2b580fd2866053430e40fd8a4a00e4a6494cb04fe4b4c349856b0a8e03f42358a1106ae24643cb8799105e1f6415086d7070a0a5c52542a194b652c452140fda5a61a4c28085470b16214c42a8859223620bc3c1891901fa4d6415042c5858a097c08e4525807209fc280856b0a8e1d3c35b878110a6162c2358a1d14a6149453146b78e9e140417a861d08d624fc5298a2f0c4a05ec172904720c21caa30ec74f0a02151c2c5885310b2446c3c18919156a4d644b6433b86761adc99d82f304b24a92292c6d70c5d09360b880390faa14940af856b049a543491f86390a8e160c98f846b010e162c42a881325da1872292c17100721f5491f863904fe14043a980390ad61f542a3881b08d6162c429911b123214943f2481b8a021d4c2a38927020a0d5c4e189f08fab249440a856b0a02151c4ae878f88d61b920b8d42d02e1144635094b0830718e4a534171807205c4288815f0fae14042b585470e9e1f545fa878f08d6060c2c547d58f1e1d3c280854708d6162c42987d5070a30c440e81a7175a52a43df41a786c20cf40e881a68307215c3c68183067e) (ReplayFast.packedGroup 6 0x11ec3d08391091a0fc402b82a52372100c7ef446d842e160c10680a0842f0084ac2851f08da13fc0af821689ff1d3c59942178a3e11b4ac2899d0ada0994199856108de085c046824702f60b942ac84ff1cca01bc3d1805308f60ed410384f508ca1b343178b9689ff091c27f455985ea399c037946308f621fc000451f8666099432a94152706232c482803d06360c5c1b78f6b0cee212c4e3446d82be0994199856108de5614046846d012a147c2ac874f0ad62ad4416846516e11566046856b0e9e072411e83290ac20cccac2817b05ca156417a8e6528be01bc3d1805708f613d410386cd08ca1d5a2acc3550e9e56146bb8e670daa01bc23d887f0c7e081a28fd585109e15b441881a488db0994199856108de5614046874f0a3e11b455a451f811a131411e84ff82f63994037946308f60002237d20b2076051a236c501020a1adc9c2435d8ace11b427f858a811b00841c4808c8303024c48e408d8ef2057c0464093804214241ae85590f2902363c0896d0ee21e6488d878d10a600841a9895d0ef215841ae851f08b20604046809510fe25d416a8103026902364ae86250ac20d743bc83330ad61314082846f01ce03b40a3879501260234246839100464e6c1db958088df0b94237451f8ad6147c2c5435d92ba144c284850106ba1e5404a847b26c60e4497086a911e2068228fc51f0a921b9454747958e9e2a5a0c0c74f03011e063a78a408ee325b43a791650ecf1d9c520476980a604723adc78106e11d5e588862f189d0b8619182e1269118a619182e10c511d4e3a78be50c262b4a138c32902f60b9413841758cce05d2169c32b047205ec0e4834d049e0b4c94f8735255d0b1e18782c68e4b041408383748e471d3c56947058316521443546fb872e4e6a379c75714d91aee0b991be8d3f0d7c73640ab898a02aa139c57704e51966ac3898e853333a414c46378a2620a2288c54d0a21171e33688fe83a70cd48b540f381e62e2a047c08f03a516ce18d85b28b7f0d7c42345bb8a8a253a035c72f00d5141e0bd8c1485cf0b9c0bd824724d51306194817b09810276170809c89830b4ca4844a19fea42cc26690ac8927405488084cd21e10f062d283c088eb241c31b4461807646fa080c563247e190c080445d8a9215145bc42538986094c91d443380b25202197d0c709ae434209dd23b0461005e00b8020821f4bdc14940e5883e09641798507086605cc4838f4e802f039413280170b06043c22e813a83e71d5c3b4413ba87e2c2c280943f0b062054050813b065e07cc8b5410f81ca099400b8583021e11761d78166821f03942c1816708ba50fc380810e8513298c1238b4a821f043c144445da87e0394427443186ae0a5a087c103021e184a0abc50102ae184a1b6c3572681094e30584f483e74d8c140889a81cb099400b80e50da600820bec75704a50396072802081df14d498140e581ca0db4132801709424dd41c3938f01021d6c4288095075e1de40868465126a1af40f9806f059e091c22e8e911d1e041c21883a91d3630fa072c02104ca005c07780bb01720db437d817d02be19642dd89d102aa039424989350ef20bdc03482470fbd11762808914821b1d5c3df40ef8042099400b836306da22fc37d845d05e60ce4086817d114224d43bc824708c211d4382819f01de4e3412e891f083e1bcc3af40ef8df60d8c45f877901de01bc02a862508f624cc0a240ef82fa1584690847b12f603ba23ac88d0b8e0632230c56106721aec35582810d3e1c7c20f941f028d11761b68265002e0d8c19c8461021a09fc23a845d0e4911d635d86ab05ee107c11989070c3201bc23a43e38a0e1aec35585bf120e05cc20f8f4e83e71d6c2ac86bd06c603dc0be81f307c60a2c8758593098116662cc955889833414260469f8d761aac38f841f0cf918fe4558a628b8f009c39045879dc6396c26b8ec281df0ce40a3956d01de16ea23ac5012a95118612c83630672233c92085be836707440d9445d804e4f5418d825d286e08ca1f1c339017202ec32c872286db00842c1943f08b90bde23d87e702e60db4481420fa026135c876419f8cd2067a0c0c461151d04361b1863f02fa16ec450859e804f16a42d286f2802f1e5438087950302009c079801701860434082820f098a047c28082f712ea02947b042f786a64cfc3cc87d905ba0654a25410d8a020bdc107875d0e9e04321bac74f15c506063ca8701002e03cc013879506ea0d4c99f87990f1a041428083e303020a221f1c7c50f290dd64698020821b2c440868a1c85ef0bdc197920723e5005e13f801711d90a263a9874f18b903f63a7875319e1005e3ca80f30072561407e84750072561400b83750b8e161ca28828886eb00e4ac2801728a21624144c92511921a7a07ec0392b0a005c07e89b912ba0bdc1f1958512ba1d3c2b68a8f22be446c429828906e911862308a7c81fb00e4ac287710b8e15242a280fd03ee2de23b8c0392b0a2c2c17b80392b0a2c2c144897a8b8f15b4a05911b10a61e6c3e180a52b0a0d4c3b8829510d211643a98b7305ee1d3cac28b71194a23d431294a30cba171c33a48f5847a480a476c0f3004e23d447649218cf619f430c817291eb1d3c00b80390df6287455a94511632142458881f786aa198c0fb48ed91da1e52478c173222d23b6013803911a7)))) (q (q (ReplayFast.packedGroup 6 0x45cc471870901524cdc429941502ce039c33189ed004a2044425865f002e100a4bac76705aa1b9214ac97505da0ba414a4975908e0b8c40080250ea60bb4492496f8bae177433f430f861e51aa217c751124d005e00b842e9177005c45d44fb802e13ea01bc017006d25b600b8d1e92cf005c98b45d1802e17424b2c01729d5257e00b8ff892bb005c9a1494f802e5092022c0170089253600b89f8927f005c52f493d802e28f249bc017165d24d600b8ac09267005c5eb492f802e33e2493c01719a1249600b8a6e923f005c65d4917802e333a23bc01708ed146600b8518922b005c5cd490f802e2f82483c0171889240e00b8c3a9203005c61648ff802e3162479c01718b523c600b8ca891db005c54948e5802e330a469c0171629233e00b8c509193005c64248bf802e2f22455c01719dd228600b8cac9137005c58d488d802e33d243fc01715ed21e600b8b0290d3005c56f485f802e2b3a42cc01715dd215e00b8b2090ab005c50c4853802e324a427c01718e5212e00b8c66908f005c6484831802e2cea414c0171805208600b8a4e902b005c6084811802e2fc2400c01718391fee00b8c1e8fcb005c51547c7802e2d1a3e2c01717051efe00b8ab08f43005c5b64795802e2d923c0c01716ad1dee00b8b748ef3005c5c04773802e338a3b8c01719ad1d9e00b8c4a8ebb005c63e4757802e2a2a3a9c017153d1d3e00b8aa08e4b005c5dd4723802e2f0a384c01717511c1e00b8bd48de7005c58646e5802e302a36ec01719c11b5600b8b228d8f005c65946b7802e328234ec01719311a6600b8cb08d2f005c53c4665802e2fe2320c017176518ae00b8b5c8c270224a66808101ce562a2efc5df0c2618ac0d89007099a432a31fc06100a60fd2315d08b099a3faa309d0d3036242322efd04710f2410a2e6c7550ea232d22ddc74d18d1162e31d913a8b13193c0c04583a1da408c809456d89e24aa4279456b8e5e1cc4036456985d60b7452a4567818638920f1c30d0b9907860f081e303ca3c522afc017168e1b5c5bd4559802e1d4455045498492250a2a2c0172839147e28f8acb0d322b4a28fc69b0d3910661fc841907ed10b62168fc28a2b005ca808b56847708ec00b93ba8a27005c400401b802e1f2c3da8a4f003628aa19fc28f067d142600b94c28a0f005c5ab824714dd140600b8c6709ff005c3aa8cb089533a8c0658e268477005c5378a2b047628f2246c33d121e24a40fe446d802e28f450c93811515119e4b28b2482b71b1c327815a88cb1b74480445d8e12442a1bad38b26ca526a1aec24903d90d1e00b89168577005ca374025802e009214ac01714de00945f84289847a2d3a0f9c01703e5096e121834722064e12106c54b242d07ce0bd8b46834b0ca4479417d83a20cdc25482bb03f900a68a7817d2656066c0ce80091306177c014418183a20d7c486841f02fb07441af890d229e067442f849d03fd055e19e89292281008650e8021158905162d08766821b0744233403993aa008605480a51621005e10680210072005c37940218f8a005c010815f0289008601c80210cca052408687e511f618ac3a98501020a1e643c6855f026104360a4810d0072199443887530f361e0c12387c708ca029c06a414580721c8a086c03912f103f60b9847b0879034617187728073083401c4093810e220a01cc039021a024c01c81f30ef211942b485ba811b0cf48a04089814e19043ee403981fa02341ad809304ca0ccc0af947f034a022404a862b0072158423780d10c4a11ec17b867d0e5e1b6c39086890642088c2e7858902890346132833308de057c03780d10a8a152422e85070e0d0346548856b12f616ec0be8465052a216442b87830f1a242c07381470102034497280a7155902260468181004202340af80fd066651fc8b582cf0512024c0d291b30c7202242a285490eba055c62940898a021c9448e878d10ae159c12d858b02fa022431f815716210a26049808d00de131408f8289034b1e544b6851512e905f63a78cd881fb024c07e854512ba2c2c076890b0f1a215c23640938126160c0508021054a05f4289808d11c624d4132806f02f642f47374093811a024c0c0c8e30041024e046833306b60dbc2ae82650302025401c8093034a1234237806f06ba1ea48bc435d8a263a4c05895370e3a45c482984f4834b02340c08095012615740af884f034a029c492833304ca11bc0bd82471ece44f473240938072057c199835b06de1574132895d12da51fc246809308de25d403781030baa396c82980b083030084046815f066613fca3f8181098a047c1ad836f059e0a9403782898e4a13141c3828915120d747288549048e2dc21aec5010d2e0d72144c25b0a920a241d48c3f08d62bea144ce8f1cae041c144425b88ca14042b3825b0b1620441ba44ff8302057c42781a5020a140435b87fa8303057c199895d12da51fc082897503023ca4309448d85ee1aa49b1446d852a069210bcafb03ef527c652408d842e07dc046942d0ef502360fb885503ee18ac2b38217011a11b40f9810d08ca16ea236c1f7042e00843158501011a505445c80e7021a05f405486630807346c472882083ef085c0fb820d0ef507de10b81f7041a24d20fbc20d011a11b410b840303e614240fb440380420a940be851303ef07dc08642a58c4a) (ReplayFast.packedGroup 6 0x6a6043815f10f101de0d2815f06520b5400d9585066a1cb491f92d30c72190c0d495631fae073c49a8077039208f447783210f660dac6cb9064839f48fc31c958510f20ca412783350e5a0d6c19081c706a2073c3d987bb0f561fa429092170de5073e91f863906f506a69698693247e18e419482d5049e0a4c073826f0f9e1ee41bd41a5a53a06a42bc95850272073c12983dd034a46dc3cb82d904221f9449e87e31041084616c9585042220a445b8830842315e420c94c9042222fa20cc579236e1e643ec810305e1069649f8907122a243c9d587970f6a50b491f87c70c7206921eec2530af20f7449f882112da18ba1eec1cf04a615e4ac2813907ba46dc3cb84190e0e20043f182d90ef1106648d86d101e64e0437243dd920e24549d5879b0ede52a43b34253839e0524012886512da11b20e7c1d3059e158c1298851004a073c476893f217e1d4a129c14925a6074c167835b07ba0824ac283350e5a006c32b94c9057a1c7c2cb80930cd218dc149956325ee046c7eb832103ae02fc11884c304a610642cc827f120611ac27d46378292006c09e8969087628a405f82312ada130c129863707ee09fc4b2846b1205195e17e81d28bdf204c043854b242e1b922d5c0a5014e1c8a0d4c8f30e9e00943fd82d502060d3c2bc891b08d624bc44685ab06b6500407380ed066622ac1b7855d091212ec0a3911f0ee6178404086a90e3e107c0d480888b5723cc081834f0e9e00943fd824f05aa514c3cc87d9129e0a7215dc2bb1021166e3cb87990fb20a748318760890f0d3c09c87ab038e4fc21e7c74d0ef10bbe3a686dc84a320fc32b83cf1d8507ee8bd917c83d321dc0f0c105020e2b6a062c947018a310a0e2c5a90b5502de2b580b681470b9405141c185ca217a0ccc74d10ad03fe3fd80db8e9a2002060c1e12869028e1778800813f092c05187f10f0626d406a408581da13f4485407380e6195412580250ff60b8c4719415012e1584499877301ce18a43f887ef0f061e34a2680d5025e1b1c22c80fb22e602cc8df928712d21abc060808392f60572039c8e3126602a43b9404b8ee6028c3f8878326c2249c039877308c600943fd817b04960b8c191836501461fb43f887ef0f6a1f2c3c187b10f1a07140e08083019e07a404f830904d603ac02580a0810700943fd817b05c6092c05187f10f6207040e287ef0f1a1fb43e587b508c6020c042804b0eaa24ba025c5ef0d8e05ec1718323129a1bd415288ab01da09ac097809d04a2012c0fd92cc8147092c01280ff0ff501ce01287fb0b361b540bd81dd04960b8c1b292e501aa02040398085013602a4051884901b61ec43f880ff8696149206dc7fb038a070430885ef0326036c17c883481b72534148941b033211ec3fa87a70d8e15c43b283a90a06094407480ff090e136c06d8840936b117c3b948b78dca22dc0794477881e3ddc9238476936711fc31283f10e523dbcabb49ab9c0e04a470449a18c4a11fc3028603133b277c502466b8c5a4c143354981933a2602458c74d18ed101620288b11f6604ac7e3499dab1e00fcac445bb8b9a16ec635499b9cde399c0958e4c81c71654071911086ab0d2c1aa870893330cf4a494987930e212a4cbc6650d321a6c3634991832a2e824c7c95d124a08fc49e498d8a8a1e024c3c7510d8d260e012881090f70bac43d43cf8cae0f3c76d4657907e0f641e68ec48593195c16448af915e43324bec4cb099a406a4bdc30d284d25e617582ef05ba30ba4add0c5219e103c79b4947818a040c580489b85d60b746124205840a0ecc3be83f702321e8a3d4c4890236484c8b689870976169c1d047938a064032364c34526d5197e244849101f1167e1af8946811f0a3c8be83bb011e001c2cf461d80764ac22e7d59b1d25147ea9189e28a2313f4288429f8aee18ba0a7c57906ae0a7c0a7451185c603b4401431d8ef205ec400428582be215a13bc2e5104108e67298e5b025a38ea0cfc51f08cd048e23e867e82170c74001828480d70ccc2b1915b0c861cfcac2872d02160a4c1b5956300ee0c8403582f51fad042e199856322b6190c39f872d06d6256c08582f5299209dc30e410b8666158c8ad86430e5a0dac4ad806b03b6002408580f880d70dac19985630e7e456c2ed806b0d92042e199856322b6190c0af94c90dd6059409180c30215048e42a87e5002b24f411c80150ead042e17e81650e76057c0858123126e1ea407941238482399471280a50a25042e0b295850ac61cb40af833309661e8c037826d252e024c00880570c3609040ed8b5523f602942e784f51136141442b4093896600940f58123052603e439d83330ac61e8c42e915b0e7e190c085819f126e03cc0498724880724dc44080f284db12cc949421182060d3c16a80ed2801006e0af8855127e208400d874f05aa08443a994c929b623b2108c15f1236215200dc33302be215449f8821042223b42ae82d502060cac399824f069e15e4945862f0b921e5c3cc896d012a1f2c3ec829d0806039c0a3911f01021a4c35486b904da064c41082d505e206b449e801b06b6107c8a7440385aa5332108c2d50656093c07686a104de3f143e4401982f6393200bc09711f60094408933710a6005c46480ed282a238c0b380190cbe08443c9851080330d84a0d80191319005e47d86550eba)) (q (ReplayFast.packedGroup 6 0xd5c3fa933f03d21d5488d87510fd60b8453e800d14f507a63aa83650ea2081410d865703d22fea10dc357267e446c3f58751001a2ff410d85110b920c0c364421b86ae4cfc3aa911b0fd61d449a6823b0f361f0c08285b5262a2ed46558243014a096c27e93fd060a086a11dcb5f001a2d82102ca7d148e483c53d41e9a87e16ea0c3c39d074611849a7410f8a5e49c204ec3bb0b6216bc1de801100261252006c09d0e660034039920f02ca0be204ec733001a01cc8b0920f013a48fc15e86730e52182c41a409d801a1ccc0398441071202744d99161241e1cec15e86190e52182c488409d8e660034039920f22c246ac22085550b2215f408f8535021e027406c803f25b2522482a953a821f4acc2f3806f0e561ad452e409d9336284c11c80c503d2117c2d681de80e30b745ed400d813a01c491f864b0c860b5c3298651067608ec396834125a60af43538619021e003414995630e52478c06881870cb2216c08e859e830f0af411d8619247e192c32182d70e5a0d04038833b0ca60034149872901a2183c2aa8945021e1e8c0b28a1f0cfa25043ef858d09ce0ef2068c19d101a061a006d23f0c96190c15e861905ae1ca4038800d067648fc3258643057a10ec329810f25a61a9c1a0809d05ae08ec39680bf01a2067432c885b23ee167a068c33b247e194c3218071057a1864087800d087615541a087a30e76059439681db143e061c897409d82c201c6a65816725a61a4c96a923f0ca60cec03884e30fca2084476892506960ca4122883c80e348fc328833b0682194c08785630f464b4c353869325aa01c415e864b0c860b5c31c85ef0a12114c04e88310f2a1dec076854b068e034441b8ebf29620e0c3fa82050c55027691f8653067618e432892d525a61a4c2f7850904920d7441488e5069602721aec34b06b917be40887811192213c04385ef0f6e0dea2f7c0ed0f9a09c2229c745247e194c19d85090ca24b4c34992d50c721d1c3a4845304920d7441488e5013b149407687ed0f6a1f2c04e435d8492021c1ae88150bde1fb4271836888a7142441887950ef603b42a5845304fe52c441b824b01a1114ea0d87a101360d1c22f83ff08a6034441246a19df23bc42668efa84771aa411d44e385d60b94408423b8e661acc039833b0d4248fc32586530c860b5ca6587210d4e138c4c9823b0e0a01bc89746a18e661acc039800d0d421b6c50183f12a7648fa36dc60505791b4640d939a8d6748fc32586a922c21acc96986a709c6264c0b2920f0e76287c89746b380de48fc32892d30d6a1a9c4d081768d53186415e40459f663edc7dc8fb5008a3d32350c66f247d138e35984e28cb30d7c220923f021e0af4337819d287208c232bcc9b0d320d942dd916116be021c1248785194515262ca89f5252114462888c2302ca240a288c5490a222b5a2a4c161120514462a481490eaa144461e45498cae240c23e9161186630d452b854916851446481851117ba483c32b451195ae240c3a88c3f0cb2110461b85111871195e3a88c3e8c6f0e84ad3839e8a87414c157805f04ae19f2290c06700de015c1f845078f4a178409284ad08020e82236c1b7110e164c83e42538dea094a233c74d00e5100e056875687bb144c05383498dca05ec3d0434580ba4b22137c2a104de119a150c2a113960f741a286a113960d242018419a2361fac1704403a72a33921eec75119e10d161a282a113950d163a88c208543059445d426f82c622ea129c74d0e0d07b60f9890e83931e043aa8778834b16ac49a80a90de504560f1822c81a7122436d86a9153101de252841f140101ce03b807301a64c7c0d2892528664b4ca1685090d2604520d2c925285a09143f24115924a24fc1a2931f28664b54410825311d9034e0398077034a04541ee85631056034c4c18781120207241c4923f25aa213c31c88c9010e48820e4c2650e76240416a88590f020d042b182fb03921c2428a8f6901761e8c73341c99202211c36881c912261d72069c0d3069607b413785250fe21e0c3f687cb25a61a4c45480e705260204067426f8eaa23fa0f6c34b0a4a1fb41718389247e4b4c96a86390d2607b43e3890712b2233a0f6d2d30d2648fc31c92d5069614943f687cb1152039c07682930ef602040f640d3804a20c448782db0fa21fac3f888390f0609bc15e838925aa20a440a8597010e52cc15080d309f61fd422c92e087bb01cc03b942d068d0456039942d022909be01282ba822b01cc03b811484a7093c12942138eba02a4384411582ce0454109425381da1e22109c34712be0d042b187f5004a0be474587a324fa015c0878ff1213a1bb42668212822b026c2b1834104a60d8ca4681150f4609bc1a3c24b0a0d09be01282f912be3a2a129c95f0476009439d82f90f1e100c7458515015209b49f08766821f0d04983838912d2043a039c077034a23cc42986d50e9e0d1c3fd8253111a09bc1b18073013652341ee81d121d501ce429874f00e60f7602587c480e71d3c42980730647027c493426f8ee6214c3a783470ff60c8c47982db068a24cc12183690fd61ef44a7821c84a71b5c12585428347082411f81a327c101de0d2807702be1b5203bc1a500ee00940af885480ef0b640d281a900ee08460af88688353057c3df4077834a073c00d9585035201da0e7c15f10bd) (q (ReplayFast.packedGroup 6 0x4ac72c4003800640d47bc842102d10bc6ab3801885cf494c93a822c857b0ea400c425384a624ca151c505012a0ecca6c4295802a057c471834684fb25bc1d242778c4a2672072c3e305e6043c4ff846501c909ce5538b590fae2d4a128c64d04a205ca138c7e722c5044e3768eaf0496044a132c36310ce43aa128c56b2981093647f82d5100108ee79c80cd21a108d611a8aa30eaa29ca11ac74d0ea229c210fc0cb019a3bd210dc3f904a20062102c95b1e62103479941f783061cec1c4800d052a00544b381c9010e0c0478a817b057507a61fa83e90031074e2cc80188307009400a401b8706006200ac01b002a4c7a00dc015124a00342ac401580361c0400a40bd89c2148c26f401b80361d3c3a8892502be215449f84670ea60054a2987990fb21e6c3e18103075e24f41a8819505460dc43a283090806087a00dc73300e5005600a89250ab20054006931e802b060c3a9801b06b2057c42a8333104209dc3a6874f0e5a158c393923f25a653b43f285db0c861a4c0bd801503a616fc18d81d7017a07a447683db0cd206744bf41e98a1e03b43c88270817b02f415982b10bfa1b9c7f0810503bd00560c187530e9a1d3c2b187270fca057c00a8854830721c400d417186720932021c1330085054619c86ee829700645c88c2b02e2047c1c3814d0f2502962bd91490a91006600c8165014904ee2b0823505064b72052c01902761a5c01284fb0666158405288e30c5611bc0bd824700de3992052c0190d2e1904120815f10fe02940378566803307a44258161029609fc0f48c610aea212c532813b15ca05441ab87990f3a1f6445380190d9a1d2c14b865d18c611f41c485bb269e14d49818be7070a144424f867a803307a45328c6102a21e744538ae506ae212c0a5827f020a029c2ba813b03061d2c2a386cf0a22086c0fb84cb040a08ec22c934f11be3d8400c80c2847708140f4814b04fe2b941ab8a6518c205443ce88a70aea060c3a586cf0436151c288884b020a029c09d847d1ebe030c4db801990320062102c1e9109629940a5838f18c22b94053820506fe04ec23e91c51c5908361c78fa4840b07a4572835714ca31840a8879d114e15d40c1874b029609fc0fb84cb09a20e9c367821b0f361f0c3cb80a70272212c09d845908861f841c48c6b1a3a1cdc631934f11be2d341c788f508923eb441d8b9e83ef07a40a5827f15ca0d5c5328c6102a21e74453857503061d2c367821b0f321db43cd876f10960414053813b0ac2115422b845907fa149c26d84fd269e043c63188df26062d345f3801920460dfc1c794fb02f63db200cc1e917ce2d34a85806f0031060e0f48ae5109629940a5827f020a3184053813b0e8a11f40c1844503ee3d8c67e901083ef408c1c78fa283073e9c1c790148297052c09d415183d2527c572414b83d224b4425413b829607a40fb8c5f027631841ff81e914ca117c5cf866304e6099209dc1f7029607a45328c5f18c215d422f83ff02a22d348b0816118d62b942a78139293e029c3cb879b0f321e7c44987e10ede1e34241947708a219741d385bb027615ec04a820509a6131c6319303123a2f9a09dc14b03d20584572813918be4584635854f067a07440328c610aea155c09d820518c64c0c25d84b917ce04f43498183228104ee27784f104fa1b8c4338433027505460f481f718c229940a58c5f0aae021c11d8ae5293e1e5c409938b18d600341a0915b02a218e41068c62847705840a541f782ca052e0f4884b029619041ad815f10fe0ccc34e869709f600940fb82bd0c560744032874d043651fc8b58511059e093c2e488a1299a1a3c07394f704750af627d832b0d2e00940f4884b06b6021c31e82bd28fe45ac28882cf049e0dec24387b2857b18f434b80870a9e1ccc4cb92571132205c90b86b683ef1a5c0f4884b0d3a1b1c2b182d90c56021c0fb414b8d2e07a4425869d029618ac04382bd0d8e158c0fb42bd91661ada0a5c1e91096057c43f833305b21b1c8868697014a13ec1a981e9109651fc288810302961e643ec82f084cb058457242178a3610ea0f4c75103d20af45b08a7d06960bac9a687eb22360b9c10b41e9857a1d440f482e715f507a63a882bd060a2ed42bc830304ca155c41681e908b210da182c305057a1d445fe833706ca16ec18182650b6a14444718c9d05b6329422f8612866b1954091430585ce0af43a88afb06060d2c652841928450c0e15e875114f90b9e0b08264857b00343aa821a84cb0d944c3800d09fd096e12d870b0dee117212dc25b22261bfc884425b8dfa1c44887423b8cca03b4478415182a2059411d41518476054410d87550b7645845a6423b82a2086c315825b0ab620aa0a8c4090436054434b8755010e212c15e855b03ef0cd427d82650d2e0774933824702f6220c97b92631cc905460fb879702a208ea0fbc1f705ce1a5c3cd878326c21ada173c16504361d3418188510eaa1f2c3da8be714ca021c969869305cd0c0e363823b82ca16ea0fbc21b04761d340fb8a7c857b086c12dc74d0d8d08ee0a88697293e1ada0a8c3410e5a4a2c07d855d1232514c13f85110af6122446186e702a1086e11d821b18d108ee0b2869884371a6410d816115f1086e2e683890cae29ea102cc5f18ca4cf463041e986ca1d440f48501001a1b1a0f4c2eb06ca) (ReplayFast.packedGroup 6 0x6dc262800107c240cc29391ca835715240db820700de40c42908f1307de40cc1f381ab207114860db84c50a4112660379037099a40cc1f383e1256a06dc26288d6801f06dc2628001040e01bc81b83ef20660f9c1f08345207240c481e8717025a17a40d58fbd1e26003c7ea88d925690fbe0db84c5000214cc81b41b7a06e01bc1f79039093240bc0db901f025a4a547de455990ba3d9a24cc06f07ca40cc1f7855b29d201bc1f290330ab23ef40189293203e013c1f790390bda0ec4404884507d640c424c90368ab301bc1f7903907ca40cc1f59031206e126c3fb87ff108a53a42ad83d689330f5c24b84990ab1156e81b84c5099a156c293d0370996133429390408ab749f47ea4559a07e0a04a6841698af605a22a4c505206d14ce26691a11fa914b691283b08a53043c2e1452785663f52291d03d088a00da290c7ad0001147600383a289c3215c26ec74d0da912de40384b72192135c86a44b7899a22ba22bc5010b0d112e89e912a888311fc22044438a42080a218c23901b2080a20ec1650029105608f837f23ee225a1bcc593257e467c3e943778002399a171cefb02563bc213cc72b0e52147c33e420d90d24a3449a41c392825224474862d0a3e528a0a9c66709c103be0778aeb02a61d4458c415381de2bac0068755162d03be0b288d2817b09e4357408d802a15942be857b141e29a40ef808d02a6083453580ef148a0a9415e8501020a24643cd87990ede1f643b68385017a136c52a86cd0a4e222c3a28457015a28c42689019204643da0a9c08d071208d2046c1c314ce00542bd81df14d215f450782e3041a29ac20e800d14e603bc522832b011a116422d862512321e5c44981530d260ddc39c415381de291400a857b03be0834535857d141e24643cc87d9070a295431285390a5a14d425c8607291228141cb8379027e0b5c8fd86310ce90236171800d14e603bc5228a67041a29ac20e801514d20ffc2bd81df0afa283c0a98a31020a023420a86d8811b18e431e808d144903be10680ef14d5105644988130a5a14d420a94a707021a4c25c441d8a9e4b5453942e394e200542be8a0f06ae15ec0ef8505086229ac9c782e30e9a29cc14980e72a09070e20e81c314d5107620e8430838710745338015010214d40e18381027a4b0a0e1ca71002a29a41ff857b03be15f45078505020a1b3c1ab891909ba1e5c11a851d1026070a20ec081002a29a453383ff0af6077c2be8a0f0a6a08340068a6b14e6153c221847f0c4a04f448c92c30f2e0e04409841d06ef18e41bb8674888700542bd81df0afa283c0828a6714d20af4280845b0b1a160a106c497002a15ec0ef8a6b090a15f4507813914d2159408284fd096e29cc2c689190f2e1e6468e876d09b6112c221820d202512de53580150af6077ca198a4501da13f42be8a0f06ae0b94a824431802a15ec0ef8a710d9e15f42188a0e86ef00542bd81df0cba15f450783570aca0ddc25b86cd0e96229c3ce891886ef00542be8a0f0af6077c5348a710d9e4e0451886670cd20ddc11a44b7802a15ec0ef865d0afa283c2a38a5514d200344458a7309a228c425b938089a3199c334841f03421d7a25bc0150afa283c09c857b03be29a42b2865d1462030c4ee80ad0f361e7c3b784b714ce56341c891b5057a14047d044b787fe108c268845686f30054291857b03be19740b08a0f0a8e29542b2835712321e74453874b0d9e29c444586cd0f361dbc3cf85350272155c09e83790cda18b497f872100da1ff425b9581089f01bc10d4379802a15ec0ef86cf14e2003453986cd14d215948df8a6707fe108c26484d106f2113c06c8a0508b5148e46380148a3f1a143ed41258c06049228cc31727ce078a28bcf3d1e8613347854511899e3c22286cf2d1e0a1334795446f8af611bc8884507974a090453543c5878a185a1c5c3c507150f5e1e2851887630f141d843ab878a0eaa00cc3d7003111a6234801888c7118c00c445b88b60062281c51700310f561ea80188a03140c00c43d187a200621e6c3cd00310f2e1e5801887930f2400c43c7878e00621ecc3d9003110ee30a8018881b10ec20642e7a2f60b9a27bc31f09ed0f0623d83c081c715ec071447787aa11da27fcfc30a3d08fe11f862882170c4c085420b869a082a27dc35f0f15139e18a85b289c315ac4d344df8e9a31fa269c7550ea2334a25dc7550ea23392254d22b2b06080a24fc5d7104d12563fa94c9012911be2a8857b11861224ac48609097645f4003850688cb00642e7906d297905167c594fd1eb100860a2802087a70f4c00c430386063a8a230d21f0912235222ec50d003111563fa92bb0129114e2ec93d28893172c26684cb1ff910ee4be901709ae442a21bcff30b96133c858441983a20cc41ad8320881b403c87984cf21f50d4606e811b0dc647da11cc23906a1100e306806311110fee2548e8a87eb032c70f43e98bc654fc184c309025a0fa2184ce43019a381a11cc30904710fa6aa48ece87c707a47ed867c875f1d443aa8cbf001a32f21d4c2492a9d0e0e71e8e4301963872171c52905c60bb4528437b80fe394a1b8c24704962d3a1b2c48924d21502153c533054e286a1aecf5302523d6a1a8c2391d4a04a471f433b9d9e390c0948e588407080c1fd80188613049c0958e44860b104486043039d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ad420f83cb1dbe3b6c3a283e71dc5012614580a505fe0be40be8033029601bc1298049049631e41238b5309fe0944ab48eb51db6130c1d5428b849605f405282ff0066117428087f505f21ebc0248253029601bc63c824716a613fc3e0841f04a20f1433b87450b820f5a128c33703a211644f383630c2603ba052c033029601bc752845d014a094c125824716a613fc74f83c900323a8475384c3044f3c7c0c2c671046102960be806f0066163c0a58ea50a0614043fa8489030a102411389812b1e41542d485d7014a19da113c06f030a09442f0822684a33a9474f83c900323a847538f1f06fa49820c2cea50b1a163c0c286b9044e3a7c00c8ea70e321182113c58d0b1e34241d08863007e001c706846f0f52031c0aa8e26830b1cac88f849f2b1d05f624080338066263c14a816682a70d8c875815c822754fc0be82f8806701bc23e80bd00663f6c4968874806701bc23e855302960b74326865102a60bfc089953f0af64954214919f04a216c44b086c5027a0ad4145803282a701bc0a98a1f08fa02f4113818500de02f42d893b305f20974355833503d2164c49c433587ce043c34842dd82a6287c037847d017a061417c82ff13e619fc113861f0d62061cac6418580de052c0b0892d023e1fd4125814d1ca5054e0a5806f08fa054c17c80972a7d054e23e83352b4217ec0a9862705fe06120a9c47d2b420cd42fd806f017a12941258153125a1fd4280806f08fa02f44378e5b020e09045c841538456054a113c9210c660f8a0a5c22706ce11b44af8241048e0b745a08b91125a1b4c0a5422792f211b423886bd06ce257c120824705ba2d045c8833703a2089c032959488e3226c23682cf00de553423942279136257c4bc846d28660d9c11382cf00de27fc238839d08e70e5c16e8048872f11741cb447193fe1af44c0872b0fea19cc280959088db092c038c2e500e10f8e1f1867d12de107a207c00d12821894a4487e711d2199c93d8f6f03220684a7241bf9552029c125824716a102f605e81bf0cfe032c7688d21233e11ca113c2dd186106fe20786252a2611b4207800d0a0225ac04a40bd881e092c71680bd07f606fc718862508c60b7461340bd9c5a348405e867d0c4a544c33d83d324aa38a205ec24b08e24cc471884c3224e06ec0f48223044e02f47104471801a38b4312866d0e3e118c71b8c8084cb0d8c132815d225615f4236c18308d90fd61fa8e5888db257c17c83fa881f0bfc4bc83fa8813092c1208baa87df3e7c2668f5e87cf4ab438e8acc87af3ba400c8ebe878b3aec00c8ee687633b6c75a83ab87963b0a1cbc01b1d69045645281d102290e2eab6838b018e38ac1e48e288717383c70883c91c290d9612589ea85f73bdc77d80191df90b2e1208247126d0ad675e8ecb078e3b5a019c24b139500be0178033061d0a1e34686e884b309641e883c921d1096688583cb21cd094e1258506840f081c12482431659081e5a9823d174906de3a889328357094c383404d9d9a3b8c1e48ebe8093092c61440379d220f34747402b9a420052007ce65206e01bc0db800f00560fb41f09039206617b40248259052200dc143804d1faa150c159901f2082013c1d88809108a21341eb95a3092e1a0c491903e809b0a1c01b806f00560f8481983ed207217b40db8207206e1674094880b1f7a21b406c903f0b8a0f1201bc1ab00de00ac20483e120660fb481c8035036e081c7ea804d006e111c2ac4259805600d481b82591f7a04a4a70428780de00ac1f694e884b30124037802b07da40e481b82590e1e1c0c81f924920810966024802b006a01bc1f0892b04b20a1c029919122da47d42bf82cb02be15741cb84af06ca268c17d428784b201bc01583e120660fb481c85ed001e06dc10390371faa1674404884507ae125ca684259809201bc01583e120660fb481c85ed036e081c81b8281207e17140d58fd50b3a202c43683c483574c84015404980de00ac1f0903307da40e42f68035001e40dc817812b0e2e04b47ea8fbd0756014c404884507ae125c8fa804922da05060b08182809340bc0249037025a3ef40958fd501ba00ac03783ed20721c5c00783e1206617b41d58809108a0f5c24b8141027e014c01a848d23ea04f44268023070206dc103829104b20a1c2f080d908124a1c291862d024a4104ad18681132611b2024d037025a3ef40958fd501ba00ac03783e1206604fc01a8053004624ac0278049203e3d9c0aa807b056a45b2015c06f035600ac1f394e8805706ac819802b206e17d42fc9041203e4a3c38a402b80de06dc81981ab2062081c81b83ef1e2600ac20784711faa0e2c2ce4471a06206dc1038f13081e00ac0d5806f206e0eac1c5c80522b2143c1c543ab801e06dc103806f07560ec42238445009e3d9c81e901f045246221f7c02f08e253820d5d031001e01bc81b81ab1e26252481983ef08ee202442283d709361dda23bc00f036e081c03790370b3a0eac7ea84471e463d9a1f7c1ab1e262524819802f0bf24a4c80f41aba062003c0db820700de40dc015840f07de3d9c02881ab093649947de41ab83560f5a1f7c1b7040e02048ee81b7040e01bc2f8847720660f9c81c41ab90860e2a007c521036e003c81784991faa150c80f84c500020fbc0d590330be60d1481e452189323f54037800f205e) (ReplayFast.packedGroup 6 0xd3c3cb87990f961f64a4881ad0539024623d847f05aa093c039832b021a008c0af8183123e1bcc0a587230a9e0d6c24387c911225244a53925702f218e43d0809104010436011815f08fe060c0398113002a06cc0a886f302961c8c1ad810d0417091c3d041b382be11fc08980150482091c48a81a90f8d0546011815108fe060c00a847b105201cc0af885f0aee46dc3cb8813271620c43cd876f022652a40d480f282a3008c0af847f00e61ccc0898151012a0b5412781830b92054e00a815302ba06a61ad810c82a311fc00a82d500e61a6c34980230e66044c0a886250cee1c8436685c1053e057612381a882a31a4c0af847f0306005442b826f0aee040c1a7841701ce50020a5c7670dca25d4127832b0415044e32e847b08fe005422c814b022605440a9c24112690546120872502a21c8a089c14b022619bc32e847f002a11ec22c818302a621c40ae824702b205fe8a88091866624140e88091083207fc0c784e70b5253ba0aec47f002a052c089845908f61974337867102a621c40c1835b06660dbc167923f10be21a412791e9048e02543df834322a207442c24153a47e00540a9815d22a2241404084dd03060d6c199836f002a05de17e87f9013623820aec015048e1efc0acc7a102a21e520abc2471061054e42b89170dba05461ff81308297057c089c65d08f611fc00a84590226213c3ae83ff016a2164098c575014e41a4a4f411384960052011c47f0046005205ec35f03a24fba05dc24b017202d45548139068e00cc12383570af202f45a9854d017611f449687f5020a4cfc27e84850f321e7c0a7852b0f1a0b3c17283fd02622cd41bc80e702a102ee123824b017a2d4c05a8aa9068e02e4019837116a215e409c80a7293e0ffc22f87970f3634743b78483090a11443fa83a7017603962bd957c817b02d455483470496091c2bc80b9143e00cc05e837116a2029ca4f83ff08be1e6c3b7947708a219741d3874d16b2250415e87f50dc6165205ecb5108fa527c3cc878d125a1fd4082874d16b2222c07282f7166a140448e40bb8e9a2d6205cc24b068e287c01980b9048e2d6c5a98555001a214418094ed25a648fc35f86ad083e05dc0ce817f0bfa1a7a05cc0b5092e0d1c1238b5b001a09cc3fa844100de0e241b9839706e102d605a803302c2069c1a340b582c22572052c2bd1d85012615e84631d81011e3e08180806700cc023847f004709440c18049131e0d1c0e8804702ce056405d833d0046002c048815703fa07d4131866f229d008e1a3833d0092263c0b380b9017605640e88023014a04f41559182814b059c024885d029501264c7834703a2011c0c1816706c6054c19e8661046614e4190800709ce504a023c049131e0d1c0e8804704ca059a023c04904a202943d6804710ce23f2052c04912be0d1c4c780a510ba0944a9f40a583a2257c004800729ea044c05a833d03f9012601980bd12d601240339263006a087c05292810c4a21f44a040a592d602f40249263043e499405a806703d647540ae919b13320a6c17c80a482bb15f40ae830d062e0d8c0fe8a1e809302f40f5896b23aa1fd4019800700a2015c02482f905fe083c013871d021e23648f685910afa4c0c1d281b3037e0334350939d13e506fe1f78fa483670d940d981be841f02ac06581558926083c26784cb201502ae0aa80ab099e135c7d040aba6723d72024c0bd00a200cc0558049014902ae4b587f512f202aa05ec96b017a00cc11d825305fd095e4fd871d24ea086a129c62512820d1410d423b817a011c433830281571bb40558f9d0196434210fc97905fe1fd437680ab047505567d18faf099a3d8a055c24b0155052e0aa8238824f04f411c40498c4a2504a448729094a230428f40478196033422c804712be11b44bc8049014a0e34033885d00a60b8c0588f61025a04f47a640b18256049c09e8f54814b00cc2078a1e8093011c0668459017a02941848e15025638240aa89cc808f11640238049017a54fc052c13d0149012606580cd0092087c42e80311e0204a4783815528bd01263d6926300a604f41ae4047819603347528f990f5a3cd2019c06f029600cc02380bd009202c4a9f8ea31f863a7c1ea83c71d4e3c8475040b1849601bc0198047017a02c417c816100920ce440782531d66219c2348e55184a040c573425380de00cc02380bd016205840248a1704a6219c72c810315ce006c077425388d2118c6364049809202c6058825183060be2058c0470066052c0378ea308d2118c48f404980de011c05e814b00920bfca9f813d016105f64b7956e81630bfc052c867047101260378047017a052c02482f91d463a941ec83cd1d4e3a8430c828e809301bc0a580491d4a1404a2887f48093011c0199517009225843fa404980de0122023c06f0066029417f804705f2545ca2887f500931404a9b80b10986414c38e8456808f092c024828b014a00cc0378047143e13fc0be86a5072e3a0c4c88c2482fb011c024828b0fea00cc50f84ff00de05f426a902304824ec45c8404780920a2c019806f008e1fd41c3817d206a41b4a91839f0cee001c12b893882fb3b0c15e839718d9011e05282ff00920a2c17c803300de1ebc02387c102fa107c76184c304623c7cab4404786e20e5c216903520da548c2ea9565008e19da0bec4ff0f82)) (q (ReplayFast.packedGroup 6 0x8fc20087ef0f1a04dc09785030a02117407d86dd0fea27a43b8401782c2057c02580a109c60054037808f016a3a8c18082f906c2505404b80150ac2057c1c488e30caa237c00b8355250e02cc048803f0fe218ec3c193d08143012c047950b02c20054037815f016a3a4400784630691023e0af8161002a02d4011806f09c63a2c17c8361011e027c0078515009605840af8015004601bc05a838909c63a2c17c8361011e013a04fc5932056062c0c4896305e1023e02588cb282a3dac4ed8f6505e21694047409b889210da027c09f1319012e0a08161002a0284025815f109e056ca0d809b0ea2013c3aa800d122d02860ad804b2836026c0b0815f002a02d427180a125022174259804f034e0a7c0d487f10f06033c043898c8143057c0b084e301420c0400a80b51d15028605080230c4a012c0ad92fd0a7a1b8c08b81f102be03a44f6857f0406165c25540a182b6012c0b0815f002a138c037846909023a8c18089ed0dc6045ca0d877d0676254c02e91852326080a025c16102be138c13f804b060202a4050806f0a023a92054c16102be012c4b340a182be012c1808161002a138c01180a10576158c1a0882b0392499c0bd808706ee399c3d68f148097057c0b0804b109e0034217404b82b605840bc815f002a02d4006804b10a61d7414f81a702b1012e0af8751009e1dcc02580a90f8a069c4994179801a00540af845f02f21d720adc16102be005417c807305561d440ad42ab82a2005405a84e3213d01c61758070853f1e0428a875d06ea213a14ac3010e863a2a145c421007e12bcaa3428987520a2210bc0090912197c19c821684e70c3483b426f84de3b8201cc74d007109be75e83c91d9509ae7598ec107923b3a132d24f09a908161028b4e84c741b4131833b1d663d5c1e48ec084c70f341e98eb11c823d5c0948e5484a7209c25785a504a303ac008917c8497169431186fa84773b9476383d11db908862bd84c313ca170a10fcedd1d72006477242139d8e3b741e48eb8840b1d545b3419792b60c1410240eb8b4e0e6420340e98a5e4bf48cd401d85aa093c0bd84c1032e09ac00e80eb01d21daa0fbc10723d21d6c32e850103db008c9d741dd85d209320dbc9310b7a341a0d9c1d106be44b420d41a383ba0ca4906419987923a320bbc30d24bd056e427845f0eb905460118480809f0c8c429402f8dca117c4144023809e11fc0c18015005e008c22c815f0666068c16c819906b602140e88151163e19bc0ad9151120a45ac040875902ee3a6c36a4199805e068c16c815f08fe013c00a8459035606cc0cc82ef121206aa0d9c77312121b520d1c02f02be11fc0c1804f014611ec011801508b2068c0d280c31f0601ac0d581b30ee61b5446e8926836707b40db41a388b211fc23d8015004600bc0c1815f009e0d6c0d181b3036e01d400783dd03db15e41b641b78f7e21e4379851306e906ce00a818302be06cc36a85130e76003a0d9c33302be45ac10481ad0e5a024c39d92d3247e003c33985db07ba16fc7128221225d06b63b9892712861f120d1c3332905013e23f8183002a00bc01184590dea18940af887100e6013c042817f80ea003c1ee851303da03541a781031fc901d693c9061096a3a6a027c015034a030c7c68e2507d60f94a2f93991f0a3e2c7c38f591efa01d426685ed009e14b2042c15f02a219bc0bf402f88fe11ec011802f002a11640c184e3010a068c0e8942d02ce0d8c0d382f9069602443f8878301aa3a2c04d912a834711fc0c1847b09c6008c0d1800d06024f0c0fb41a388fe11ec01181a3005d06a6284834b06d1068e00a8545013f1d44025408588fe02140b340918a4a0da419387fa810b11fc0c1847b002a138c011802f08b2024448f86e50e4608fc3f887ef0f061e349ac80d501ae1e8404d8081067a027ca0d87f5010a1dc42ae814701ce242c28286dd001a05e63a88772813f0be43b381a31d160154168409188f611fc00a8183004600bc22c809f0e4a024405487f2813f11fc0c1847b002a138c011802f08b205e47458301001a0d540d4809b01aa1e0c3f8809f064e0da20d4c18309c63a2c00a8e25015206a20bcc47f030611ec00a84e3004600bc22c83e5250205e405481a9213a1134853866f247e06da0d4c183060200340db41798306138c00a80d51a7e3e0c7c58f870f0e0be4180941b001a1fd42b784c70846027a017c01508b2213c3ae802f02b3084c384811381aa370c3bf402f83061d740b3801502260d8c00a881105ca36647458159067a069c0e8912b064200bc42e415990221e0425a888082270be418081a7001a1e0428a837510a50246414823f0e49008e0898091004611fc00a83470e0221ac1ac8241059611ec22c833302ba21c41b781790e5a4b4c049923f0bb619cc2df824712721e840ac822105621d140538e3882f3091c086c3cf0f890246011811308fe0054048898f11f60b6412081aa8123069c014c35f067a0744014402388fe060c0398113002a11ec22c8023021a02443b3890707fe05e448a815120b21f1a0bcc47f04820052048c02302be11fc0c180730226005423d80910dca20a442f87dd0f2e204c9c5883102a2054e12080f282a3057c0d4414b8272040c3ee834f0b35024623f811300e6008c0af810d0122005416a824f0656060c0a981030fba) (q (ReplayFast.packedGroup 6 0x21c401780290112012c3df408981120094017808f039e01cc042815f0186069469f82d28113023c0178210810b00a4165402f80520b2c01780730292030c2d5808f013e00947c4808501122454391809101e61f7423187972366224c31c82a511ee22fa044c08f013e00a41a9857928161e6c3e180890f8e1e840ca821c8113480c32e93af00de3892042c02f00e61ccc0d5835300e61ccc09c8029004a02d42bc810d01b60c2ca05402f81a200a4012802f0102482c042402f811e027c017867f005205240618d211e3219ec2fd80d10b5621c404282cb249651cc7c48f8f016610443ca402f829203440478359018616ac04f8029004a0224690833310e20b2c93c81ab01463e247b3835306920c749ca88dd0f321e34088879502f600ba088c06f0ac219143d181470022014c07381db026e2434151817281a300ac0474089804a0c1c04080858292030c2d58029004a023c43881ab05960d4c7b380cf06924dec3bf40458caa232c04b89c880530114025808f010a00a40d288fb005600940d582411c4a0224037941511725342044c085011e011447d804b008600a40d2802b035609047c4808908be245c3a6892681130bbc3b9402986b20cc401481d10ff219a44868972810b023c022804b06b20cc401289b7018653d40a8802903a220cc334890d10ba478c24e841f00ba4f5c0ff85e503d10116039808f004a011417e801701a21ccc4a881ab018606941208f82808b023c0af8045010a191c32785c10112008c31287290cfa1c841b5811100da1ff446888a2822316c43978689138d022602280850b82023c01280890e42023c0128045010a022403786550c9e01cc399811129ca4d4c0a883a104050446088808f06d600940228085011201bc3978689083207d435289388223023c0128045010a02242e08728811301bc2e0865502be0cc430c86730b8e1274044836f062e04440fe888f07d1044609e80c311d60e0c09683fa8113123c037871f01121a4418d830f00ca04f406184bf04c623aa042c045011e057c1988025026a01bc09980850c32187c38e871f15020c6c0ea898881133dac9d293330b46051a042c08f004a19fc0448085011e057c434811128f224d2099c08f00de0cc4012916b06de4c3408881e3274a083404f867e808b023c0af827f0ba2047c0228133026b008c34a4045811e057c08f85d104fe00940cf80230c4a19f432e804510d2073c0e0824f23d10116047815f0ba2047c0cf8023004a06249f28331034e0004312867d0cba1954327863904fe04d4931813d00ae015402284ed02820b3c1ab933f0f2e224c0d48547121d06a6039832b04ce09a439c854f0e4a07dc483413584fe15cc047815f0ba2047c0cf81890662009428c836f059e0d5c99f94010f32039c3c68147026a157427e896508d6233a0d3d1d30f5a07f20c4c0230c4a19f40c4834507f1067e13f813380de140472d411980961b52068c1dd049a0b7c487409380ba4602035d5630235010e015815f013e1382015c15f247e50b40b280250e760034015809f004619cc142851302ba10ec81c402ba47e50b40b283330ac61cfc2ed872d0e6601cc1ac836f004a01ac2df831b0c860034068802b02324a8c4d7402b81a250b40b2802506661ccc039923f06b20dbc03585630e7e176c39685bf03ae56140af802b0266010c04c803b0df100aea168165004a0ccc3998073247e0d641b7806b0ac61cfc2ed872d0b7e075cac2820901261cec0af80bf005604f41c1819f001e0f74712419f848e055c076877a83130fd472840d1a85a059401283330e6601cc91f835906de01ac2b1873f0bb61cb42df81d72b0a08240498643001a057c0c480d1053202fc47540d1866648fc2b1873f0bb61cb4399807306b20dbc2df81d70c8656140af86ad00860f6c20f809901a253d411841898ac61cb497b8293080e16048a58968830712442e1417f87b23a420bcc4d3116231d20b3c2b12841056e1e683d31d6105664df82a1033d054e8be81d2815f054c20e80ae82a72a0c0a9800d1509054e3a8841d14cd05064608278825f04bc20e8a24825f1d54516411782ca027a07fca3f0e7a2a3204fc09f011221c40c181512b0a03fa04fc08910e20544ac280150046116404f8773125e029ca4f850305d223843cc80810f1a050409b409f813e0c6c1ab8116813f02244388151004611649c18357013d045e044831128fe008c22c8117013f060c2bc801500de027c12383ce813f05249a0809f07ba003a08bc089062251fc18f81512b0a15e400a814908b210640d286c3035502260c181510af2005409c814908b201cc1ab812f0f2e02249c181c703a206949a0815303f2090448a4089802a060c0a88459022e1e8441887c701120b54a6680810283039c19993c6825f4e548db8766822f0054123801500e6060c0a4845902fd01d603a800e81f70b6c1768c4c81d3140440140b588ce23fa054c04b126902860e8899504590246391845f0e49023e0258166809f1cd4137404b82c2005e0c1815f009605841c48017011e542c00a80b5001e013c28a4083ab76345200bc08f0096025c00b86550165005e025808f002e505404b86af072a0e448fa919311c6195446f949d0105005e0b0815f00960284271941501ce025c00a808f0ac2005c231875d0dca238c32a8723087a) (ReplayFast.packedGroup 6 0xf647698611020602848b8812b01da000c49d412b88aa408c2678e5e8207184481a9171127501a6129913e80a70ef41dd85a50a39013625d84df190100667718501009a040c095801921f60f3412c8053220900661e8801907b243748788053806a1dd4034805309ea0254051845482573b341e88ee882070134280806f02560f5c0ba80950fea00b406981031ee24c3c725837f025239820bac0ed009a01bc09591711dd20f5c7448003036239da095ced9024f0f64774404d824e560c0768461024e01bc02680a1230a3d5c00381f12a8e3afc73083d302523b647258673027a10fa093c06f009a3b341e680d11db1013602683bf002f005c0268ee31d7e0f4c76c9583009a3c7c71c8ee308ba3d5c0938e61025204ac7258eaf1ed639dc33891710ce63bbc09e8e89000a08041188e1b042a079c5964017802e01360ba850100de0134836811504fd03ee07d8c7f05be309a0d7c1a52562086a0d6cb510ea22dc20d5cec91d760f2476f41a98eaa2c3a0d3cba3174e2e841ff845b057a15bc228408b81163a5200bc017230906960cf80711309067e836839d110a0e7c2d2932d04350666231845b015d065607680df155d064e28082bd21d90626037815a830f028421c85370179056e135815b030709ac75a83c71d8505d60378ee282db01b420f847482d303b405e4165891253da0b1cd210469009650f8024802b0de400a4161838600520afc5c3002905760b4801481cb039400a4157880600520a8c46f0029053649680148297181c00a414992aa0052087c10f0029051e0c38014827718dc00a40e381c6005209bc981002904ce6a180148247048c00a41279186005208cc29b002904562ca80148223563400a402d805a0052086d58b0029041e9a78014820747ac00a40f5a3da0052079d15d002903b62bd801481bf154400a40db8afa0052069c1630029034623e8014819f11e400a40bd8b22005205bc58f002902d62c680148153155c00a40a38aaa0052050c5530029022e74980191d1901d693a9253046101c64b0801480bf17fc19f40558bd60052028c7310e5a0862021caf10e9a2bca01ec015269e11f435d4031802a155c0b081d1067a00bc018804300a21e8c01e958b125201541af890d033a097c05b83210a7a40844e990671a124c8c3a1405585f2047c093403d867a074409e803c80a301c4017803103360be402a805f0026049c0284071802a00bc018819b05f2015402f808a80870054018802f067a155c021958b13324a4c038819b00be0be40934071802a24a44f084910441010e00a80310086001c031805f0cbe170a021c0431252014619e81d100ea03d447c404380620cf400580130922037c07880dd008600542bd860b0c1a13e2021c1d124760d7c48681b3016e193c482403180a200c4a168043005e08d4019829480a30054038857b014600c4021833d02c2155c2c8847f0152219ca7a823900a20282054c1d1114a08c40ff867102e901c600a8161008600bc0518031285a1fd40388107020a05343a88ae280e3047c0388e528147010c01782f880a300542c6813d022a0e1c43389710cbe13ca01ec1fd007a01d2018c015005e00c43fa804301460cf40e881610aae0be403787a30896014402b8519046202a409e8405006615a425b86030c4a49ea059c057259102a6466809e8063005402180a30aae15ec05480310cbe13c41d685908153005419e958b02c24fe402180a303a208b418a81b900ae01bc00a847f0a51028e00a816128bd028600a857b030608e488880f8813f1fd408f86ed096d024647385ad2011022e19e81272b15010e00a835f005e0cf40e885570086562c4cc808b01220c0411687ad0b16049a048c01500860cf4ac5808b0aae26641af809113c2275c37184f5076a0282048c33d03a20d7c04893d70cda08ba048c0150aae010c4cc8091017a019a048c015067a010cac5808b0b12074404886af03fd024601787f5067a07441af890d00ee008c17385010761023e1fb81d2811308bc1a2822c810b177c0de81af1fd901d60e89121228101ce4a58014808707441af833d121a04f48a7841f0c9e4502017c1650029007e00f800f005e3a2a00fc01f116900de74981991d1d00be0d78e788053467c9dc867e804b080c2c9912e803b00dc7494017800e4ac200ac015011e005c02180170052009400e802f0ef20c741238074805f1d3400ec0d10052009404887c50ff6091c0bd81ad2a16003a00bc017011e00a400e8871048e1f1a00ec017011e00a4012887100e6243c0f98074802f0a44039801700520094017801d0692082c03a402f811e00a4012815d0a2601d200ec08f005e0d6c199836f059e02141488073005200941a781030aee029c9ca94010f2e1e6c07388130f064e2c00e81571052503c067401d869e4e543cc87d9052201cc042832d02721e5c0b687cb0aee023c017835b06660dbc1678103049e18bc0fc829d039a072c2fb801c810b0a44039808f002e00bc1ad8029004a1efc41887a122ee04e41a7832b049e4e543cb879903f21f640e3810305aa18bc0a5829d28021b340c980e701da157c116877b09a2219c069402f811e057c0178091011202a404280290f7e030c0d286f3116621e442b808f0122009442f869b1f2600a4199813b0a26003a048c0d10231022601780a9011e)))) (q (q (ReplayFast.packedGroup 6 0x116406881170af220b45d040ff8e261cf414440f581ea03fc0178a0e81ff049407ac0d1015e045c07a84590eaa03fc00680d1015e11643a88a410e7a2a3a07ac45914621cf45344039804601ba015c0390eaa00ac4f54079805e03d403c8a0e81eb3a4c092824901ea0482092c12d0eaa003450d41218eaa1d44559800d156903d60178d13285a00c407a812c80f300bc6898e9300f200c407ad12d006501e60688ae715d202dc05a8d1300462a9c0438e1525ee478c71787d51d860af422687f51dbe01e43388541011e122421640d9829e3b3a03bc50100ee1fd2069c745002d033610181a50435032e076809481931b8c17c40c58402030409440b1a60a16dc3744085a33605a2038c2a705da27aa01acf5b1f2e031422f81e0800300d400082f5026a52242ed8160800300d4011810f019201c4099824b0a720004a448a0502960ab415482d703da04fc31a4001804604cc06d82a5006a4c5429c8071092a222c1258625001a07b420f80c301960cf49a9844301b20434066818f024a1c6c0ea82b701a610c41f0800102ea3dfc058808481a714e415f82b90641033606d86250e523dec31280c30046077410d92970002026c0dd840c819700343358134819300d43128023019616940648a050dc625bc9cd40c981961694064804b0c4a008c8cd81690da1032e06480350c4a003401180cd233602f406585b10dc2281439482f30d950336011810f0c4a003406d836125fa02f406693c1140616c43709253140a231436540cd81ea110a065c0ed279d032601a8625001a008c0a68107078214dc4d880c90196281436585b104c225dc1af80cd04364a4c9d040cd82ae458c03082cc8197230416b40c985e60502059d19b017900d60178035004602a405e808d001a043c0258169012a1d441a58a63143a1b5c16d8297039e4c0c54b4035804600d403bc0a902d100d6069803500ee009c059810701b61894011807711b2003404a813503da050421a80c7044a08ac2258256818f348406483e1018e145c06586a0818f031c06681be819334841f084a10a1a03240a240b38c4a008c01a80d300ee2364013810f01661f9c9e09303074902ce01a80d300ee009c3128023001a04d446080310cb501de3128023140a01dc05993c1024255d446081a08243003404a8023236610d40f68121068a055404d80cd0322074c0b78f3e83a7132c28841919e1e3d1c2668f40824334841f081ee81e705cc0b640b38c4a008c45640778c4a0034011820307e24e6c02b80b30b6219d403b9263260a041c29b80f281a700d4312802301a6048408f80db020e04cc0c88a052aea110a0c8c02703e22362069c6250046034c1e1939e81a7008c08786250e52281402a83b30322080c069945e8323008c087805507662814312872900e20534aba921301a7034c1b182f9032209ec13a9240806b189401181d303c600d40ee821a83e3048408f80f501b602f20eec6250046077201aca050bc2008c087800d07c200d402a80f5012a02f406d811f018607be107809a83c7189401183f103bb0774302867c83bb1894011897683a7189401181d30dbe25da0edc9ab1c29074e91481ec839f1d442358a52839b38a471783c91c55072e100889f2665049e09383d9099e39720e4c41f02da1804118401d8436187c30c816d143e00720e3c15b0c3a086a0e1c0ed0ad90706539863d144906e622f823483671bb430186e90d1a0b0a0a7c19901f711640548169005e09fc2b88459015203ec6368a6908d204ac0068625009602f40878c8115d214e42a78919027204141ab87970f321e743cf88930f1a1f643b688a7029e4c0c1258beb070a0cac61381b30e96197433a86390e721a4c3958721097a0aa415682d7027e4dba0d9c00d19020cac2a784690d9a2814349873908162474264852a829f041463c848509fa0a5c26d86cd074e09da095c12b00962ba2095cc7f0a0a04143eb8c79009a21445f582e9029d03ee13f834b025606ccab9879722361ed43f58755151a32f43a88ce50e5a50b41a0923f16de18e40438249064a4d3496781ef0a4a03ec5e281c710e630320d9c7550363012c587412b801a012c09581978ea22c42095c00d04fe2afc22c810f032e4c0c48c911b0fd600341a582e10255065e00681970ea233620cbc45912321e643b68105069615c424284fd052e136c36683a704ee11a41d7417580421d444f5808c826f122c342814a825b1d4450e412b8ea2303a024c06f009a012411a4129832e0812001c003000a3b1c76983cd1db900160688129000608ec10985d71dba3b1c83692ad01be001408a84cb08a904a67548edd000608ec1098d17025a391c05a828b093d000e0018381043e17fc147812b1c6604a470b80c71d2d04a67ab8e5f1dba04f40948e46825702a40819171025611643388227026e560c27280050e8a3baa09bc0031a2e02bc00d85ff230a0044ac180ed1eae0e041d384f30a821b341fe84070d461c6437184b914b62a1c51c834d0cc615d4411412b82d2560a081c14d2b0501a64c280ed00d204ec004800722fa236c2d2839d095a04da001c0031d723b942eb85ff02064cb41d041038142175c68b9583230a03b400383a302ba108405e40039d723b741ec8ed31a2e000c00284eb0206182426a806922fa001c09d41038142108413240039dba) (ReplayFast.packedGroup 6 0x5c00280ba8033008c01c800b0006001405d808a8007002c01c801b0046000c0458017804619c402f80368007000c002c01700360014018813d113d001600c8017001600e400d80230ce6023c1c389a90061000e00c800d001600e400d80d100462aa400180050ce64c14047828f22e22292001c0d1015e000c00c800d002e039c00580390036008c31c81c106ce03a40ef80ed0042023c33b80a9252204240038541249e269432f402181da008c338805f0c3e1864a5f816c80070064006801701ce002c01c801b01a2008c29d813d027e008404786710ce6000c8a0803701762aa405781c106ce03a40ef926902be10cc1a840218036008c8b880268033006c011801922e20084013c027012608c2026cb250ea22bc2013c0d100464a44008916e80330084298853b002e002c01c8023011e19cc01b813d247e006411a84550716057c03e8f74804302dc011800b0072009c04780370ce619c40108017003648fc00c845501da057c02a854101ba10cc08d82b310c1009e0108039003602a401380b50a81009e02d802322e2020a010c021002e002c01c801b01a2008c29785350a7a04f409f802712d201448b8809d00ba0ee445281010006016c11a8179009a0e5c07780a705f6104c714405b804645c4113405180460142013c017027e04f400580390036008c0138051811e19cc91f9141006e013e05d8234804f005c00580390036034401191870a7a14bc29a809d22e2038404587d529ea02fc07c8217004e50b496982830502007a013c0330469008600b8021004e122425887f50072008c969801900c20192013c0b501be005c00580390036034401184b9027a03dc2a080310e5a01440bc80031a16104c67d40218016037c01c8017004212e401180b50d0e150439680f70d8209540a94021804612243fa83bd011e19cc0104017803600e4005802700b6005c06880230866013c05f918123c64674a47838f00f60d7c0768165045e07ec8338465033a023c27786730396123c05d816d247e01c2027c027003600e4005805b0866005c068802304621f5404786731316013c186835f04e601ac086405b804619c43348957011d009e00580390036034401180b5016e009c02d86710cde19a4047917d077645c4084801102ee45bc086854125ee123c01887c102d9016e01380d1007208e400b800b0036008c1189171011e1804027830d06be043491d807925ed013e8b3823325de0c4404c810c804f00e43ef8239002e002c00d8023004e021c034917100b6023c8f187630ce61804149820103b6000c05d921903ca013c51740878072002c01380d10472005c186810d0de2478c02e8079803600c4005803901a2008c04781ab0ce64464a8c80d280d30344117914f06221bc4086402780463f6c034401781a200e401394f5000e002c00d80230faa023c33880170e8a06aa038c61f046901a6338808e804f53d400580390036008c01380690472484c160905b030a023a034d4f5000e002c01c801b00d20acc90940698046070c29d934b091e023c33886730e3a072411881671599009e003800b0072008c3fa83bd06fe14041d882390ce61c74010d23f0031002e010803f001500860688023004226143fa803925620e8444a85e1247e00643958721004e0acc032c0230a02006c72d810500f1006628080a50099002e0688023004226143fa80390036001c01d94f506fe043411c830d0622002c1cd8457026e107c9218236801700ec14980a90012001c0b88999001603440118021016a0e7400c85a70d16101c8bf402181a2008c010813b007603440118021027600240548999016a00e4086811905260c4c0348059073a169c2038541003213a411c80c90601006601c802301a241b4a918003094e40d422c80190e42096c11a8179009a056473a83ff0e8a3864770813103ce142a02cc489082e054408a921301ca47f2010c0b50152008c0689035003604fc7b8849f227e209c9d1848901e21694010854106320c7c02c921f09e245c44b88109046d016618f83190072006c011806500b238d2032d17d0236045416082b328d100862d2853f01d60944934801103ae444407192990641006e00d8021005e2822010c02f0036034407a845900ca00844f58ae702262ada010c071004202063aa82a6804300343a8802080e303d406880650036116406a877f103a01c43aa8b0529522b0a038c00d0efe20743a88b0729522b12032c01b15d206a400d800d032d006e08b835701ea030c22c857900360194a168071268202044168ba28103090c98c4071a85a27ac3a885a080cb030c07a801b0af2045c1ab80d108b201943869341113a2cac5db8751010e168406b800d0f0601c43f8934c80cb01945a8824316550196124823d1745006e068845906ae511403282490486006c594942d0ea22efa00dc02301a2116408b8357288a01941248243272a1e6c3b78797105e029c47080810af20ffc22883a7057a09fc07f801b0526048200dc249048602a409f801b039a1d04090c7511665006e0739289032a057c103848308ba006c2a584a281ff0344011833d021a415c037838a80cb045c1ab80d1272a1e6c3b7802308b2029c4708081288a1e7c2bc8139015203fca16833d021a02d4090873d07fe2eb40d3845108460e9c24184f109ee4a2403281cc8243)) (q (ReplayFast.packedGroup 6 0x18840f4401b8016000c3f38001004e005400980110096007c00e80230e86006c1a082c7071e0dfc03383fb0469006e0058013002a012c00e802300621fd400780a900361d0c25b402380960ce47a591f7082a042c7e9401f8016000c3f38001004e00540e29223050e15ac00f8339225a4f5200fc0010016009c00187e724464b4c14386e9038a005400980110fea003c0188743031602c433d801f23f208a4111890d0286031406080c7025d007e02580a900160e3c08e91f720ce05dca7c401d858a0b2200dc11d23ee53e200ac7f5001e012c006800305fe25e408f86ed0122014400a913d004500560298035088e400a009c00b06be005a008c013004e0004007804b0016000c3f38015002e02cc29c801b071e1da44cf80110436271c33692f70051006e0258003016614e400580170336199c3fa800f001a0b2414381c50a3e271c969802d00721282008c00f000e00640058001004e005c0cd80130022012c001838f0ed218fc0bb86210cda060491f92f702c50066001827c802f1fd402582ff12f2047c3768091006642a403f8ff0802b002c9a280030cf61f9c00380270002003c02580a9021e00dc4ec819b291608bc18881d90dd654a2007c0270016238c1c4804b002a048c00580030cfa19a43fa8019002e4e6c1ca8593086a003c001913d252e031c11a40158fea002c4718019009602a400180b30a6e005400b87e7003e00ac1f6802d003a10f409e80030bc61f7c00d85d524b6009200ec00b0032000c059802d002e1f9c00f802b07da0034336801c805b02ec0978245011900ae005800315ba00840c3866d268a498a00fc07507be19b456e4017801601bc1c380168033002c0018001029a01bc3fa83870032086a00ece911d1e111474c400b809600ac016802f003e0074061800d0006002ca52867d007a287c7c88e25088a0efc7c3403d8006237c0a4402b805e0074000802b0019007e00e8001005e466c061800d000600b401c802b010a50b41a092d30fea287c00f8e25068207ac13687a30ed22d5402b9049013500e60dc8178805b00bc00e8003010a1fd400080c3001a00ac016942d1c5a07ac3b48f5f020a010c3aa804c805b287c7c4402b854e00ac3aa802d141d007601780c3001a000c0378039007a06647168ed50cc622741758ea3003a020201ec14d005e1fd401c806f0006006433e4039a94a002c017800d0006066401c87f5236a064a01cc02f01da000c059402d815a2272011c2ff12f21bb408f80228053000c9c7830109b21d0c060953f025d007e0018029021a114cada93d2803b007400f8003089d007e001802d0072007c1dd4039803a0334915802d805e01bc001814d00ee036200ec06f0e3e00b400e80198032560c2808ec2805b00bc013c0ed0006012c059401f8b62002a00cc01904fd00763fa802d0129006615e800c801f002c39785b1001e0c0417f825d00320abc15889770cfa0ce427d4019a25e003c180943f1196013a005c02f004e0064001821b0016007430c80178006086c0108107002e03b4024805a803b000c10d80210bae0284083862702e614d429b803d028e007409e93470089002e0058003014205a400c8001005e007c01bc97905fe027a00fc001004e0064001821b0c3600842eb803900e6007ca1f951d020e000c09e833911be0a3200fc0270032000c0108395135a00bc00087430602086c30d86e90bae00e421380f302e6028422a84b727da007a013c04b004e016c0f5876900824a040378001001a00fc00c8037103e015202dc7f52b0a025202ac15501560a9c22380550a0a43e201bc06f007e19f401f816b006d015636782a6806f186c3108036804f03b4013405389ae0cbc2238f9c80a3400403f90cc80830bdc037403f819e01ba013c14900dd009674784cb1d3900660128019019e009c1ef818680730284036840101f9009e01c8018804b25240178027012e00640678203072610d433c841f1e36009201cc0cf0cfa181417b8976806f028401b402780320f7c2ff80cf0142009c01bc06d0c8a445a013c3df019e174c088402386f63aba00cc06f0032040c00182028033040c2f39171036e009c21584250bba008c02086af031a3de445e864902ba182400c9023012a049c0da4023a2e2179c89785b9004639c2013c5e722e2000c0da893922e2179ca8d80a100823de47bd89db082e006426a9023024e1152011c01907b206d200cd569003242da007c0232af2003c0de8e948047399c75381bb1d1500861f9815a80371f7c2a185e2803305fc749400d801a1bd400180a9005e05a43fa87550255005e00183890682127c0be810c801b005c0068003015202f406580170002000c26280190952062200cc0170002140400b80030002006406c800100dd0066001810f00324c0c05480bd0002237c8d5806f0006043c00c9303009600bc00681ad0346006c0178beb02f639ba00dc751151e2c4405c887a803300bc2628003015202f402580010a0200640cf88df00a6006c0018001089d006e000806f098a140400c954706fe00fc72d87df020a2aa200cc001000612a40378182802f005c0178c7e802f06c43a88ce5151a028c1a58389197a03ec00b875119ca50b45b7877f26b1005e001911b267e05a466e400b81b60522002c49f0219000e025802f003600e400580030032) (q (ReplayFast.packedGroup 3 0x3c000806f0152001a002c00f000201bc0548005000f001c00181af004205a42544005800201bc0078003019a46140c481c70009000600480a90016004400980090002002c03083b700c60ed403a801706be06cc164401380120004007800b00060bfc180835f002601741db805700c60ed404481d125ee04040b140138012002c0548011800605a413840098002003c054800b004e004c008801500360c0419c87a30012008c00f804680130ce400187e7015205c49c780090a36006400e856a8047000400d83010672002c0138013002a02a400887a30006003c00f80990076008200fc0030fce146c2b5896f003b) (ReplayFast.packedGroup 1 0x178005001a003c000819900de012c001831306820ce400380cd230a06240c981af033e127c02c87f4800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34756 : (runProg 6 (evenMask 217) (s34756,get4 s34756 0) p34756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h63 h64 h72 h76 h78 h80 h84 h88 h103 h108 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34756 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7344,(R u1 Z4 1)⟩,⟨(R Z1144 u88 88),Z4722,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),Z5619,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3848,(R Z7570 u88 88),Z247⟩,⟨Z1349,(R Z4870 u72 72),Z1349,Z1349⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5730 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2893,(R Z6810 u4 4),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z517 12),Z4234,(R Z7801 u108 108),(R u12 Z517 12)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5279,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u12 Z2249 12),(R Z5976 u4 4),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u64 Z3059 64),Z6906,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z908,Z4542,Z908,Z908⟩,⟨Z1712,Z5500,Z1712,Z1712⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6404 u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3393,(R Z7100 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,Z7490,(R u65 Z32 65)⟩,⟨Z1186,(R Z4800 u72 72),Z1186,Z1186⟩,⟨Z1951,Z5650,Z1951,Z1951⟩,⟨(R u120 Z2666 120),(R Z6734 u4 4),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z306,Z3882,(R (R Z7636 u88 88) u108 108),Z306⟩,⟨Z1383,(R Z4896 u72 72),Z1383,Z1383⟩,⟨Z2157,(R Z5763 u103 103),Z2157,Z2157⟩,⟨Z2965,(R Z6830 u4 4),Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),Z4358,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5304,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2301 45),Z6036,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6956,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z982,Z4582,Z982,Z982⟩,⟨Z1761,Z5533,Z1761,Z1761⟩,⟨(R u49 Z2502 49),(R (R Z6468 u88 88) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3489,(R Z7138 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R Z7510 u88 88),(R u65 Z71 65)⟩,⟨(R u20 Z1207 20),(R Z4824 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1976,Z5673,Z1976,Z1976⟩,⟨(R Z2757 u56 56),(R Z6754 u4 4),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4013 u72 72),Z7689,(R (R Z349 u72 72) u103 103)⟩,⟨Z1406,Z5230,Z1406,Z1406⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨Z2990,(R Z6848 u4 4),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4426,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5443,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6124 u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3208 u128 128),Z7007,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),(R Z4627 u103 103),(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨Z1815,(R Z5560 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2521 113),(R Z6541 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3539,Z7207,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,Z7534,(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),(R Z4846 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2035,(R Z5709 u103 103),Z2035,Z2035⟩,⟨(R u63 Z2805 63),(R Z6777 u4 4),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4198,(R Z7748 u108 108),(R u65 Z441 65)⟩,⟨(R u20 Z1424 20),Z5255,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2214,(R Z5829 u103 103),Z2214,Z2214⟩,⟨Z3034,(R (R Z6866 u4 4) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4502,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1591 93),Z5471,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6212,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3317,(R Z7061 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z1107,Z4668,Z1107,Z1107⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨(R u113 Z2556 113),Z6608,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3593,Z7314,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7351,(R u65 Z20 65)⟩,⟨Z1148,(R Z4770 u72 72),Z1148,Z1148⟩,⟨Z1924,(R Z5626 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R Z6715 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z270,Z3856,(R Z7576 u88 88),Z270⟩,⟨Z1356,(R (R Z4877 u72 72) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z5736,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),(R Z6816 u4 4),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z524,Z4243,(R Z7820 u108 108),Z524⟩,⟨(R u29 Z1477 29),(R Z5285 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2255 12),(R Z5988 u4 4),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 Z3063 64),Z6923,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4547,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1733,Z5512,Z1733,Z1733⟩,⟨(R u64 Z2452 64),Z6420,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3410,(R Z7110 u88 88),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R Z7494 u108 108),(R u1 Z41 1)⟩,⟨Z1193,(R Z4807 u72 72),Z1193,Z1193⟩,⟨Z1960,Z5656,Z1960,Z1960⟩,⟨(R u49 Z2682 49),(R Z6738 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z310,Z3886,(R Z7641 u88 88),Z310⟩,⟨Z1390,Z5212,Z1390,Z1390⟩,⟨Z2161,Z5769,Z2161,Z2161⟩,⟨Z2975,(R Z6834 u4 4),Z2975,Z2975⟩⟩,⟨⟨(R u12 Z569 12),Z4370,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1505 29),Z5422,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2308 45),Z6060,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6971 u88 88),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z986 u84 84),Z4593,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1770,Z5537,Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z6484 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,(R Z7152 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,Z7516,(R u1 Z101 1)⟩,⟨Z1215,(R Z4829 u72 72),Z1215,Z1215⟩,⟨Z1987,Z5678,Z1987,Z1987⟩,⟨Z2770,(R Z6761 u4 4),Z2770,Z2770⟩⟩,⟨⟨Z357,(R Z4023 u72 72),(R Z7698 u108 108),Z357⟩,⟨Z1410,Z5238,Z1410,Z1410⟩,⟨Z2192,Z5802,Z2192,Z2192⟩,⟨Z2996,(R Z6852 u4 4),Z2996,Z2996⟩⟩,⟨⟨Z724,Z4442,Z724,Z724⟩,⟨(R u29 Z1556 29),Z5451,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),Z6140,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u63 Z3218 63) 64),Z7022,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4642 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,Z5567,Z1820,Z1820⟩,⟨(R u49 Z2526 49),Z6556,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3563,(R (R Z7231 u88 88) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3793,Z7540,(R (R Z189 u72 72) u76 76)⟩,⟨Z1327,(R (R Z4851 u72 72) u103 103),Z1327,Z1327⟩,⟨Z2043,Z5714,Z2043,Z2043⟩,⟨(R u120 Z2820 120),(R Z6796 u4 4),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u12 Z462 12),Z4207,Z7757,(R u12 Z462 12)⟩,⟨(R u12 Z1429 12),(R Z5260 u103 103),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2231,Z5840,Z2231,Z2231⟩,⟨(R Z3046 u127 127),(R Z6872 u4 4),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4515,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1627 u16 16),Z5479,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2384 45),Z6252,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3326,Z7084,Z3326,Z3326⟩⟩,⟨⟨Z1116,Z4683,Z1116,Z1116⟩,⟨Z1856,Z5599,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6624,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3613,(R Z7320 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,Z7368,(R u65 Z24 65)⟩,⟨Z1155,(R Z4775 u72 72),Z1155,Z1155⟩,⟨Z1940,Z5633,Z1940,Z1940⟩,⟨Z2628,(R Z6722 u4 4),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z290 78),Z3873,(R Z7605 u108 108),(R u78 Z290 78)⟩,⟨Z1360,(R Z4883 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5744,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R (R Z6821 u4 4) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z554,Z4314,Z7835,Z554⟩,⟨(R u93 Z1486 93),(R Z5290 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2259,(R (R Z6001 u4 4) u108 108),Z2259,Z2259⟩,⟨(R u64 Z3069 64),Z6946,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z934,(R Z4559 u103 103),Z934,Z934⟩,⟨Z1749,Z5521,Z1749,Z1749⟩,⟨(R (R Z2482 u108 108) u128 128),Z6436,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3437,(R Z7114 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R Z7502 u88 88),(R u65 Z63 65)⟩,⟨(R Z1197 u88 88),(R Z4815 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1966,Z5661,Z1966,Z1966⟩,⟨(R u113 Z2714 113),(R Z6742 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z322,(R Z3994 u72 72),(R Z7658 u88 88),Z322⟩,⟨Z1395,Z5217,Z1395,Z1395⟩,⟨Z2172,Z5780,Z2172,Z2172⟩,⟨Z2982,(R Z6839 u4 4),Z2982,Z2982⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4390 u103 103),(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u93 Z1528 93),Z5428,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),Z6084,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6982,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u20 Z993 20),Z4604,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1789,Z5544,Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6504,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3512,Z7165,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,Z7522,(R u65 Z115 65)⟩,⟨(R u29 Z1260 29),(R Z4835 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1999,Z5688,Z1999,Z1999⟩,⟨(R u120 Z2774 120),(R (R Z6767 u4 4) u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R Z4032 u72 72),Z7710,(R (R Z375 u4 4) u16 16)⟩,⟨Z1414,Z5244,Z1414,Z1414⟩,⟨Z2203,Z5809,Z2203,Z2203⟩,⟨(R u63 Z3006 63),(R Z6857 u4 4),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R Z748 u16 16),Z4458,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5456 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2356 109),Z6160,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u63 Z3268 63) 64),(R Z7041 u88 88),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4652,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,Z5574,Z1826,Z1826⟩,⟨(R u49 Z2532 49),(R Z6573 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3569,Z7285,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3813,(R Z7548 u108 108),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1333,(R Z4856 u72 72),Z1333,Z1333⟩,⟨Z2052,Z5719,Z2052,Z2052⟩,⟨(R u120 Z2872 120),(R Z6800 u4 4),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u78 Z492 78),Z4216,Z7774,(R u78 Z492 78)⟩,⟨Z1440,Z5265,Z1440,Z1440⟩,⟨(R Z2237 u108 108),Z5850,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3050 u127 127),Z6885,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4522 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5486 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6284,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3337,(R Z7088 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z1121,Z4688,Z1121,Z1121⟩,⟨(R Z1865 u108 108),Z5603,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2587 49),(R Z6648 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3617,(R Z7332 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R Z7379 u108 108),(R u65 Z28 65)⟩,⟨Z1170,(R Z4779 u72 72),Z1170,Z1170⟩,⟨Z1947,Z5640,Z1947,Z1947⟩,⟨(R u120 Z2659 120),(R Z6728 u4 4),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3877,Z7625,(R Z296 u72 72)⟩,⟨Z1376,(R Z4889 u72 72),Z1376,Z1376⟩,⟨Z2150,Z5756,Z2150,Z2150⟩,⟨Z2958,(R (R Z6825 u4 4) u88 88),Z2958,Z2958⟩⟩,⟨⟨Z558,Z4332,Z558,Z558⟩,⟨(R u93 Z1492 93),Z5296,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2263,(R Z6016 u4 4),Z2263,Z2263⟩,⟨Z3080,Z6950,Z3080,Z3080⟩⟩,⟨⟨Z962,Z4571,Z962,Z962⟩,⟨Z1755,Z5525,Z1755,Z1755⟩,⟨(R u49 Z2496 49),(R Z6452 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3463,(R Z7121 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R Z7506 u88 88),(R u65 Z67 65)⟩,⟨(R u20 Z1202 20),(R Z4819 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1972,Z5666,Z1972,Z1972⟩,⟨Z2734,(R Z6746 u4 4),Z2734,Z2734⟩⟩,⟨⟨Z340,(R Z4007 u72 72),(R (R Z7670 u88 88) u108 108),Z340⟩,⟨Z1402,Z5225,Z1402,Z1402⟩,⟨(R Z2183 u108 108),(R Z5790 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2986,(R Z6843 u4 4),Z2986,Z2986⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4410,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5437,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2320 109),Z6108,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3183 u61 61),Z6990,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u20 Z1000 20),Z4616,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1811,Z5552,Z1811,Z1811⟩,⟨(R u113 Z2516 113),Z6520,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3531,Z7182,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,Z7529,(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R Z4840 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z5699,Z2030,Z2030⟩,⟨Z2780,(R Z6771 u4 4),Z2780,Z2780⟩⟩,⟨⟨Z406,(R Z4043 u72 72),Z7733,Z406⟩,⟨(R u20 Z1418 20),Z5249,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2210,(R Z5821 u103 103),Z2210,Z2210⟩,⟨Z3023,(R Z6861 u4 4),Z3023,Z3023⟩⟩,⟨⟨(R u80 Z758 80),Z4490,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1580 93),Z5461,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),Z6192,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3276 64),(R Z7056 u88 88),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4662,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,Z5584,Z1835,Z1835⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,Z7310,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3830,Z7564,(R u65 Z227 65)⟩,⟨Z1344,(R Z4863 u72 72),Z1344,Z1344⟩,⟨Z2067,(R Z5725 u103 103),Z2067,Z2067⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6806 u4 4) u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z509 u76 76),Z4226,(R Z7780 u108 108),(R Z509 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5274,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2241,Z5866,Z2241,Z2241⟩,⟨Z3054,Z6892,Z3054,Z3054⟩⟩,⟨⟨Z883,Z4530,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5492,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6380,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3382,Z7092,Z3382,Z3382⟩⟩,⟨⟨Z1139,Z4701,Z1139,Z1139⟩,⟨(R Z1869 u108 108),Z5612,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2591 49),Z6668,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3632,(R Z7337 u88 88),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,Z7345,(R u1 Z8 1)⟩,⟨(R Z1145 u88 88),Z4723,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),Z5620,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6704,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z250,Z3850,(R (R Z7571 u88 88) u108 108),Z250⟩,⟨Z1353,(R Z4873 u72 72),Z1353,Z1353⟩,⟨Z2083,Z5732,Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R (R Z6811 u4 4) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z518 12),Z4235,Z7805,(R u12 Z518 12)⟩,⟨(R u29 Z1469 29),Z5280,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2251 12),(R Z5980 u4 4),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3060,Z6918,Z3060,Z3060⟩⟩,⟨⟨Z926,Z4543,Z926,Z926⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨Z2435,Z6408,Z2435,Z2435⟩,⟨Z3395,(R Z7107 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7491,(R u65 Z34 65)⟩,⟨Z1187,(R Z4801 u72 72),Z1187,Z1187⟩,⟨Z1954,Z5653,Z1954,Z1954⟩,⟨Z2668,(R Z6735 u4 4),Z2668,Z2668⟩⟩,⟨⟨Z307,Z3883,(R Z7637 u88 88),Z307⟩,⟨Z1384,(R Z4901 u72 72),Z1384,Z1384⟩,⟨Z2158,(R Z5765 u103 103),Z2158,Z2158⟩,⟨Z2968,(R Z6831 u4 4),Z2968,Z2968⟩⟩,⟨⟨(R Z563 u76 76),Z4362,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1501 29),Z5305,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),Z6048,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3100 u128 128),Z6957,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4584,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1762,(R Z5534 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2505 49),(R Z6472 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,Z7143,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3726,Z7513,Z88⟩,⟨Z1209,(R Z4826 u72 72),Z1209,Z1209⟩,⟨Z1978,Z5674,Z1978,Z1978⟩,⟨(R u120 Z2762 120),(R Z6756 u4 4),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4015 u72 72),(R Z7690 u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1407,Z5232,Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z5797,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2991,(R (R Z6849 u4 4) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4432,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1553,Z5444,Z1553,Z1553⟩,⟨Z2329,Z6128,Z2329,Z2329⟩,⟨Z3209,(R Z7009 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R Z4631 u103 103),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R Z1817 u103 103),(R Z5561 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),(R Z6544 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,Z7213,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,Z7535,(R u65 Z130 65)⟩,⟨Z1304,(R Z4847 u72 72),Z1304,Z1304⟩,⟨Z2037,Z5710,Z2037,Z2037⟩,⟨(R u63 Z2807 63),(R Z6793 u4 4),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4202,(R Z7749 u108 108),(R u65 Z446 65)⟩,⟨(R u12 Z1425 12),Z5256,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2215,(R Z5830 u103 103),Z2215,Z2215⟩,⟨Z3035,(R (R Z6867 u4 4) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u80 Z813 80),Z4506,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1593 93),Z5474,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6216,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3319,Z7066,Z3319,Z3319⟩⟩,⟨⟨Z1108,Z4675,Z1108,Z1108⟩,⟨Z1850,Z5595,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6612,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3594,Z7316,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7362,(R u65 Z21 65)⟩,⟨Z1149,(R Z4771 u72 72),Z1149,Z1149⟩,⟨Z1927,(R Z5627 u103 103),Z1927,Z1927⟩,⟨(R u113 Z2616 113),(R (R Z6719 u4 4) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3861,Z7579,(R u78 Z281 78)⟩,⟨Z1357,(R (R Z4878 u72 72) u103 103),Z1357,Z1357⟩,⟨(R u109 Z2115 109),Z5738,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R (R Z6818 u4 4) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4246,(R Z7821 u108 108),Z531⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5286 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2256,(R Z5992 u4 4),Z2256,Z2256⟩,⟨(R u64 Z3064 64),Z6924,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4548,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1734,Z5516,Z1734,Z1734⟩,⟨(R Z2457 u16 16),(R Z6424 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3432,(R (R Z7111 u88 88) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7495,(R u1 Z42 1)⟩,⟨Z1194,(R Z4808 u72 72),Z1194,Z1194⟩,⟨Z1962,Z5657,Z1962,Z1962⟩,⟨(R Z2705 u61 61),(R Z6739 u4 4),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z314,(R Z3982 u72 72),(R (R Z7645 u88 88) u108 108),Z314⟩,⟨Z1391,Z5213,Z1391,Z1391⟩,⟨Z2162,Z5772,Z2162,Z2162⟩,⟨Z2976,(R Z6835 u4 4),Z2976,Z2976⟩⟩,⟨⟨(R u12 Z575 12),Z4374,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1507 29),(R Z5423 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6068,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6973 u88 88),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z988,Z4595,Z988,Z988⟩,⟨Z1786,Z5539,Z1786,Z1786⟩,⟨(R u113 Z2509 113),(R Z6488 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,(R Z7154 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,Z7517,(R u1 Z102 1)⟩,⟨(R u20 Z1218 20),(R Z4831 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1990,(R Z5682 u103 103),Z1990,Z1990⟩,⟨(R u120 Z2771 120),(R Z6762 u4 4),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z363,(R Z4027 u72 72),Z7699,Z363⟩,⟨Z1411,Z5240,Z1411,Z1411⟩,⟨Z2197,Z5804,Z2197,Z2197⟩,⟨Z2997,(R Z6853 u4 4),Z2997,Z2997⟩⟩,⟨⟨(R Z745 u16 16),Z4450,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5452,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2334 45),Z6148,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7029,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4643 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1821,Z5569,Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6560,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3564,(R Z7250 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3794,Z7543,(R (R Z190 u72 72) u84 84)⟩,⟨Z1328,(R Z4852 u72 72),Z1328,Z1328⟩,⟨Z2045,Z5715,Z2045,Z2045⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6797 u4 4),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z473 12),Z4210,Z7761,(R u12 Z473 12)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5261,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2232,Z5841,Z2232,Z2232⟩,⟨(R Z3047 u127 127),(R Z6874 u4 4),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1638 80),(R Z5482 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6256,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3327,Z7085,Z3327,Z3327⟩⟩,⟨⟨Z1117,Z4684,Z1117,Z1117⟩,⟨Z1857,(R Z5600 u103 103),Z1857,Z1857⟩,⟨(R u49 Z2577 49),(R Z6632 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3614,Z7321,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R Z7370 u108 108),(R u65 Z25 65)⟩,⟨Z1158,(R (R Z4776 u72 72) u103 103),Z1158,Z1158⟩,⟨Z1943,Z5635,Z1943,Z1943⟩,⟨(R u20 Z2644 20),(R Z6723 u4 4),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u78 Z291 78),Z3874,Z7606,(R u78 Z291 78)⟩,⟨Z1368,(R Z4884 u72 72),Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z5745,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R (R (R Z6822 u4 4) u88 88) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z555,Z4318,Z7840,Z555⟩,⟨(R u93 Z1488 93),Z5292,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2260 12),(R (R Z6004 u4 4) u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u64 Z3070 64),(R Z6947 u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z936,(R Z4560 u103 103),Z936,Z936⟩,⟨Z1750,Z5522,Z1750,Z1750⟩,⟨(R u49 Z2490 49),Z6440,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3439,(R Z7115 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R Z7503 u88 88),(R u65 Z64 65)⟩,⟨(R Z1198 u88 88),(R Z4816 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1967,Z5663,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z6743 u4 4),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z323,(R Z3998 u72 72),(R (R Z7660 u88 88) u108 108),Z323⟩,⟨Z1396,Z5219,Z1396,Z1396⟩,⟨Z2179,Z5781,Z2179,Z2179⟩,⟨Z2983,(R Z6840 u4 4),Z2983,Z2983⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4396,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5429,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2316 109),Z6088,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,Z6984,Z3158,Z3158⟩⟩,⟨⟨(R u20 Z994 20),Z4610,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1799,Z5546,Z1799,Z1799⟩,⟨(R u113 Z2513 113),(R Z6508 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3527,(R Z7176 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,Z7523,(R u65 Z116 65)⟩,⟨(R u29 Z1261 29),(R Z4836 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2001,Z5691,Z2001,Z2001⟩,⟨(R u120 Z2775 120),(R Z6768 u4 4),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4038 u72 72),(R Z7712 u108 108),(R Z377 u16 16)⟩,⟨(R u20 Z1415 20),Z5245,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2204,Z5814,Z2204,Z2204⟩,⟨Z3009,(R Z6858 u4 4),Z3009,Z3009⟩⟩,⟨⟨Z750,Z4462,Z750,Z750⟩,⟨(R u29 Z1567 29),Z5457,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z6164,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7042,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4654,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,Z5575,Z1829,Z1829⟩,⟨(R u113 Z2549 113),(R Z6576 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3570,Z7307,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3814,(R Z7550 u108 108),(R u1 Z195 1)⟩,⟨Z1335,(R Z4857 u72 72),Z1335,Z1335⟩,⟨(R Z2053 u56 56),Z5720,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2878 120),(R Z6801 u4 4),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u78 Z502 78),Z4219,(R Z7776 u108 108),(R u78 Z502 78)⟩,⟨Z1443,Z5266,Z1443,Z1443⟩,⟨(R Z2238 u108 108),Z5854,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3051 u127 127),Z6887,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4523 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5488,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),Z6352,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,Z7089,Z3339,Z3339⟩⟩,⟨⟨Z1127,Z4698,Z1127,Z1127⟩,⟨(R Z1866 u108 108),Z5605,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2588 49),Z6656,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3618,(R Z7334 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,Z7386,(R u65 Z29 65)⟩,⟨Z1172,(R Z4781 u72 72),Z1172,Z1172⟩,⟨Z1948,Z5641,Z1948,Z1948⟩,⟨(R u120 Z2660 120),(R Z6729 u4 4),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z300,Z3878,Z7630,Z300⟩,⟨Z1380,(R Z4891 u72 72),Z1380,Z1380⟩,⟨Z2151,Z5758,Z2151,Z2151⟩,⟨Z2959,(R (R Z6826 u4 4) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R Z559 u76 76),Z4350,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1493 93),Z5298,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),(R Z6020 u4 4),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3082,Z6951,Z3082,Z3082⟩⟩,⟨⟨Z979,Z4572,Z979,Z979⟩,⟨Z1758,Z5527,Z1758,Z1758⟩,⟨(R u49 Z2497 49),(R Z6456 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3464,Z7122,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R Z7507 u88 88),(R u65 Z68 65)⟩,⟨Z1203,(R Z4820 u72 72),Z1203,Z1203⟩,⟨Z1973,Z5667,Z1973,Z1973⟩,⟨Z2743,(R Z6748 u4 4),Z2743,Z2743⟩⟩,⟨⟨Z343,(R Z4010 u72 72),(R (R Z7671 u88 88) u108 108),Z343⟩,⟨Z1403,Z5226,Z1403,Z1403⟩,⟨(R Z2184 u108 108),(R Z5791 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2987,(R Z6844 u4 4),Z2987,Z2987⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4414,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1533 93),Z5438,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z6116,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3205 u128 128),(R Z6994 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4623 u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1812 u103 103),Z5554,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2517 113),Z6524,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3533,Z7202,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,Z7531,(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),(R Z4842 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2031,Z5700,Z2031,Z2031⟩,⟨Z2785,(R (R Z6772 u4 4) u108 108),Z2785,Z2785⟩⟩,⟨⟨Z429,(R Z4044 u72 72),(R Z7734 u108 108),Z429⟩,⟨(R u12 Z1419 12),(R Z5250 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2211,(R Z5823 u103 103),Z2211,Z2211⟩,⟨Z3028,(R (R Z6863 u4 4) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z759 80),Z4494,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1581 93),Z5462,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),Z6200,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3277 64),Z7057,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z1091,Z4664,Z1091,Z1091⟩,⟨(R Z1840 u4 4),Z5587,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2553 113),Z6592,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3579,Z7311,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3843,(R Z7567 u88 88),(R u65 Z232 65)⟩,⟨Z1346,(R Z4865 u72 72),Z1346,Z1346⟩,⟨(R u120 Z2068 120),(R Z5726 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z6807 u4 4),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z512,Z4227,Z7785,Z512⟩,⟨(R Z1462 u76 76),Z5275,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2244,(R Z5956 u4 4),Z2244,Z2244⟩,⟨Z3055,(R Z6894 u108 108),Z3055,Z3055⟩⟩,⟨⟨(R u20 Z894 20),Z4534,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),Z6384,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3384,Z7093,Z3384,Z3384⟩⟩,⟨⟨Z1140,Z4702,Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z5614,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2602 113),Z6676,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3633,(R Z7340 u88 88),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7346 u108 108),(R u1 Z18 1)⟩,⟨Z1146,Z4724,Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z5622,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),(R Z6713 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z259,Z3854,(R Z7572 u88 88),Z259⟩,⟨Z1354,(R Z4874 u72 72),Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z5733,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z6812 u4 4),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4236,Z7806,(R u12 Z519 12)⟩,⟨(R u29 Z1470 29),Z5282,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2252 12),(R (R Z5981 u4 4) u88 88),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3061,(R Z6920 u88 88),Z3061,Z3061⟩⟩,⟨⟨Z927,Z4544,Z927,Z927⟩,⟨Z1729,Z5506,Z1729,Z1729⟩,⟨(R u64 Z2441 64),Z6412,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3397,(R Z7108 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3688,Z7492,Z35⟩,⟨Z1190,(R Z4802 u72 72),Z1190,Z1190⟩,⟨Z1956,Z5654,Z1956,Z1956⟩,⟨(R u120 Z2671 120),(R (R Z6736 u4 4) u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z308,Z3884,(R Z7638 u88 88),Z308⟩,⟨Z1385,Z5209,Z1385,Z1385⟩,⟨Z2159,(R Z5766 u103 103),Z2159,Z2159⟩,⟨Z2970,(R (R Z6832 u4 4) u108 108),Z2970,Z2970⟩⟩,⟨⟨Z564,Z4363,Z564,Z564⟩,⟨(R u29 Z1502 29),Z5310,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),Z6052,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6959 u88 88),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4591 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1763,Z5535,Z1763,Z1763⟩,⟨(R u113 Z2506 113),(R Z6476 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,(R Z7145 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3729,Z7514,(R u1 Z99 1)⟩,⟨(R u20 Z1212 20),(R Z4827 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1983,Z5675,Z1983,Z1983⟩,⟨(R u120 Z2763 120),(R (R Z6757 u4 4) u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4016 u72 72),Z7692,(R (R Z351 u72 72) u103 103)⟩,⟨Z1408,Z5233,Z1408,Z1408⟩,⟨Z2189,Z5799,Z2189,Z2189⟩,⟨Z2993,(R Z6850 u4 4),Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4434,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1554 29),Z5445,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),Z6132,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z7017 u108 108),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R Z4639 u103 103),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1818,(R Z5563 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,(R Z7215 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z7537,Z139⟩,⟨Z1307,(R Z4849 u72 72),Z1307,Z1307⟩,⟨Z2039,Z5711,Z2039,Z2039⟩,⟨(R Z2810 u56 56),(R (R Z6794 u4 4) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z455 u77 77),Z4203,(R Z7750 u108 108),(R Z455 u77 77)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5258,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2229,(R Z5835 u103 103),Z2229,Z2229⟩,⟨Z3041,(R Z6869 u4 4),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4508,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1606,Z5476,Z1606,Z1606⟩,⟨Z2382,Z6224,Z2382,Z2382⟩,⟨Z3320,Z7082,Z3320,Z3320⟩⟩,⟨⟨Z1111,Z4676,Z1111,Z1111⟩,⟨Z1851,Z5596,Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z6616,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3595,Z7317,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7363 u108 108),(R u65 Z22 65)⟩,⟨Z1151,(R Z4772 u72 72),Z1151,Z1151⟩,⟨Z1936,(R Z5629 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2617 113),(R Z6720 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3866,(R Z7581 u108 108),(R u78 Z282 78)⟩,⟨Z1358,(R (R Z4880 u72 72) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z5740,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R (R Z6819 u4 4) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z550,Z4247,(R Z7825 u108 108),Z550⟩,⟨(R u93 Z1484 93),(R Z5287 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2257 12),(R Z5996 u4 4),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u64 Z3065 64),(R Z6925 u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4555,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1735,Z5518,Z1735,Z1735⟩,⟨(R u80 Z2470 80),Z6428,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3434,(R Z7112 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,Z7497,(R u1 Z44 1)⟩,⟨(R Z1195 u88 88),(R Z4810 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z5658,Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R Z6740 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,(R Z3983 u72 72),(R Z7652 u88 88),Z320⟩,⟨Z1393,Z5215,Z1393,Z1393⟩,⟨Z2170,Z5774,Z2170,Z2170⟩,⟨Z2978,(R Z6836 u4 4),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z581 12),Z4378,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1509 29),Z5424,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),Z6072,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6975 u88 88) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u20 Z990 20),Z4599,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1787,Z5540,Z1787,Z1787⟩,⟨(R u113 Z2510 113),Z6496,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,(R Z7155 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3738,Z7518,(R u1 Z103 1)⟩,⟨Z1254,(R Z4832 u72 72),Z1254,Z1254⟩,⟨Z1996,(R Z5684 u103 103),Z1996,Z1996⟩,⟨(R u120 Z2772 120),(R Z6765 u4 4),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z369,(R Z4030 u72 72),Z7703,Z369⟩,⟨Z1412,Z5241,Z1412,Z1412⟩,⟨Z2198,Z5805,Z2198,Z2198⟩,⟨Z2999,(R Z6854 u4 4),Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z4451,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),Z5454,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z6152,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7037,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4644 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1823,Z5570,Z1823,Z1823⟩,⟨(R u49 Z2528 49),Z6564,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3566,(R Z7274 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3799,Z7544,(R (R Z191 u76 76) u84 84)⟩,⟨Z1329,(R Z4853 u72 72),Z1329,Z1329⟩,⟨Z2048,(R Z5717 u103 103),Z2048,Z2048⟩,⟨(R u120 Z2867 120),(R Z6798 u4 4),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u12 Z475 12),Z4211,(R Z7769 u108 108),(R u12 Z475 12)⟩,⟨(R u12 Z1432 12),Z5262,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2235,Z5844,Z2235,Z2235⟩,⟨(R Z3048 u127 127),(R Z6876 u4 4),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4519,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1644 80),(R Z5483 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2386 45),Z6264,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,Z7086,Z3333,Z3333⟩⟩,⟨⟨Z1118,Z4686,Z1118,Z1118⟩,⟨Z1860,Z5601,Z1860,Z1860⟩,⟨(R u49 Z2578 49),(R Z6636 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3615,Z7326,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,Z7375,(R u65 Z26 65)⟩,⟨Z1167,(R Z4777 u72 72),Z1167,Z1167⟩,⟨Z1945,Z5636,Z1945,Z1945⟩,⟨(R u20 Z2648 20),(R (R Z6724 u4 4) u108 108),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z292,Z3875,Z7609,Z292⟩,⟨Z1369,(R Z4886 u72 72),Z1369,Z1369⟩,⟨Z2133,Z5750,Z2133,Z2133⟩,⟨Z2947,(R (R Z6823 u4 4) u88 88),Z2947,Z2947⟩⟩,⟨⟨Z556,Z4322,Z7846,Z556⟩,⟨(R u93 Z1489 93),Z5293,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2261 12),(R Z6008 u4 4),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u64 Z3071 64),Z6948,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u20 Z941 20),Z4563,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1751,Z5523,Z1751,Z1751⟩,⟨(R u49 Z2492 49),Z6444,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3460,(R Z7116 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R Z7504 u88 88),(R u65 Z65 65)⟩,⟨(R Z1199 u88 88),(R Z4817 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,(R Z5664 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z6744 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z324,(R Z4002 u72 72),(R Z7661 u88 88),Z324⟩,⟨Z1400,Z5220,Z1400,Z1400⟩,⟨Z2180,Z5786,Z2180,Z2180⟩,⟨Z2984,(R (R Z6841 u4 4) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),Z4402,(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u93 Z1530 93),Z5432,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2318 109),Z6092,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3169 64),(R Z6985 u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u20 Z996 20),Z4611,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1800,Z5549,Z1800,Z1800⟩,⟨(R u113 Z2514 113),Z6512,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3528,Z7179,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R Z7524 u108 108),(R u65 Z117 65)⟩,⟨(R u29 Z1266 29),(R Z4838 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2002,Z5693,Z2002,Z2002⟩,⟨(R u120 Z2776 120),(R Z6769 u4 4),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4039 u72 72),(R Z7716 u108 108),(R (R Z378 u4 4) u16 16)⟩,⟨(R u12 Z1416 12),Z5247,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2205,(R Z5817 u103 103),Z2205,Z2205⟩,⟨(R u63 Z3017 63),(R Z6859 u4 4),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u80 Z755 80),Z4464,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5458,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2358 109),Z6172,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z7046 u108 108),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4655,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z5578,Z1830,Z1830⟩,⟨(R u113 Z2550 113),Z6580,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,(R Z7308 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3823,Z7553,(R u65 Z221 65)⟩,⟨Z1337,(R (R Z4860 u72 72) u103 103),Z1337,Z1337⟩,⟨(R Z2055 u56 56),Z5722,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6803 u4 4),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4222 u103 103),(R Z7777 u108 108),(R u78 Z503 78)⟩,⟨Z1446,Z5270,Z1446,Z1446⟩,⟨(R Z2239 u108 108),Z5855,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3052,Z6890,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4526,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5489,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6356 u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3373,Z7090,Z3373,Z3373⟩⟩,⟨⟨Z1128,Z4699,Z1128,Z1128⟩,⟨Z1867,Z5606,Z1867,Z1867⟩,⟨(R u49 Z2589 49),Z6660,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3619,(R Z7335 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,Z7390,(R u65 Z30 65)⟩,⟨Z1173,(R Z4782 u72 72),Z1173,Z1173⟩,⟨Z1949,Z5644,Z1949,Z1949⟩,⟨Z2662,(R Z6731 u4 4),Z2662,Z2662⟩⟩,⟨⟨Z303,Z3880,(R Z7634 u88 88),Z303⟩,⟨Z1381,(R Z4892 u72 72),Z1381,Z1381⟩,⟨Z2152,Z5759,Z2152,Z2152⟩,⟨Z2962,(R (R Z6827 u4 4) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R Z560 u76 76),Z4351,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),Z5300,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),(R Z6024 u4 4),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3087,(R Z6952 u108 108),Z3087,Z3087⟩⟩,⟨⟨Z980,Z4579,Z980,Z980⟩,⟨Z1759,Z5530,Z1759,Z1759⟩,⟨(R u49 Z2498 49),(R Z6460 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3465,Z7126,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R Z7508 u88 88),(R u65 Z69 65)⟩,⟨Z1204,(R Z4821 u72 72),Z1204,Z1204⟩,⟨Z1974,Z5669,Z1974,Z1974⟩,⟨Z2754,(R (R Z6752 u4 4) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z347 u72 72),(R Z4011 u72 72),(R Z7680 u88 88),(R Z347 u72 72)⟩,⟨Z1404,Z5228,Z1404,Z1404⟩,⟨(R Z2185 u108 108),(R Z5793 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2988,(R Z6845 u4 4),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4416,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5440,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2323 109),Z6120,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3206 u128 128),Z7001,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4624 u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1813 u103 103),Z5556,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),Z6536,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3536,(R Z7203 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R Z7532 u108 108),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R Z4843 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2032,Z5705,Z2032,Z2032⟩,⟨Z2787,(R Z6773 u4 4),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4194,Z7739,(R u65 Z434 65)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5251,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2212,(R Z5825 u103 103),Z2212,Z2212⟩,⟨Z3029,(R (R Z6864 u4 4) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R Z776 u77 77),Z4495,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1582 93),Z5468,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6204,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3280 64),Z7059,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z1095,Z4666,Z1095,Z1095⟩,⟨Z1845,Z5588,Z1845,Z1845⟩,⟨(R u113 Z2554 113),Z6596,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,Z7312,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3845,(R Z7568 u88 88),(R u65 Z233 65)⟩,⟨Z1347,(R Z4866 u72 72),Z1347,Z1347⟩,⟨(R u120 Z2070 120),(R Z5727 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z6808 u4 4),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u12 Z513 12),Z4230,Z7789,(R u12 Z513 12)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5277 u103 103),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u12 Z2246 12),(R Z5960 u4 4),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u64 Z3057 64),Z6895,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u20 Z895 20),Z4535,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5496,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z6388,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3385,(R Z7095 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z1142 u88 88),Z4703,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6680,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3635,(R Z7341 u88 88),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7347,(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),(R Z4769 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),Z5623,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6714 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3855,(R Z7575 u88 88),Z263⟩,⟨Z1355,(R (R Z4876 u72 72) u103 103),Z1355,Z1355⟩,⟨(R u45 Z2096 45),Z5735,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2927 113),(R Z6813 u4 4),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4242,Z7810,(R u12 Z522 12)⟩,⟨(R u29 Z1473 29),Z5283,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2253,(R (R Z5984 u4 4) u88 88),Z2253,Z2253⟩,⟨Z3062,Z6921,Z3062,Z3062⟩⟩,⟨⟨Z928,Z4546,Z928,Z928⟩,⟨Z1730,Z5510,Z1730,Z1730⟩,⟨(R u64 Z2449 64),Z6416,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3399,(R Z7109 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z7493,(R u1 Z40 1)⟩,⟨Z1192,(R Z4806 u72 72),Z1192,Z1192⟩,⟨Z1957,(R Z5655 u103 103),Z1957,Z1957⟩,⟨(R Z2678 u84 84),(R Z6737 u4 4),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z309,Z3885,(R Z7639 u88 88),Z309⟩,⟨Z1388,Z5211,Z1388,Z1388⟩,⟨Z2160,Z5768,Z2160,Z2160⟩,⟨Z2973,(R Z6833 u4 4),Z2973,Z2973⟩⟩,⟨⟨(R u12 Z568 12),Z4364,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1504 29),Z5420,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),(R Z6056 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3102 u108 108),Z6966,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4592 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨(R u113 Z2507 113),(R Z6480 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z7150,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R Z7515 u108 108),(R u1 Z100 1)⟩,⟨(R u20 Z1213 20),(R Z4828 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1984,Z5677,Z1984,Z1984⟩,⟨(R u120 Z2764 120),(R Z6759 u4 4),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z356,(R (R Z4018 u72 72) u103 103),Z7697,Z356⟩,⟨Z1409,Z5236,Z1409,Z1409⟩,⟨Z2191,Z5800,Z2191,Z2191⟩,⟨Z2994,(R Z6851 u4 4),Z2994,Z2994⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4435,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1555 29),Z5449,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6136,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u63 Z3217 63) 64),(R Z7020 u108 108),(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨Z1042,(R Z4640 u103 103),Z1042,Z1042⟩,⟨Z1819,(R Z5564 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2525 49),Z6552,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3543,(R Z7227 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3774,(R Z7539 u108 108),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1315,(R Z4850 u72 72),Z1315,Z1315⟩,⟨Z2041,Z5712,Z2041,Z2041⟩,⟨(R u120 Z2817 120),(R Z6795 u4 4),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z459,Z4206,(R Z7752 u108 108),Z459⟩,⟨(R u20 Z1428 20),Z5259,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2230,Z5838,Z2230,Z2230⟩,⟨Z3045,(R Z6870 u4 4),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4514,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u64 Z1624 64),Z5478,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2383 45),Z6244,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,(R Z7083 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1114,Z4682,Z1114,Z1114⟩,⟨Z1854,Z5598,Z1854,Z1854⟩,⟨Z2575,Z6620,Z2575,Z2575⟩,⟨Z3596,Z7318,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,Z7364,(R u65 Z23 65)⟩,⟨Z1154,(R Z4773 u72 72),Z1154,Z1154⟩,⟨Z1937,(R Z5630 u103 103),Z1937,Z1937⟩,⟨Z2626,(R Z6721 u4 4),Z2626,Z2626⟩⟩,⟨⟨Z283,Z3868,Z7582,Z283⟩,⟨Z1359,(R (R Z4881 u72 72) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z5741,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R (R Z6820 u4 4) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z551,Z4248,(R Z7830 u108 108),Z551⟩,⟨(R u93 Z1485 93),(R Z5289 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2258 12),(R Z6000 u4 4),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3066,Z6930,Z3066,Z3066⟩⟩,⟨⟨(R Z933 u84 84),Z4556,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1736,Z5519,Z1736,Z1736⟩,⟨(R u80 Z2476 80),Z6432,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3436,(R Z7113 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R Z7501 u88 88),(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),(R Z4811 u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1964,Z5660,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R (R Z6741 u4 4) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z321,(R Z3990 u72 72),(R (R Z7653 u88 88) u108 108),Z321⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨Z2171,Z5777,Z2171,Z2171⟩,⟨Z2979,(R Z6837 u4 4),Z2979,Z2979⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z4384,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1527 93),Z5426,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2314 109),Z6080,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6976 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z991 20),Z4603,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1788,(R Z5543 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3508,(R Z7156 u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,Z7520,(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),(R Z4833 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1998,(R Z5685 u103 103),Z1998,Z1998⟩,⟨(R u120 Z2773 120),(R Z6766 u4 4),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R Z4031 u72 72),Z7707,(R (R Z374 u4 4) u16 16)⟩,⟨Z1413,Z5242,Z1413,Z1413⟩,⟨Z2199,Z5808,Z2199,Z2199⟩,⟨(R u63 Z3005 63),(R (R Z6856 u4 4) u108 108),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R Z747 u16 16),Z4452,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),Z5455,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),Z6156,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7039,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u29 Z1057 29),Z4651,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1824,Z5572,Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6572,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3568,(R Z7276 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3803,(R Z7546 u108 108),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1330,(R Z4854 u72 72),Z1330,Z1330⟩,⟨(R Z2051 u56 56),Z5718,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2869 120),(R (R Z6799 u4 4) u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u78 Z491 78),Z4215,Z7770,(R u78 Z491 78)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5263,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R Z2236 u108 108),Z5845,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3049,(R Z6879 u4 4),Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4521 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5485 u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2393 45),Z6272,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3335,Z7087,Z3335,Z3335⟩⟩,⟨⟨Z1119,Z4687,Z1119,Z1119⟩,⟨Z1863,Z5602,Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z6644 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3616,Z7330,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R Z7377 u108 108),(R u65 Z27 65)⟩,⟨Z1169,(R Z4778 u72 72),Z1169,Z1169⟩,⟨Z1946,Z5638,Z1946,Z1946⟩,⟨(R Z2649 u56 56),(R Z6726 u4 4),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u78 Z293 78),Z3876,(R Z7612 u108 108),(R u78 Z293 78)⟩,⟨Z1370,(R Z4887 u72 72),Z1370,Z1370⟩,⟨Z2136,(R Z5753 u103 103),Z2136,Z2136⟩,⟨Z2953,(R (R Z6824 u4 4) u88 88),Z2953,Z2953⟩⟩,⟨⟨Z557,Z4326,Z557,Z557⟩,⟨(R u93 Z1490 93),Z5295,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2262 12),(R Z6012 u4 4),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3072,Z6949,Z3072,Z3072⟩⟩,⟨⟨(R u20 Z944 20),Z4567,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1752,(R Z5524 u103 103),Z1752,Z1752⟩,⟨(R u49 Z2493 49),(R Z6449 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3462,Z7120,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R (R Z7505 u88 88) u108 108),(R u65 Z66 65)⟩,⟨Z1200,(R (R Z4818 u72 72) u103 103),Z1200,Z1200⟩,⟨Z1971,Z5665,Z1971,Z1971⟩,⟨Z2731,(R Z6745 u4 4),Z2731,Z2731⟩⟩,⟨⟨Z325,(R Z4006 u72 72),(R (R Z7667 u88 88) u108 108),Z325⟩,⟨Z1401,Z5224,Z1401,Z1401⟩,⟨Z2182,(R Z5789 u103 103),Z2182,Z2182⟩,⟨Z2985,(R Z6842 u4 4),Z2985,Z2985⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),Z4404,(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5434,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z6096,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3170 64),Z6987,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u20 Z998 20),Z4612,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1801,(R Z5551 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2515 113),Z6516,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3530,Z7180,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,Z7525,(R u65 Z118 65)⟩,⟨(R u29 Z1267 29),(R Z4839 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2003,Z5696,Z2003,Z2003⟩,⟨Z2779,(R Z6770 u4 4),Z2779,Z2779⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4042 u72 72),Z7725,(R (R Z379 u4 4) u16 16)⟩,⟨Z1417,Z5248,Z1417,Z1417⟩,⟨Z2209,(R Z5818 u103 103),Z2209,Z2209⟩,⟨(R u63 Z3018 63),(R Z6860 u4 4),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u80 Z756 80),Z4470,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5459,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6188 u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7054,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4656,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z5579,Z1832,Z1832⟩,⟨(R u113 Z2551 113),Z6584,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3574,Z7309,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3824,Z7559,(R u65 Z226 65)⟩,⟨Z1343,(R Z4862 u72 72),Z1343,Z1343⟩,⟨(R Z2056 u56 56),Z5723,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6804 u4 4),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u78 Z504 78),(R Z4223 u103 103),(R Z7778 u108 108),(R u78 Z504 78)⟩,⟨Z1452,Z5272,Z1452,Z1452⟩,⟨(R Z2240 u108 108),Z5860,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 Z3053 64),Z6891,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4527,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5491,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2397 45),Z6357,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3375,Z7091,Z3375,Z3375⟩⟩,⟨⟨Z1131,Z4700,Z1131,Z1131⟩,⟨(R Z1868 u108 108),Z5611,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2590 49),Z6664,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3620,(R (R Z7336 u88 88) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3682,(R Z7489 u88 88),(R u65 Z31 65)⟩,⟨Z1174,(R Z4799 u72 72),Z1174,Z1174⟩,⟨Z1950,Z5645,Z1950,Z1950⟩,⟨(R u120 Z2665 120),(R Z6732 u4 4),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z304,Z3881,(R Z7635 u88 88),Z304⟩,⟨Z1382,(R Z4895 u72 72),Z1382,Z1382⟩,⟨Z2156,(R Z5761 u103 103),Z2156,Z2156⟩,⟨Z2964,(R Z6829 u4 4),Z2964,Z2964⟩⟩,⟨⟨(R Z561 u76 76),Z4352,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),Z5301,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),Z6032,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3093,Z6953,Z3093,Z3093⟩⟩,⟨⟨Z981,Z4580,Z981,Z981⟩,⟨Z1760,Z5532,Z1760,Z1760⟩,⟨(R u49 Z2500 49),(R Z6464 u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3467,Z7137,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R Z7509 u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z1206 20),(R Z4823 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1975,Z5670,Z1975,Z1975⟩,⟨(R Z2755 u56 56),(R Z6753 u4 4),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4012 u72 72),(R Z7683 u88 88),(R (R Z348 u72 72) u103 103)⟩,⟨Z1405,Z5229,Z1405,Z1405⟩,⟨(R Z2186 u108 108),(R Z5794 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2989,(R Z6846 u4 4),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4422,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1535 93),Z5441,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),(R Z6121 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u128 128),(R Z7002 u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4626 u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1814 u103 103),Z5557,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2519 113),Z6540,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3538,Z7206,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7533,(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),(R Z4844 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2034,Z5708,Z2034,Z2034⟩,⟨(R u63 Z2802 63),(R Z6774 u4 4),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4195,(R Z7741 u108 108),(R u65 Z440 65)⟩,⟨(R u12 Z1423 12),Z5253,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2213,(R Z5826 u103 103),Z2213,Z2213⟩,⟨Z3033,(R (R Z6865 u4 4) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4496,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1590 93),Z5470,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),(R Z6208 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3283 64),Z7060,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z1096,Z4667,Z1096,Z1096⟩,⟨Z1847,Z5589,Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R Z6604 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,(R Z7313 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3847,(R Z7569 u88 88),(R Z244 u77 77)⟩,⟨Z1348,(R Z4869 u72 72),Z1348,Z1348⟩,⟨(R u120 Z2073 120),(R Z5729 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z6809 u4 4),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u12 Z516 12),Z4231,(R Z7798 u108 108),(R u12 Z516 12)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5278,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2247,(R Z5964 u4 4),Z2247,Z2247⟩,⟨(R u64 Z3058 64),Z6903,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u20 Z896 20),Z4536,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5497,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),Z6396,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3392,Z7096,Z3392,Z3392⟩⟩,⟨⟨(R Z1143 u88 88),Z4704,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1873 45),Z5618,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3637,Z7343,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34756 ok34756)
