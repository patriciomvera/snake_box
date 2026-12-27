import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s33936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 57349) (lf 57349)) (node (lf 131404458746023) (lf 1144037459110920259) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644899552838074382) (lf 8265060179407863906358) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823917) (lf 1107986672530669576) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624254603) (lf 131954482479139) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 9150503887250951602216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 9372062994310682837068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662547) (lf 12349243412) (lf 16443662547) (lf 16443662547))) (node (node (lf 153937533648916) (lf 1080959579020197934) (lf 153937533648916) (lf 153937533648916)) (node (lf 8389107765) (lf 9150503889449974857772) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 1130537656284774412) (lf 2089183) (lf 2089183)) (node (lf 9372058511608756486326) (lf 15839199340) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 57727112241189) (lf 1080969474624847936) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564335815) (lf 9298122879135705120814) (lf 14564335815) (lf 14564335815)) (node (lf 7449927719) (lf 1130517868967493702) (lf 7449927719) (lf 7449927719)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 925743) (lf 1144050657881211000) (lf 925743) (lf 925743)) (node (lf 131956429430988) (lf 9298167919530025418806) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856700463) (lf 6051198665889813790732) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918828891447050372) (lf 963877533915988008) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418967) (lf 9298167911833444024360) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711950553) (lf 1144052852273938510) (lf 16711950553) (lf 16711950553)) (node (lf 13724936103172250566708) (lf 9076545764274534137878) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 319523) (lf 963869287243235380) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 9298167914032467279916) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 738671711003901972) (lf 843877) (lf 843877)) (node (lf 136904835801273) (lf 129756331606096) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 128105521160329) (lf 1008918479804039244) (lf 128105521160329) (lf 128105521160329)) (node (lf 972891882010476680) (lf 8855256909476329340980) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13282196226605860044900) (lf 1130537661385048152) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 8264925063722461151272) (lf 12148170899) (lf 12148170899)) (node (lf 16443449541) (lf 1135012667535769664) (lf 16443449541) (lf 16443449541)) (node (lf 1144046262788374758) (lf 108861046964236) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 663561) (lf 864785697394393132) (lf 663561) (lf 663561)) (node (lf 136901614280873) (lf 9297942734051098345516) (lf 136901614280873) (lf 136901614280873)) (node (lf 1827027) (lf 9372081019704308629600) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 135249997512726) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 864791194952532022) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304824) (lf 7084369475098456277038) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 1130531060825522212) (lf 1925283) (lf 1925283)) (lf 14020088513050675216444)) (node (node (lf 15772016811) (lf 131948912164931) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 9298077846437966217268) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241449) (lf 16846323828) (lf 15638241449) (lf 15638241449)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 8264961092519480180776) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003847) (lf 1080976068271784012) (lf 65426781003847) (lf 65426781003847)) (node (lf 7584161873) (lf 1107986672933322766) (lf 7584161873) (lf 7584161873))) (node (node (lf 3691175955) (lf 1116987276527599660) (lf 3691175955) (lf 3691175955)) (node (lf 1548467) (lf 8855256905078282829868) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1130534357481406472) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672183) (lf 114360350015526) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100617059377319) (lf 1144014371850010678) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369609413) (lf 918829986730311726) (lf 15369609413) (lf 15369609413)) (node (lf 15638241477) (lf 138004280049768) (lf 15638241477) (lf 15638241477)) (lf 1148555360443678910)) (node (node (lf 846771849111306380) (lf 1135024764781297750) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 9371954894725486215220) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930667) (lf 7674512142180183867400) (lf 68727060930667) (lf 68727060930667)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 1071952929991475342) (lf 1117024657037197379) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436465229) (lf 9371864823832450269238) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590573) (lf 108860778528776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 909820592747806859) (lf 878297596123529256) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11437512784544503578662) (lf 1008898681950814248) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 1117010363385823310) (lf 66526963769431) (lf 66526963769431)) (node (lf 16309182643) (lf 7969930269934786052116) (lf 16309182643) (lf 16309182643))) (node (node (lf 156136825323532) (lf 1135002774548742190) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953559221) (lf 1008900880974069804) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 1130485979371716622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295513) (lf 16510287990) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2751766537) (lf 1116999922857476160) (lf 2751766537) (lf 2751766537)) (node (lf 14564253833) (lf 9298167915131978907694) (lf 14564253833) (lf 14564253833)) (node (lf 16577798375) (lf 1130537660177088582) (lf 16577798375) (lf 16577798375)) (lf 3375385))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 7583834157) (lf 6420241649148895789096) (lf 7583834157) (lf 7583834157)) (node (lf 1761491) (lf 9372026953419035902006) (lf 1761491) (lf 1761491)) (node (lf 69826438291535) (lf 828744804203675660) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1171471) (lf 1080971124227833896) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 9372026945722454507560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 9371954913417183887446) (lf 761939) (lf 761939)) (node (lf 16443662517) (lf 972878684648833046) (lf 16443662517) (lf 16443662517))) (node (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 9372026947921477763116) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 1130534358286712852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531562716496056) (lf 127557845188696) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8560118005452542083208) (lf 1117004870861127756) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044953874766004360) (lf 7527136372163099492404) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 13282196226605860044840) (lf 1130533264412213352) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3391859) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 9371729708147047514152) (lf 16308920467) (lf 16308920467)) (node (lf 16443285653) (lf 9298122889031309770816) (lf 16443285653) (lf 16443285653)) (node (lf 1144046262788341934) (lf 118756651761676) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013707411) (lf 918841537910636588) (lf 12013707411) (lf 12013707411)) (node (lf 1116994424628740264) (lf 7527082324569524437036) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 2056403) (lf 9372081032898448162936) (lf 2056403) (lf 2056403)) (node (lf 66528440148023) (lf 972878685588357156) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8412526040113757855906) (lf 918841538581725238) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 8855256906177794457646) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069)) (lf 1139548161054703836)) (node (node (lf 59926403964965) (lf 138549404860494) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827885064449117683724) (lf 1080962874132250676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712016041) (lf 828739306377019400) (lf 16712016041) (lf 16712016041)) (lf 3440955))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 134702859493557) (lf 7527136365566029725736) (lf 134702859493557) (lf 134702859493557)) (node (lf 103366625961301253300994070) (lf 8855401037858544992332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507057856721) (lf 130851414065166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 1144008874291871788) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 7527136367765052981292) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1130481581190922252) (lf 1826911) (lf 1826911)) (node (lf 140204310421719) (lf 130853024677926) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 127005875314855) (lf 918839888039215168) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758931077) (lf 9150503890549486485550) (lf 13758931077) (lf 13758931077)) (node (lf 15906676901) (lf 138005219573878) (lf 15906676901) (lf 15906676901)) (lf 3162371)) (node (node (lf 8707709974640019669132) (lf 1144031961552699459) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 9298276004821570879540) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722466349) (lf 7674521149379438624776) (lf 62129722466349) (lf 62129722466349)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 3154485289) (lf 1144046257687216240) (lf 3154485289) (lf 3154485289)) (node (lf 62128917192781) (lf 1135007169977630774) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 118756383326216) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 368653) (lf 878301994170105896) (lf 368653) (lf 368653)) (node (lf 101717107957927) (lf 1144006672785195048) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297302) (lf 1117015860944044110) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528306159669) (lf 118757188632596) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1237135) (lf 864790088998453300) (lf 1237135) (lf 1237135)) (node (lf 16980091061) (lf 1144008871808450604) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401323098192) (lf 1130512367651176462) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1693419988264484952) (lf 114362363281476) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 92919941079177) (lf 1144019866924638272) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027366537) (lf 9372026949020989390894) (lf 14027366537) (lf 14027366537)) (node (lf 16040911047) (lf 1130533262801600592) (lf 16040911047) (lf 16040911047)) (lf 3522841))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 925737) (lf 7895981175048344272936) (lf 925737) (lf 925737)) (node (lf 14430134419) (lf 7896125303430559924288) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567834670) (lf 936849886958714892) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11745222795) (lf 1144006675268616232) (lf 11745222795) (lf 11745222795)) (node (lf 106115288719541) (lf 6715398563727063498796) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007711) (lf 9298276023513268551766) (lf 1007711) (lf 1007711)) (node (lf 16712114405) (lf 107762206408726) (lf 16712114405) (lf 16712114405))) (node (node (lf 29140078370853) (lf 1080971125033140276) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 7527082325669036064814) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 1130522263792844822) (lf 1876163) (lf 1876163)) (node (lf 1040507) (lf 135255768875116) (lf 1040507) (lf 1040507))) (node (node (lf 3154485291) (lf 1144026463994478659) (lf 3154485291) (lf 3154485291)) (node (lf 7181295691) (lf 9150449850652492824628) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404841) (lf 16846225512) (lf 132506789404841) (lf 132506789404841)) (lf 3457325))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 7896017203845363302440) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070428668052) (lf 9150666030031676768320) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 62129856946257) (lf 135249326424076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 963864889196724268) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 8855247897879028072492) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 1130485978969063432) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162423) (lf 114360215797796) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1368103) (lf 1008913531129298998) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 7527136368864564609070) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1130534359494672422) (lf 7047258149) (lf 7047258149)) (lf 9335178535360133824700)) (node (node (lf 59926403915789) (lf 139651063988302) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 8265105214304626065460) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 6051171642093026263048) (lf 16040960235) (lf 16040960235)) (lf 3408193))) (node (node (node (lf 335881) (lf 3359103) (lf 335881) (lf 335881)) (node (lf 103915996881045) (lf 8855301938875533361192) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 8855446073854818779212) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990160) (lf 9002686729286012026900) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14429642887) (lf 878300895061114926) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065187498) (lf 8855301941074556616748) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6376054863) (lf 1130494775330652172) (lf 6376054863) (lf 6376054863)) (node (lf 140204310323383) (lf 1107994372333289542) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6715398561535624495238) (lf 107215269249088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504384708614) (lf 1008901980485697582) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 1130522266879852612) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293443)) (node (node (lf 3154436111) (lf 1080987068958376032) (lf 3154436111) (lf 3154436111)) (node (lf 61028331806791) (lf 864791189248278582) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091627) (lf 7969732104954111623176) (lf 139104396091627) (lf 139104396091627)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 385065) (lf 1135043453861691459) (lf 385065) (lf 385065)) (node (lf 15101206733) (lf 9298122883533751631926) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574827) (lf 135249057988616) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552835723) (lf 918826693899681832) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107859607) (lf 9298122875837170237480) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 1135039055815114830) (lf 15101272279) (lf 15101272279)) (node (lf 66528306044981) (lf 90170020102166) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1843393) (lf 918841538447507508) (lf 1843393) (lf 1843393)) (node (lf 4362592311) (lf 9298122878036193493036) (lf 4362592311) (lf 4362592311)) (node (lf 15101305049) (lf 1130534357884059662) (lf 15101305049) (lf 15101305049)) (node (lf 136905775456441) (lf 118760544075846) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128104447402121) (lf 963882476215304227) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564335753) (lf 7527091336166825705524) (lf 14564335753) (lf 14564335753)) (node (lf 15503777959) (lf 16846028880) (lf 15503777959) (lf 15503777959)) (lf 3473693))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 7717953587) (lf 9371720700947792756776) (lf 7717953587) (lf 7717953587)) (node (lf 14161584277) (lf 9371864829330008408128) (lf 14161584277) (lf 14161584277)) (node (lf 132507192058031) (lf 1107986672799105036) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122889) (lf 810742501865848876) (lf 122889) (lf 122889)) (node (lf 136902151184567) (lf 7895990184446622285868) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827037) (lf 9298240000213807661152) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 9076770944255903072278) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95119098552453) (lf 1135014320561684532) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 8855247898978539700270) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1130538756467507222) (lf 1892547) (lf 1892547)) (lf 2089211)) (node (node (lf 11745468587) (lf 117653516173379) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 7896125296833490157620) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145189) (lf 1130537662861443182) (lf 16175145189) (lf 16175145189)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 11363716799950764670996) (lf 9297969753449839362088) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 48934106587207) (lf 9372062987713613070400) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584211025) (lf 6125057700878335901710) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147925139) (lf 1008913530458210348) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 7084369473998944649260) (lf 417835) (lf 417835)) (node (lf 761933) (lf 1130511267736879112) (lf 761933) (lf 761933)) (node (lf 136905775538391) (lf 127554355527716) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88859811120685952419553314) (lf 1116999922186387510) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1459208065340948484) (lf 8855301942174068244526) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7852564549) (lf 138001864130628) (lf 7852564549) (lf 7852564549)) (lf 14093884496544902398014)) (node (node (lf 130303739125901) (lf 1080981565829988419) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 9371909858729212428340) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 78074452492296) (lf 16040943787) (lf 16040943787)) (lf 3547567))) (node (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 9002857885867424759972) (lf 918826688195428392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 9150666036628746534988) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 7305658332095684329492) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972877333) (lf 107214061289518) (lf 5972877333) (lf 5972877333)) (node (lf 532541) (lf 918828887218683948) (lf 532541) (lf 532541)) (node (lf 17114603743) (lf 1130522263121756172) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968363702) (lf 13960151120) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382981) (lf 1144009971320078382) (lf 14027382981) (lf 14027382981)) (node (lf 7047274567) (lf 1130537660042870852) (lf 7047274567) (lf 7047274567)) (lf 3416479)) (node (node (lf 61026049777679) (lf 1135030262339436640) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 9298023804341949300790) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 8560036922513145774088) (lf 139104127639725) (lf 139104127639725)) (lf 3539277))))) (node (node (node (node (node (lf 286725) (lf 3293523) (lf 286725) (lf 286725)) (node (lf 131403384938639) (lf 1144037463741677664) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 8855355989767643299894) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 12349145096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476787339) (lf 136350381572163) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 9298077839840896450600) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 9372081008709192351820) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662515) (lf 9002893894868871446548) (lf 16443662515) (lf 16443662515))) (node (node (lf 153937533648904) (lf 1080971124630487086) (lf 153937533648904) (lf 153937533648904)) (node (lf 499757) (lf 9298077842039919706156) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 1130538755796418572) (lf 1843297) (lf 1843297)) (node (lf 2039929) (lf 1108016362565845102) (lf 2039929) (lf 2039929))) (node (node (lf 2751782921) (lf 1080969471201927232) (lf 2751782921) (lf 2751782921)) (node (lf 15638077639) (lf 9371909855430677545006) (lf 15638077639) (lf 15638077639)) (node (lf 7986798663) (lf 1130522267014070342) (lf 7986798663) (lf 7986798663)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362444841) (lf 1144052854756982908) (lf 4362444841) (lf 4362444841)) (node (lf 1728595) (lf 9371954895824997842998) (lf 1728595) (lf 1728595)) (node (lf 69826438324303) (lf 828743704692031500) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112161729912970) (lf 1008898686447255592) (lf 112161729912970) (lf 112161729912970)) (node (lf 135801968320663) (lf 9371954888128416448552) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040025) (lf 8855446079352376918102) (lf 2040025) (lf 2040025)) (node (lf 16712114419) (lf 91269531746326) (lf 16712114419) (lf 16712114419))) (node (node (lf 352291) (lf 1008905279020367907) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 9371954890327439704108) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 138001058529300) (lf 942181) (lf 942181)) (node (lf 1121531563521933528) (lf 9003083079038570184784) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 828755251310133384) (lf 1080976068271767619) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044949476048404616) (lf 9150404814656219037748) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 108807751488355205487820840) (lf 1130538760896692312) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 8855220874082240544808) (lf 16308936883) (lf 16308936883)) (node (lf 16443449493) (lf 1144019866924728384) (lf 16443449493) (lf 16443449493)) (node (lf 9372026984762366017710) (lf 114358605185036) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1225023080049508360) (lf 864785690951942188) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 136902151184553) (lf 9371729710346070769708) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827019) (lf 9298276037806919712880) (lf 1827019) (lf 1827019)) (node (lf 69827109511283) (lf 828753601907441700) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 125905692565637) (lf 878307492667850806) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 7527091332868290822190) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 1130533259848810532) (lf 1990851) (lf 1990851)) (lf 14020088513050138345532)) (node (node (lf 8633859947400709554314) (lf 131954482479182) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 9371864822732938641460) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081641) (lf 16846340214) (lf 16712081641) (lf 16712081641)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573461) (lf 8855256902879259574312) (lf 134702322573461) (lf 134702322573461)) (node (lf 47834326425623) (lf 1117004865827618892) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107241) (lf 12349194254) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838659603) (lf 1116999921515298860) (lf 5838659603) (lf 5838659603)) (node (lf 1548459) (lf 9150404810258172526636) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 1130537656016338952) (lf 1810637) (lf 1810637)) (node (lf 136905775440087) (lf 8560262118987189125158) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 96218610196615) (lf 1144014369366499382) (lf 96218610196615) (lf 96218610196615)) (node (lf 1876165) (lf 7896125293534955274286) (lf 1876165) (lf 1876165)) (node (lf 15638241445) (lf 138004548485228) (lf 15638241445) (lf 15638241445)) (lf 1148555360443547838)) (node (node (lf 1062952877763674276) (lf 1135024762163740739) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629901) (lf 9150666023434607001652) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792478797) (lf 8559955857719852957704) (lf 68726792478797) (lf 68726792478797)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 1117024662070427760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192783) (lf 963870381587415094) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307497500845) (lf 7969930263337716285448) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155085) (lf 810740302842593320) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 1080956277062484008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288983) (lf 1135024762163740750) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 8781587009179482718228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 156136825651220) (lf 1135014320159031342) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953559213) (lf 1080958476085739564) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 1130494775464869902) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528306077785) (lf 8560181070686570725444) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7046766629) (lf 1135012670153392192) (lf 7046766629) (lf 7046766629)) (node (lf 15637995657) (lf 9371954891426951331886) (lf 15637995657) (lf 15637995657)) (node (lf 15638257863) (lf 1130538759688732742) (lf 15638257863) (lf 15638257863)) (lf 3408153))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 925741) (lf 6641602578033813061672) (lf 925741) (lf 925741)) (node (lf 1990867) (lf 9298276005921082507318) (lf 1990867) (lf 1990867)) (node (lf 69826438291503) (lf 82472767504396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5301723147) (lf 1116985077504344104) (lf 5301723147) (lf 5301723147)) (node (lf 9076626847213796245654) (lf 9372062974519473537064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 9150666042126304673878) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 1107986673470193686) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1400995) (lf 1080962874132037667) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 9298276000423524368428) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 16845537300) (lf 1892581) (lf 1892581)) (node (lf 1121530463204868280) (lf 130856380121176) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1044936279962468488) (lf 1135019267223158860) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 864790089736650804) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028456) (lf 1130534363923857512) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3195253) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 7084360464600666636328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269854691524) (lf 9371909865326282195008) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1144045712696983726) (lf 127552744914956) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 94568939372588) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780456) (lf 810742496161595436) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056395) (lf 1130480481410842632) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 1044936279626416164) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412490009117514285188) (lf 107214598160438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 9150404811357684154414) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1130522264866586662) (lf 7315726437) (lf 7315726437)) (lf 1139548161054703804)) (node (node (lf 3020201997) (lf 138546787237955) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947084) (lf 1116991671688085556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063144) (lf 7674476113383164837896) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 101716973625493) (lf 864783492666884136) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 9150548943038434689100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587536) (lf 135249460641806) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429642899) (lf 1144008871808360492) (lf 14429642899) (lf 14429642899)) (node (lf 2056383) (lf 864785691690139692) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1130484879725854732) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421687) (lf 1107993272821661764) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100617059360903) (lf 918839882200670272) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 9298077843139431333934) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 2056376) (lf 16443547845) (lf 16443547845)) (lf 3187075)) (node (node (lf 1062952877763625100) (lf 1144031966183538774) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 9372062981116543303732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792429645) (lf 7969669054559328321544) (lf 68726792429645) (lf 68726792429645)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 4362461229) (lf 1144046255204073539) (lf 4362461229) (lf 4362461229)) (node (lf 6510223437) (lf 1144014369366589494) (lf 6510223437) (lf 6510223437)) (node (lf 8855504637150434525356) (lf 127552476479496) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 630797) (lf 864783498371137576) (lf 630797) (lf 630797)) (node (lf 135802102669491) (lf 8265105207707556298792) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272279) (lf 1135030259721961550) (lf 15101272279) (lf 15101272279)) (node (lf 68727329415221) (lf 6125057705276382412822) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1564823) (lf 878307492533633076) (lf 1564823) (lf 1564823)) (node (lf 16980091053) (lf 8265105209906579554348) (lf 16980091053) (lf 16980091053)) (node (lf 15101321433) (lf 1130522263255973902) (lf 15101321433) (lf 15101321433)) (node (lf 136905775554793) (lf 8560262135479863541828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 128104447402149) (lf 1144021520621748288) (lf 128104447402149) (lf 128104447402149)) (node (lf 14564237449) (lf 9298276001523035996206) (lf 14564237449) (lf 14564237449)) (node (lf 16040911015) (lf 1130534362313244752) (lf 16040911015) (lf 16040911015)) (lf 3375389))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 925761) (lf 8264916056523206393896) (lf 925761) (lf 925761)) (node (lf 16309182611) (lf 8855355995265201438784) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 972878683977744396) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745222791) (lf 1144021519011135528) (lf 11745222791) (lf 11745222791)) (node (lf 101717107974313) (lf 7084333445201925619756) (lf 101717107974313) (lf 101717107974313)) (node (lf 680011) (lf 9372062999808240975958) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 108861718052886) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88255274378863047984037892) (lf 1116991674574110772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 810743595673223214) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1130533258909286422) (lf 1876131) (lf 1876131)) (node (lf 1007731) (lf 135255903092846) (lf 1007731) (lf 1007731))) (node (node (lf 3154468875) (lf 1144026468625399884) (lf 3154468875) (lf 3154468875)) (node (lf 99740291179273090748661770) (lf 9298023803242437673012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 1130534364192292972) (lf 16712016103) (lf 16712016103)) (lf 3359023))) (node (node (node (lf 4764917767) (lf 3277175) (lf 4764917767) (lf 4764917767)) (node (lf 11363464594523139899412) (lf 8264952085320225423400) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1098999269451923604) (lf 9298239982621621616704) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7584211053) (lf 828743704826249230) (lf 7584211053) (lf 7584211053))) (node (node (lf 172051) (lf 1008900880973791267) (lf 172051) (lf 172051)) (node (lf 1007677) (lf 9150395803058917769260) (lf 1007677) (lf 1007677)) (node (lf 8389402717) (lf 1130493675550572552) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 8560262117887677497380) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30239724216359) (lf 1080963977066709046) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 864786791201767470) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1130537658029604902) (lf 7852630117) (lf 7852630117)) (lf 2089087)) (node (node (lf 90673421238057828838834188) (lf 1008923970718318659) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 8855401024664405458996) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 6124958618387998687240) (lf 15906726091) (lf 15906726091)) (lf 3440961))) (node (node (node (lf 11342520455) (lf 3383707) (lf 11342520455) (lf 11342520455)) (node (lf 134702859460757) (lf 9150449844055423057960) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 9150593979034708475980) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507124957392) (lf 82473304375316) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 9150449846254446313516) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 138001058463756) (lf 8523604055) (lf 8523604055)) (node (lf 140204310192311) (lf 13289062470) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8486322024707362447522) (lf 963875884313002048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503909063) (lf 1080959575597367342) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 1130531062973005892) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 7449468967) (lf 1117015860944044099) (lf 7449468967) (lf 7449468967)) (node (lf 44535523106831) (lf 7896071254737473241142) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873101) (lf 90169080578056) (lf 132507057873101) (lf 132507057873101)) (lf 3391821)))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 7583686697) (lf 1135043458626453624) (lf 7583686697) (lf 7583686697)) (node (lf 16174948557) (lf 9371909859828724056118) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574823) (lf 828740406157099020) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552835717) (lf 918841537642201128) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669479) (lf 9371909852132142661672) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 1144046255204073550) (lf 136904298930391) (lf 136904298930391)) (node (lf 13724936103172250681444) (lf 7231871356900223533078) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1835200) (lf 98961281417251) (lf 1835200) (lf 1835200)) (node (lf 4362592303) (lf 9371909854331165917228) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 1130537656418992142) (lf 15101305041) (lf 15101305041)) (node (lf 136905775325369) (lf 9003056051943247773766) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 101716168319113) (lf 963882483530252364) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638077577) (lf 819754093462863924) (lf 15638077577) (lf 15638077577)) (node (lf 9076870068535266164902) (lf 1130531064315183192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 3691405331) (lf 6715398561528040243240) (lf 3691405331) (lf 3691405331)) (node (lf 16443400341) (lf 963875879145553984) (lf 16443400341) (lf 16443400341)) (node (lf 140203907735727) (lf 12349177868) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 663567) (lf 878300894926897196) (lf 663567) (lf 663567)) (node (lf 136901614297257) (lf 8264925065921484406828) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810643) (lf 9372026976508780085344) (lf 1810643) (lf 1810643)) (node (lf 16980549813) (lf 118757322850326) (lf 16980549813) (lf 16980549813))) (node (node (lf 125905692598437) (lf 1144013272338382900) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028284) (lf 9150395804158429397038) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 16845553686) (lf 1892515) (lf 1892515)) (lf 2056435)) (node (node (lf 11611234443) (lf 117660831105102) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 8265060178308352278580) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 1130538762373087342) (lf 132506789388457) (lf 132506789388457)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740197) (lf 9371756729744811786280) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 9372081002112122585152) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695761) (lf 90169483231246) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925125) (lf 1080958476085461027) (lf 12147925125) (lf 12147925125)) (node (lf 1007667) (lf 7527091331768779194412) (lf 1007667) (lf 1007667)) (node (lf 1024093) (lf 1130522262853320712) (lf 1024093) (lf 1024093)) (node (lf 136905775538359) (lf 1044936279760633894) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88859811084653856798556166) (lf 1135007172595253302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512599404548) (lf 9150449847353957941294) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 138001998348358) (lf 6778560549) (lf 6778560549)) (lf 14093884496544365527102)) (node (node (lf 103915460010125) (lf 1080981571400237142) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 8855446060660679245876) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 6051198663690790535176) (lf 15772246187) (lf 15772246187)) (lf 3178821))) (node (node (node (lf 9814001136676590682123) (lf 3506559) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 9002857885867424759956) (lf 7896125290236420390952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 9298239989218691383372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896979) (lf 8560036929110215540756) (lf 7986896979) (lf 7986896979))) (node (node (lf 5972877321) (lf 1008901984982138926) (lf 5972877321) (lf 5972877321)) (node (lf 8389140541) (lf 7896125292435443646508) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1130531059214909452) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968232630) (lf 1108004267937939544) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1384489) (lf 1008911876090257472) (lf 1384489) (lf 1384489)) (node (lf 14564253893) (lf 8265105211006091182126) (lf 14564253893) (lf 14564253893)) (node (lf 7047274535) (lf 1130538759554515012) (lf 7047274535) (lf 7047274535)) (lf 3449251)) (node (node (lf 91277957943849737030778894) (lf 1135030259721961539) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100948774286038799349235726) (lf 9371810780636921724982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 91268592222216) (lf 130307900154029) (lf 130307900154029)) (lf 3359055))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855780147877691534) (lf 1117024657037197347) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 9150503894947532996662) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091565) (lf 107761266884616) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624270987) (lf 774711505823563816) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 9371864816135868874792) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1008923970718318670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 8560181044298291658772) (lf 16577880275) (lf 16577880275))) (node (node (lf 153937533632520) (lf 1116988376039227438) (lf 153937533632520) (lf 153937533632520)) (node (lf 8389107757) (lf 9371864818334892130348) (lf 8389107757) (lf 8389107757)) (node (lf 53332690018385) (lf 9396248588) (lf 53332690018385) (lf 53332690018385)) (node (lf 66528440393833) (lf 15973417070) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7046766631) (lf 1116998271643877440) (lf 7046766631) (lf 7046766631)) (node (lf 14027382921) (lf 8855446057362144362542) (lf 14027382921) (lf 14027382921)) (node (lf 6912794663) (lf 1130533262130511942) (lf 6912794663) (lf 6912794663)) (lf 3358987))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 368681) (lf 1144052852273938499) (lf 368681) (lf 368681)) (node (lf 5839151123) (lf 9150666024534118629430) (lf 5839151123) (lf 5839151123)) (node (lf 69826438324271) (lf 7969660049559096819724) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828891447050372) (lf 1008913530189774888) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010591510958326464662) (lf 9150666016837537234984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 9150593984532266614870) (lf 16711950553) (lf 16711950553)) (node (lf 16980549875) (lf 891813891356016662) (lf 16980549875) (lf 16980549875))) (node (node (lf 417827) (lf 1008905283517022260) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 9150666019036560490540) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 1130531059751780372) (lf 876647) (lf 876647)) (node (lf 1121531563521933496) (lf 130855843250256) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1044936279962468516) (lf 1080976073842098252) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874094915720) (lf 9297978767246163886132) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13282160193960349040680) (lf 14496522328) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 9150368779262130241576) (lf 12282388627) (lf 12282388627)) (node (lf 14832672917) (lf 8855401031261475225664) (lf 14832672917) (lf 14832672917)) (node (lf 1080995317913796782) (lf 8560262104693537964044) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5570207763) (lf 918828887084204067) (lf 5570207763) (lf 5570207763)) (node (lf 864792845495992488) (lf 6715425585324827770924) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056415) (lf 9372063014101892137072) (lf 2056415) (lf 2056415)) (node (lf 69827109511255) (lf 7969741127546529169444) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125906229436549) (lf 918834390481076278) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 7896026214343152943150) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 16845668388) (lf 1990819) (lf 1990819)) (lf 114852565098911132447113276)) (node (node (lf 1417261) (lf 136347495546947) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 963869282075787316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803241) (lf 5239505895649074839560) (lf 136905372803241) (lf 136905372803241)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447589) (lf 9150404808059149271080) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 1144026463994495052) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107217) (lf 114358739402766) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838659591) (lf 1135001675037114412) (lf 5838659591) (lf 5838659591)) (node (lf 2056381) (lf 9297978762848117375020) (lf 2056381) (lf 2056381)) (node (lf 2072797) (lf 1130538755527983112) (lf 2072797) (lf 2072797)) (node (lf 136905775440055) (lf 118758396592166) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 127005338443943) (lf 1144021519950659638) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613957) (lf 8265060175009817395246) (lf 1613957) (lf 1613957)) (node (lf 16443613413) (lf 138004682702958) (lf 16443613413) (lf 16443613413)) (lf 1148555359906676926)) (node (node (lf 1062944631225090188) (lf 1135024766928781398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 9298239976024551850036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 9002677715489687502856) (lf 68727060930637) (lf 68727060930637)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 1071961176664227982) (lf 1135039058432458864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223439) (lf 1008906378532208694) (lf 6510223439) (lf 6510223439)) (node (lf 139104127393965) (lf 114358336749576) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 106507) (lf 878300894658461736) (lf 106507) (lf 106507)) (node (lf 11437512780695877238806) (lf 1116985074618318888) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901719) (lf 1144031961552699470) (lf 8120901719) (lf 8120901719)) (node (lf 2007157) (lf 9002947938064399990804) (lf 2007157) (lf 2007157))) (node (node (lf 156136825651212) (lf 819754099167117364) (lf 156136825651212) (lf 156136825651212)) (node (lf 16980123837) (lf 1116987273641574444) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 138001058480142) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583256) (lf 108864805060676) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7046766601) (lf 1135012667535679552) (lf 7046766601) (lf 7046766601)) (node (lf 14564335813) (lf 9150666020136072118318) (lf 14564335813) (lf 14564335813)) (node (lf 15638257831) (lf 16845946950) (lf 15638257831) (lf 15638257831)) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 532521) (lf 7084324435803647606824) (lf 532521) (lf 532521)) (node (lf 1728659) (lf 9372080996614564446262) (lf 1728659) (lf 1728659)) (node (lf 61029808201775) (lf 90169349013516) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 5301723143) (lf 1134999476013858856) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 9372080988917983051816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007709) (lf 9298239994716249522262) (lf 1007709) (lf 1007709)) (node (lf 16980582645) (lf 12349259798) (lf 16980582645) (lf 16980582645))) (node (node (lf 1466531) (lf 1080962877555081268) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 9372062976718496792620) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1130511268676403222) (lf 1925349) (lf 1925349)) (node (lf 2056315) (lf 135254426697816) (lf 2056315) (lf 2056315))) (node (node (lf 1044936279962452104) (lf 1135019264605519939) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302231115) (lf 7896071253637961613364) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 1130537662458789992) (lf 136905372803303) (lf 136905372803303)) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 7527082322370501181480) (lf 1482805) (lf 1482805)) (node (lf 990910679371776148) (lf 8855446067257749012544) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1974385) (lf 129751768203276) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 107213927071788) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120764072) (lf 7896017206044386557996) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1126021967398977738) (lf 1130481580922486792) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975260727) (lf 12349374500) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8412526037914533249156) (lf 963870386754863158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 9297978763947629002798) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1130531060959739942) (lf 7852597349) (lf 7852597349)) (lf 1139548161054572732)) (node (node (lf 7315234853) (lf 138551552344142) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939107644646129676) (lf 1135006070466002996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 9076428662987640897544) (lf 7449976939) (lf 7449976939)) (lf 3350935))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (node (lf 134702591025317) (lf 7896071247040891846696) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 9298122895628379537484) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507124990184) (lf 7674521155976508391444) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118209782145171) (lf 1144021519279570988) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 7896071249239915102252) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 1130485979237498892) (lf 6510338127) (lf 6510338127)) (node (lf 135805995245751) (lf 13154844740) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127005875364007) (lf 918841539252813888) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687948871) (lf 9371864819434403758126) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547813) (lf 1130512371275055172) (lf 16443547813) (lf 16443547813)) (lf 3195139)) (node (node (lf 1433647) (lf 1080987066810892384) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 9372080995515052818484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 82472499068936) (lf 68726792233005) (lf 68726792233005)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 385069) (lf 1144046259834699888) (lf 385069) (lf 385069)) (node (lf 7583965261) (lf 8265105215404137693238) (lf 7583965261) (lf 7583965261)) (node (lf 9298226494919463764140) (lf 129751499767816) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167751181) (lf 878307491728326696) (lf 5167751181) (lf 5167751181)) (node (lf 105015777091751) (lf 8855401018067335692328) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777879) (lf 1144037459110920270) (lf 1777879) (lf 1777879)) (node (lf 68727597867109) (lf 828752501456273430) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1826959) (lf 918833290969448500) (lf 1826959) (lf 1826959)) (node (lf 1135012671898681516) (lf 8855401020266358947884) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101321425) (lf 1130531059349127182) (lf 15101321425) (lf 15101321425)) (node (lf 136905775554745) (lf 118760409858116) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101716168335497) (lf 112155421147203) (lf 101716168335497) (lf 101716168335497)) (node (lf 15637979273) (lf 9372062977818008420398) (lf 15637979273) (lf 15637979273)) (node (lf 16577781959) (lf 1130537660848177232) (lf 16577781959) (lf 16577781959)) (lf 3391773))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 8855211866882985787432) (lf 1466419) (lf 1466419)) (node (lf 16443449555) (lf 9150503900445091135552) (lf 16443449555) (lf 16443449555)) (node (lf 132507192090799) (lf 1062950676525318156) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95667109314694) (lf 783720904101576748) (lf 95667109314694) (lf 95667109314694)) (node (lf 136901614297269) (lf 7527055302971760164908) (lf 136901614297269) (lf 136901614297269)) (node (lf 1007691) (lf 9372081014206750490710) (lf 1007691) (lf 1007691)) (node (lf 16712114357) (lf 7969930271034297679894) (lf 16712114357) (lf 16712114357))) (node (node (lf 88255274414891845003001860) (lf 1135006073083625524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 7896017207143898185774) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1130534358420930582) (lf 1925351) (lf 1925351)) (lf 1007723)) (node (node (lf 7181033515) (lf 117653516173347) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 9371810779537410097204) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 1130537662727225452) (lf 15638257833) (lf 15638257833)) (lf 3457327))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950764785700) (lf 8855247895680004816936) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1098999269854576788) (lf 9372026958916594040896) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 62129856913489) (lf 9002677718788222386190) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 172037) (lf 1008900885470511148) (lf 172037) (lf 172037)) (node (lf 516147) (lf 9297969755648862617644) (lf 516147) (lf 516147)) (node (lf 794717) (lf 1130494775062216712) (lf 794717) (lf 794717)) (node (lf 113038991888536552793096246) (lf 9002983975657512042532) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 30239724199943) (lf 1080971125167358006) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1130538757541249062) (lf 7315693637) (lf 7315693637)) (lf 14093884496544902529118)) (node (node (lf 95119232770189) (lf 1008923977362178134) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 9150548929844295155764) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 828740405888663560) (lf 15906726059) (lf 15906726059)) (lf 3506497))) (node (node (node (lf 11342520453) (lf 3408255) (lf 11342520453) (lf 11342520453)) (node (lf 134702322458773) (lf 9298023796645367906344) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 9298167931624653324364) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506990739664) (lf 7969732111551181389844) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 963870385950048390) (lf 864786796906020910) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 9298023798844391161900) (lf 4362575925) (lf 4362575925)) (node (lf 8523604047) (lf 1130511268005314572) (lf 8523604047) (lf 8523604047)) (node (lf 135805189939383) (lf 972891881070067792) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8486285992611741450374) (lf 963875879145463872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430036103) (lf 1116988373153202222) (lf 14430036103) (lf 14430036103)) (node (lf 7449944167) (lf 1130533261996294212) (lf 7449944167) (lf 7449944167)) (lf 3326211)) (node (node (lf 7449468943) (lf 1117015865977405536) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806735) (lf 8855301946572114755638) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873069) (lf 828753600028393480) (lf 132507057873069) (lf 132507057873069)) (lf 3457357)))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 532527) (lf 1144050655733727352) (lf 532527) (lf 532527)) (node (lf 132506252353741) (lf 8855446061760190873654) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574799) (lf 7674485122781442850828) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 94567463469188) (lf 963862685005709347) (lf 94567463469188) (lf 94567463469188)) (node (lf 135802102669463) (lf 8855446054063609479208) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885015) (lf 1135043453861691470) (lf 16711885015) (lf 16711885015)) (node (lf 13724936103172250681396) (lf 7305658333195195957270) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1335331) (lf 98961281540148) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 8855446056262632734764) (lf 8523358271) (lf 8523358271)) (node (lf 15101272273) (lf 1130538755930636302) (lf 15101272273) (lf 15101272273)) (node (lf 136905641238713) (lf 118761215164496) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 128105521160357) (lf 1008918477656555596) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638143113) (lf 7896026217641687826484) (lf 15638143113) (lf 15638143113)) (node (lf 1908841) (lf 1130533263338471512) (lf 1908841) (lf 1908841)) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 7717969971) (lf 7084333443002902364200) (lf 7717969971) (lf 7717969971)) (node (lf 16443482329) (lf 1080969471202017344) (lf 16443482329) (lf 16443482329)) (node (lf 140203773485231) (lf 7969876222341210996748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 106505) (lf 819749701120606252) (lf 106505) (lf 106505)) (node (lf 106115288703145) (lf 8855220876281263800364) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 9298276029010826690656) (lf 1810635) (lf 1810635)) (node (lf 16443547829) (lf 127553416003606) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517145063557) (lf 1144013269854871604) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575609) (lf 9297969756748374245422) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 1130511269615927332) (lf 1990891) (lf 1990891)) (lf 2056427)) (node (node (lf 15772000427) (lf 123151745400899) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 8855355988668131672116) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712016101) (lf 16846274670) (lf 16712016101) (lf 16712016101)) (lf 3506485))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740181) (lf 7527091329569755938856) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 963882476215320652) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584194665) (lf 91268994875406) (lf 7584194665) (lf 7584194665))) (node (node (lf 98966046916740) (lf 1080958479508570156) (lf 98966046916740) (lf 98966046916740)) (node (lf 11585104751533025017898) (lf 7896026213243641315372) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843421) (lf 1130531058946473992) (lf 1843421) (lf 1843421)) (node (lf 140204444672231) (lf 12349390886) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 88859811120682653817520134) (lf 1135007169977540662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1459221259480481796) (lf 9298023799943902789678) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906709733) (lf 138002669437008) (lf 15906709733) (lf 15906709733)) (lf 115457101795695841518534718)) (node (node (lf 130304812884133) (lf 1117010366271782998) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 9150593965840568942644) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 6124985639985762959368) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195205))) (node (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 8265060171711282511912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 9372026965513663807564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395719213236274) (lf 9002758786880050085908) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5972860937) (lf 1008901980485607470) (lf 5972860937) (lf 5972860937)) (node (lf 4094074925) (lf 8265060173910305767468) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1130533258238197772) (lf 17114587351) (lf 17114587351)) (node (lf 9150697582724241866934) (lf 14497022040) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2751782949) (lf 1008913531800387648) (lf 2751782949) (lf 2751782949)) (node (lf 15637995717) (lf 8855401021365870575662) (lf 15637995717) (lf 15637995717)) (node (lf 7986864231) (lf 13154345028) (lf 7986864231) (lf 7986864231)) (lf 3482023)) (node (node (lf 131403384971431) (lf 1135030264486920288) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 918834384776822838) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 936849886690279432) (lf 139104396091621) (lf 139104396091621)) (lf 3408207))))) (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260774) (lf 1117024659922944112) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434573) (lf 9298077847537477845046) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057627309) (lf 7969885227341442498568) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624500363) (lf 878296496611885096) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 963862685006020648) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1080981565829988430) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 108861583835156) (lf 16577880243) (lf 16577880243))) (node (node (lf 156134677839884) (lf 1116999921649516590) (lf 156134677839884) (lf 156134677839884)) (node (lf 1024061) (lf 963864884029276204) (lf 1024061) (lf 1024061)) (node (lf 12986944728738600517712) (lf 16845471756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393817) (lf 16376070260) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 57727112241161) (lf 1116998268757762112) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638143175) (lf 9150593962542034059310) (lf 15638143175) (lf 15638143175)) (node (lf 16040927463) (lf 1130534361642156102) (lf 16040927463) (lf 16040927463)) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 532525) (lf 1144052856904466556) (lf 532525) (lf 532525)) (node (lf 12470512451469747699730) (lf 9298239977124063477814) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 61030076637231) (lf 81373255860236) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 112161729912964) (lf 1080956277062172707) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653869361651925158) (lf 9298239969427482083368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 9298167937122211463254) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 936849887629803542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351843) (lf 1008905279020490804) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 9298239971626505338924) (lf 12953575599) (lf 12953575599)) (node (lf 942187) (lf 1130533258775068692) (lf 942187) (lf 942187)) (node (lf 9187586568371679461560) (lf 135253889826896) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1044928033423917192) (lf 1117004865827602499) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874766020744) (lf 9371765743541136310324) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 13282196222757368004648) (lf 16846094424) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 9297942731852075089960) (lf 16308953267) (lf 16308953267)) (node (lf 16443482261) (lf 9150548936441364922432) (lf 16443482261) (lf 16443482261)) (node (lf 1144046262788374702) (lf 9076770938758344933388) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10134659219) (lf 918828892922937388) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780468) (lf 7084360466799689891884) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1728715) (lf 9372081028500401651824) (lf 1728715) (lf 1728715)) (node (lf 69827109511223) (lf 91270471270436) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6641602578041397330052) (lf 918834384642531382) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 8264961095818015064110) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 138001058676774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 139104664527037)) (node (node (lf 3020251173) (lf 136352529055822) (lf 3020251173) (lf 3020251173)) (node (lf 100344237589254090412032012) (lf 1008905279020580916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145129) (lf 5534653800828964536328) (lf 16175145129) (lf 16175145129)) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 9371765736944066543656) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 8265105227498765598796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074449) (lf 118756785979406) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5838921751) (lf 1135014320024813612) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 9371765739143089799212) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 16845438984) (lf 16980353229) (lf 16980353229)) (node (lf 136905775308983) (lf 127554489745446) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100616656707719) (lf 918839882200645667) (lf 100616656707719) (lf 100616656707719)) (node (lf 15369609413) (lf 8855355985369596788782) (lf 15369609413) (lf 15369609413)) (node (lf 15906676933) (lf 138005085356148) (lf 15906676933) (lf 15906676933)) (lf 9408965512754617893054)) (node (node (lf 1062952877763674252) (lf 1144031964036055126) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 9372026952319524274228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930605) (lf 81372987424776) (lf 68727060930605) (lf 68727060930605)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 8781505959233624260750) (lf 1135039060579942512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965263) (lf 1080963973643878454) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 9076770936559321677832) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 106501) (lf 819747502097350696) (lf 106501) (lf 106501)) (node (lf 11437512784544503480342) (lf 1134999473396236328) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967257) (lf 1080987063388209230) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867123) (lf 114359142055956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1279072875734794252) (lf 864790095440904244) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12685058221) (lf 1135001672419491884) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 1130511268139532302) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 13872496543863466164312) (lf 8781587035567761784900) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 101716168335525) (lf 1144019869408149568) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638077637) (lf 9298239972726016966702) (lf 15638077637) (lf 15638077637)) (node (lf 16577847527) (lf 1130531063778312272) (lf 16577847527) (lf 16577847527)) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3260771) (lf 4630814725) (lf 4630814725)) (node (lf 7583834153) (lf 7527046293573482151976) (lf 7583834153) (lf 7583834153)) (node (lf 16309215443) (lf 918839882334961728) (lf 16309215443) (lf 16309215443)) (node (lf 69826438094895) (lf 91268860657676) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5301985295) (lf 1135014319756378152) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 6641611587432091074604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 9372026971011221946454) (lf 778315) (lf 778315)) (node (lf 139104933028021) (lf 8560172038198548529174) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1351717) (lf 1080962874132160564) (lf 1351717) (lf 1351717)) (node (lf 1564855) (lf 9372080991117006307372) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1130512368188047382) (lf 1990885) (lf 1990885)) (node (lf 1024123) (lf 130857453863016) (lf 1024123) (lf 1024123))) (node (node (lf 1400875) (lf 1135019269370642508) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 8855301945472603127860) (lf 5167996939) (lf 5167996939)) (node (lf 16175145191) (lf 1130538761970434152) (lf 16175145191) (lf 16175145191)) (lf 3326251))) (node (node (node (lf 4764852231) (lf 3309941) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412517) (lf 810740297138339880) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854691476) (lf 9298167925027583557696) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129856946281) (lf 130851279847436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 945853788350218387) (lf 963864884028997667) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1130484879457419272) (lf 1810525) (lf 1810525)) (node (lf 69826975162455) (lf 8560181053094384680996) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8412526040113556504708) (lf 963877534855512118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 9371765740242601426990) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1130533259983028262) (lf 7047258181) (lf 7047258181)) (lf 1139548160517701820)) (node (node (lf 7315234829) (lf 139646433083459) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114897932) (lf 1144013269854961716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 76974940848136) (lf 7315742763) (lf 7315742763)) (lf 3375425))) (node (node (node (lf 73733) (lf 3539325) (lf 73733) (lf 73733)) (node (lf 134702591025301) (lf 8265006128515753967656) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 9371909871923351961676) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587536) (lf 8559964871516177481748) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282159239) (lf 810743601377476654) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 8265006130714777223212) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 1130493675819008012) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323415) (lf 972886383511928902) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 127005338427527) (lf 105558351306816) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736546106338197510) (lf 963865983540903982) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369543845) (lf 1130517868833275972) (lf 15369543845) (lf 15369543845)) (lf 3219847)) (node (node (lf 3154468903) (lf 1080987063388209219) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 7527136373262611120182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016382146554406048989228) (lf 828752500516749320) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 7583686701) (lf 1135043456478969976) (lf 7583686701) (lf 7583686701)) (node (lf 7584096337) (lf 8855401025763917086774) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 130851011411976) (lf 1957999) (lf 1957999))) (node (node (lf 5167751181) (lf 918826688060915747) (lf 5167751181) (lf 5167751181)) (node (lf 135802505339063) (lf 9150548923247225389096) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885015) (lf 1117024657037197390) (lf 16711885015) (lf 16711885015)) (node (lf 68727597867061) (lf 9076536757075279380502) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 122058542596238) (lf 918833285130903604) (lf 122058542596238) (lf 122058542596238)) (node (lf 1564735) (lf 9150548925446248644652) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 1130533258372415502) (lf 123709890961617) (lf 123709890961617)) (node (lf 136905775456473) (lf 114362497499206) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128105521160359) (lf 112163272900684) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638143185) (lf 9372080992216517935150) (lf 15638143185) (lf 15638143185)) (node (lf 16577781927) (lf 1130538760359821392) (lf 16577781927) (lf 16577781927)) (lf 3440925))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 9150359772062875484200) (lf 3691421747) (lf 3691421747)) (node (lf 14564352149) (lf 9298077853035035983936) (lf 14564352149) (lf 14564352149)) (node (lf 140203907735783) (lf 1098979473544347660) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 122893) (lf 878297596391964716) (lf 122893) (lf 122893)) (node (lf 106115288719529) (lf 783720898397323308) (lf 106115288719529) (lf 106115288719529)) (node (lf 12765696389844770111562) (lf 9150666047623862812768) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16980549861) (lf 114359276273686) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413531813) (lf 1135006070465912884) (lf 99517413531813) (lf 99517413531813)) (node (lf 2089151) (lf 8264952088618760306734) (lf 2089151) (lf 2089151)) (node (lf 1990887) (lf 1130537656955863062) (lf 1990887) (lf 1990887)) (lf 2072827)) (node (node (lf 90068884478223274941366282) (lf 117658683621454) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 918833285265195060) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 16846258284) (lf 136905372803301) (lf 136905372803301)) (lf 3375413))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 11363716799950764785684) (lf 9150395800859894513704) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1761367) (lf 9298276011418640646208) (lf 1761367) (lf 1761367)) (node (lf 7584211049) (lf 82472901722126) (lf 7584211049) (lf 7584211049))) (node (node (lf 434197) (lf 1008900880973979692) (lf 434197) (lf 434197)) (node (lf 1007679) (lf 9371756731943835041836) (lf 1007679) (lf 1007679)) (node (lf 8389369933) (lf 138001058430984) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672243) (lf 118758262374436) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 56628540203047) (lf 1116992774085738550) (lf 56628540203047) (lf 56628540203047)) (node (lf 1459221259950268482) (lf 8265006131814288850990) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7315693605) (lf 16845684774) (lf 7315693605) (lf 7315693605)) (lf 14093884496544902529086)) (node (node (lf 130303739125925) (lf 1080981565829988387) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 9298122882434240004148) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 7674485120582419595272) (lf 16040943819) (lf 16040943819)) (lf 3522881))) (node (node (node (lf 92368171745412) (lf 3441023) (lf 92368171745412) (lf 92368171745412)) (node (lf 6936804533563976614036) (lf 9371810772940340330536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 9371954907919625748556) (lf 135804653068487) (lf 135804653068487)) (node (lf 1990771) (lf 9002749779680795328532) (lf 1990771) (lf 1990771))) (node (node (lf 1543675913) (lf 878307492130979886) (lf 1543675913) (lf 1543675913)) (node (lf 4362575917) (lf 9371810775139363586092) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1130517865075179532) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968363734) (lf 1107999869891428432) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8486322021408760414342) (lf 963877535526600768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 1135002771931119662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 1130534361507938372) (lf 7986815079) (lf 7986815079)) (lf 3350935)) (node (node (lf 61026049810471) (lf 1135030259721961507) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 9150449851752004452406) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639757) (lf 7969741112153366380552) (lf 139104127639757) (lf 139104127639757)) (lf 3490125)))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 7583834159) (lf 1144050653250650179) (lf 7583834159) (lf 7583834159)) (node (lf 16175079633) (lf 9150593966940080570422) (lf 16175079633) (lf 16175079633)) (node (lf 69826572574767) (lf 78074720927756) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112159649513604) (lf 963862690173468712) (lf 112159649513604) (lf 112159649513604)) (node (lf 100617327796375) (lf 9150593959243499175976) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843417) (lf 1144050653250650190) (lf 1843417) (lf 1843417)) (node (lf 13724918087124272316468) (lf 8560036930209727168534) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 303139) (lf 107214463942708) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 9150593961442522431532) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 16845488142) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 136905641107641) (lf 127557308317776) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 128104447385737) (lf 1008918473160097859) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874766020804) (lf 8264961099116549947444) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 66528037642281) (lf 1130534362850115672) (lf 66528037642281) (lf 66528037642281)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 7895990182247599030312) (lf 12282405043) (lf 12282405043)) (node (lf 14832836757) (lf 1116998268757852224) (lf 14832836757) (lf 14832836757)) (node (lf 140203773452463) (lf 107761535320076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 663565) (lf 864785690750451747) (lf 663565) (lf 663565)) (node (lf 136902151184565) (lf 9150368781461153497132) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056413) (lf 9372063005305799114848) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513076) (lf 134150485868566) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99517413499013) (lf 1144021519816441908) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559225) (lf 9371756733043346669614) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 1130512369127571492) (lf 1925315) (lf 1925315)) (lf 2072701)) (node (node (lf 11745452171) (lf 123158389325902) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 9150503893848021368884) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 1130538762775740532) (lf 136904835899561) (lf 136904835899561)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025331) (lf 7896026211044618059816) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254295) (lf 1008918473160114252) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584194641) (lf 936849887092932622) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237015) (lf 1080971124496269356) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 1130533257969762312) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672215) (lf 7969885243834116915238) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88859811120685952352403462) (lf 1135014320695902262) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679557) (lf 9371810776238875213870) (lf 1679557) (lf 1679557)) (node (lf 16443580645) (lf 138003206307928) (lf 16443580645) (lf 16443580645)) (lf 1148555360443678942)) (node (node (lf 130303739076749) (lf 1117010368419266646) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 9298167918430513791028) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 828743704423596040) (lf 1941613) (lf 1941613)) (lf 3227973))) (node (node (node (lf 11476770955) (lf 112163272884259) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 8855355982071061905448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 9298276018015710412876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 936849887495585812) (lf 16577896691) (lf 16577896691))) (node (node (lf 153933104447496) (lf 1008913530592428078) (lf 153933104447496) (lf 153933104447496)) (node (lf 499765) (lf 8855355984270085161004) (lf 499765) (lf 499765)) (node (lf 1827031) (lf 1130534357749841932) (lf 1827031) (lf 1827031)) (node (lf 9372063017957162926262) (lf 1108013064030961768) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 22542605918217) (lf 1080969471201902627) (lf 22542605918217) (lf 22542605918217)) (node (lf 13356277897) (lf 9150548926545760272430) (lf 13356277897) (lf 13356277897)) (node (lf 7449927751) (lf 16845930564) (lf 7449927751) (lf 7449927751)) (lf 3514795)) (node (node (lf 131403384971407) (lf 1144037461594194016) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929432590) (lf 7896125297933001785398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823949) (lf 1044936277747367944) (lf 132507057823949) (lf 132507057823949)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p33936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425614882f0a00306140908fcb03e64002849c077001202d2801c12103e6195c80150919ffe1692847c0f5001601da7d7c58f0ba2151a151c12905463eba846c1290536165c0b950638252418a1aec3450a9e0d72826c347209911162cb829b050110e62228438a1170d141ae415d8242057282ac12107ee07e482a417980ca04a41518178a1131534385903ca10b04a4842508789ba147a826c45d06e13e4e090904c902304a414d8f92900f12dc403885b1021421614c8f92a107018c7d150818a9e15d432b85a4a0c7165c8314f9f8ba6133223bc0691f3d11ce23b8472886f10dc266507f89c6113a7e8c4ef1fa141f62ac869ea0f7073c2aa83c320d91f1643987c505b941e633f86f687ef15fc1fb836e88ab04a47c9445188a212ec22a5077806601da83ac4c7098611ea839c03100ed41c61718204a0df099c12e82f0a0db17342f75051a0a21faa239c473099941ae23880f4a0d307b405a50678072027a829c6d70a8d218602590529057218441585288fc704a40bb47738ee61f8a832c5d10c25418e14d8176a0c30d14013835ca0bf1744322505d8cc6161c322505b83820bc282cc0272095415e090858502b941563f5905102b5414e1a3858308b60dc2828c8190f5520e63f588390b41190e29e8642a09f14f43254839903220e2826c1f302b5412e1a2855906b9120e37c863d0a8d120624084c109054126214847e8ad719fc2b58546a08f00e480c5043850e410a156c58308ca0dc2155c2ab05ce0ab2821c121208541163b1864aa08715ec028815c850319fc38a86fc827b04f406d827d85020b8413e4f9380d23e4a820c6e11f9140fe06380dc8f63211c3d8503d8af2169a81dc56f029d40e6151829d034910e621c84cca06f01f404e50358cfe1afa819c67f0ad61afa818c29705260bc2817c32d054940b6295852d0c8540ae2078417082a317a814c26301b91bfe0738ec08df71bec29b86fea04f04a40bcc59702f140961938fa8a04702d40dd807d03d1408627f847aa03f0a2c43b87c190b61f0280ec73905e1406e0f181eb0376027a80cc07d013d405e215868a909721844255015825606ec011501383da1912808c0150a8d403e2c2836f868e0dba806c34700aa0dc2426c8451099402e11f82f0a01304a42c98546a00f032406e5005832a164c02d8174a0071694800c15b1fff192441a4ffd837208127fdc5470e761a1426648658b0e172a3bcc8650ef23fe640e850a90b321a4386877b8ef621621adc34506b51f9e42f87e68267047c09946818e761a027fbc3450a9e0d6a7fac64503720bc2340c68109993fce2a785a69fe31aec3a640a78a020cdc3b240a3814600240534fef89c60d7c1f34fed8e7213f437987629fd7170c7f4c41b0ce93f9e19587390dae1d8a7f2c6b70d4a151a7f1c7310d8a1d527f0c3050bda1d0a3eac823104a1f523a7c739065613e43b1858f061a13843a785d11fad0f3e27c8fde87930f2425583ce9fbf1ce419587649fbb139c3a74fdb88163f6630e8f249faf1cdc3a6874f0cfe15942a3476f824e00d42b6826d033605323b6c0050ede1db27eac5d707710dde03383769fa71ce436b876309821a2a7e8c50d0eb63f3e7a0881a9f9b207c3c6c85b0f190dde1a784790b2a0dda7e5c6570aea16a27e4c3310ec13f1e12382f09f8b1ad43934fc3847e0a9a7e0c0c701e91d9e39c87669f7f0d3409380430045213e21484cc9087217c42147738ee6213a3d0c7a1106d3ef640c87e28f4321843d047a581920bc23bbc7770f493eee7d183a49f7316442cc82069f6f04e40114fb589b613545904f478ad2184a3ffcf470ffd3ece2e886409f631ce40bc85930b2e1d9a7d7c59702ed3eb609481788ff71fec439881a9f571a1c37e4fa98372082a7d3c4e308993e962ca8fa3869e0dda7d0cf8d0a193e7e1a7859906ed3e76094859902f13e6e26f841907cd3e66185834090a321cc3fd483d90a220f27cbcf971972181c5904f978c06183458e4f958e6e1d3a3eec8610fb93e4e2cc81769f2320f442887de900b21cc4024f8f8f2a20723bec77d0ffd3e367a1881c9013209440447a38fc620643d14f8b86163da2405c7dd10c2202a7c4c7bb10b61e5a3b0c7390ec13e1e3ee8861106d3cee2948f3b10753e1634b83010e813e0e2e886109f031eec42d886890e321c443987b69eff06e41034f7d8372182c09d81e29ef714dc29e86409ef314ac29686409eef0784178812f046a09527bac77f10d93dce04585df1ed13dc62c786f89ea30c0c7a84f6f9e82218a7b6c73109ea18743aa4f6385fe3d8a7b5c12b025a0bc27b4c1b903cd3d9e17182069ecb1cdc189860d0ea11f5e39787d69ec71cbc26d86970e813d867a4833a9ebf1f443cac8670f293d7609b8f5b861e07827acc7d10f73219c3dc4f5786a20d4c2664f5584b63d327a9c0d10d1a113a7a8c4db0bce1d0a7a7c23f1e9b06e418782f09e97136c0854f499e861f423c1c783100a11aa414c23705151f5e26d87408f4f1e7c324c85f0f4d191e32385350c911e063c087d68ed71dac41485289e8f211c43c47b5908e1ed23d9c8730f653d16214844e835304f40d44f4390ce21927a0c87310e13cfe0dc8f3d861e078a79dc85f10513ce643888730f9d1dfe3bf879a9e6f102c79ac4ed0a19144626a82f90215143e28884a70a1d) (ReplayFast.packedGroup 6 0x13e41988f950ec61d942fc9170a2ab0c4c8aa5181826e09da8bfc61f0eb545f611f827aa2f71ab48bd470f8b3a1c3a0b3c167054945ee189917989c21d328bbc15105113e061808f810e8145562709154a2eb164c0b951738c760cd41038061041545c62c78fd6a2df3d043ad5149825e45228b6c42d019d45ae3c0885ca2d318743ad51678d8a1d628b2c5690299458e09b8278a2c310a423e515f8d1a09ea8aec1530511456e1d683fca2b3034413e515780c2008a8aac6051f2942a62c790a8a2a713d41d6914ca2a318bc3ad5143a2860fe28a7c0d702153e067c08256a29b1d6c3ff83fca2970bb40f15149811607928a3c08b021d451627a9136a2871ffc3ae51418ef621da89fc7c910f544f6193820a886b10d4266513b8da61d6289cc0e7051544de19091358d8e1d620e9c24f03a544ce89683c6a263448c07f512f879644b63fa87989013202443d512b8d821d623e6c7cd10d944a62b68148a24f0ee4266512590d61fd41e551238f2a1e2a890c1e1037a183a888c03f2221447e0b08204a23b158c0a4511b8ac6446601a814aa22f16140ad51158192092a889c7030a414136030904ca223032c06e510f866e1d8a886c4f90ec521160308844a217156c867510985e21a0c125510782ea08043f1510580ca0a643f15103807e15b413a814c80531544014510181023f5287fc7d1067543f629681c305e1436e2ec81c2a10b063c84241938086064a7c9c3cb0fea1fba0c9c19321b516062c08f92a1f709ac0a650f98ab60d6a87bc3b50bb943d611f82a8a1e7017c83450f18b3205d2877c6610b4943b61ad8f870b4900a601481cb026543ae2b6814c8f4300bc09a87a1207943a625c847ea1cf0c3c7b450e58ac6052a871c7e50eee04d2870c02f0aa2437484587db0fba192441b815b042e169286fc0350f3543760c587a29edf3dbc3ad47a38ab604cc3d1908aa1b716342b187e302ea0534100814aa1b315bc0a650d780b641ca86ac56f0295434e01a8146a1a300d403b50cf805e422a82ac57b20a90fbe2bd818702b50fa61f484bd07dd1eb62c2805503e60fc43d650698b0a0154324906902b54336303866ea09b080c7a8c5931f5921161018844908f3d44423443f865e0aa2219c4330d0e033a21bc43f086d203e029904c8dab19e482586d5101e1f8272dce5b01763b42865c3250681432628587c71039431e2cb8174a18b07042a350c39f0e1482860c8370b4120e641c836ea17f14d430750bd80fe070a85dcf870b4142de24790b68fdb163c3f650b98d6a112a85bc48b195542d62c3855d0cc6172a859c55d0b9542c63ee8356a15f017403b50ad89f6147a855c33105e142a67bd8700a14f13843a450a58a96196c41c50a38a96196c2d050998b223e8a83dc4dd089941e626e84cca0ab153c33085a5106a192442d505181b2033a423c02b108d40a60f8815aa0070b7c1575001847e09e27f8c02d20953f8e2c4871320f13b2e76581851d8516ae22685a9898e0f9a290c5ab0a4216a27f0c8350b413ec628081169f0b0edc0444f519f0e214a439c8530a9e00b4433c8370fba422a42fc57906dd216e02681f10af6056a429c54f0b4921268289056908f0efc7fb47ad8f5a403a3f6cf7b0ded1eb63f687ad02b521162c981748907163c241483380724262418c57b200520be2bd9000905b15fc82a482582523ec2411c65320f515ae1a6856a855b0d1c1564819819240a240bc72f1fc11d3e39b8ff0879f1d3c1e7481589e63f8a3a2c72f0e8904d608f813486af0d141ab4359868a0d620afc12102bd0dc61a3837082b704840ad4159824205623abc7310ead1d76398875c8eb31cc43ac47558e621d52409c72f1ea11f663978f848e831cbc3a047438e5e1d0a3adc7310eb51e763ec879c8f231f643c847c9904a1f223fbc82510451f3641287f68f1f20943c741b78f9a06da3bac7cd0ee91ebe40c87ae8ee320643b847eb90321faa3fac8470fe91e1e42387868f77216c3dd467d90ce19f23e3c8670f8d1da643387688fe7219c3f947cb90e61f2a03dc87300f51efe43987be901f2114429442790be109a1d9c85f0765001642f80048cfb212433e4529906614a2406c8310a51200e4178528900320b429444b7902e12da3f7c813096d1f2e40684b68f93205425b47c7901e12da213c801084d1ebe401842687671fbc1d942dd8f960b723c2c7c905b91da63e382dc836f1ebc0db407b8f0a01ea002c76900091dc63b880048eeb1dd400243f7809e0fda850c05920e5415e02a9056a077049c81d50178e76405a807c055201d3f561a88fd49fbb1cdc7ee468b8e761a2a0e1c12b03851d7e39c875e8ec71ce43b147658e721d920bac12902e905ce094817287730d441dc414f824e053a0a6c1270299052609381488297049c0a54171825205c22eec73d0bb91d3639b874c8e971cdc3a547498e6e1d22125c12d0495051e09381468ea31cdc3a847d7860e1f5a151c06505453fb61988fec814f1ce40534f9d80d23e727b2c4e71ec9427e17682e9054d4276011853902e907ae214847a83cb079417181eaa13700b41ae509981ba006404e5003830a400a802c5d10c1d3d3e01b839e8f37016403b4201865a3d3a0fec79b05ba20943e54177832a016c09490050b2607f41008176a12f016c0ca90628f5b1f343d6417782ee)) (q (ReplayFast.packedGroup 6 0x4bee3fa928ca5f3138c95252f786be0fa297ac4d70bda4a3a979c5d103c520960bc882500c2219a826d04d104a019408b52f181ce0402977c08b23214bb635a926aa18b0bb417190c4a5d70bb41718278841f02c401141638166058c10752e984861a2a83ed07d1fe14b9e46a88d90a8d27b64f689f10a8d4b961f6838d07d54b8e1208022a5c30c3c7a68f6b0486151a96fc4e306be49dc22552dd8b7219d25abcaef042a2d5a904c30509b6482493a52db8d1a09fa948c6f125214b66116822714654b5e10392c904154b561da83b703854b4e0df820ea5a300f41d450c59ed6431417852cf843a089c55d52cd981a02bc5a352cb80c2418a964c0610fc54b1e09b81a6a58b2d5c10c8a6ea587170c33952c184860bc295fc34d069e0e7a95ec3630d7a15c295dc52f0a561bf2932d26504fd4ae61788f6b037a151a95bd23114f94ad60dd80b4a047015c81152b3803203d2958c22d043a2902957c6850a8d4ab61d4839f00ba3e8a955c05b02e14aa602b8866a54f06e41878f5503c14a961af83e4a547020c0e152a1a21e484c053529f861e078c94ec25b05e14a6e30b92998a021d7a94bc69f109a200a94ac63f0a8d4a4e116823315394a463758546a51f0254946c40923114a2e215844aa51306f487b5287894649b2942c3191ec14a0e3c0833aa5031f5c068868d08a149fe3ca9230a4fb1b84887527b865e0bc293cc30f026e48e413f5277898e0f928cfc5e5233d49d626d91c0a4e7483c3365271826e3cfa937c3610ae149b61af8450a4d7128c39552699026136c7ba91c0a4cf151c372816d054d499617681e8a4c709840f4526180e2040a372c6db0dca151a21fc23f087d497e187814124bb06e40f1520f8c6a18e42a34fd18e623f427b3c3271ecd0bf62bd920e84ab0bf412a50dd805e43723d0c55b0f41496e2bc90eea2ff0c8c8bf52298a9a48a2902c58d2409475620291d4a39b139c8e6514f85fe453a8b1c30f22c51e8e01787a2a05300b484547af809a40a2399c34b0f5d109e1a584268cfb1ccc33e41b7824606da1d9c349076548ee18191f2a2770c8489d5237862248ea8c8c307246d43e601790f8a22f015488b485b860a4642156c18510b5014e02982ac87bf15a41ef50d58086435288dc19f223540ee021903a9f5f0cac7ef8faf0ec5496626884110a1947ce26c91f2a4af136419d8f5f23e5495626a82ff091e142c7c791e2a2bf0c1c26d87951e86042c8af87d6a4a70584817513b89e644ea928c6db0dca47c2927c4f906621d8a926c4df083a147a918c4d92461492e277850aa4931ad4227524782ca151c39d82431e9905960b286391efd4916275924389aa142a920c63b014d48fe67c84cc9ecf3d9c1a0523d8a163f3c3ac511f865a447a887c501221d48ee357874aa4730bb4170813703c5455e103820b00fa455a8a5c30f058204dc8a59162a46f136c086523580c2409a919c60d1fb948c6049810ca45f0cd431d8760a0a71b748294fb1866e140405387630c6e414a433c3371f610f7e01d81df029d0f4e1e983df09990a3e0138866851b0a3c16a828c8c63173431850bb8e661cd43b543ef80920fba7e0c54f20b21c2c85d4dd380b23f026e8cdd302fa3742916c5d12457164432052298aee1c142d3509186be0ea20add09102b5489e38585a6a44b1ba42a352238ab600bc911482d80aa20b2911d04b04a2438a809c58500aa1924809815aa44300bc2ad8132a43f181c04f5011802e404290ec60f0136184290dc3bb1fed3e867d08742a4333e343a152158076485290bc6f3055d41f63b9907ca42b15a40ef814aa427163c32252118062027a907c54b030e1692906c4db060e1d0a878c06921e1482e26d8742a4131e744378742a40f1b7c23d505d8ba24172902c71d032e172a901c7a702b509d601f8274a0cb159c8324029831600a2020c041207d41961ec90648097012c1b852018ba240228ffc34d069e0e928fec5770e12169a8fdc13f03c147e6356874c907f20fc7de835aa3ef0dfc1be81a6a3eb072c04988c88e9f1394188874ea3e7025c08651f18be617fc2a351ef86a60d3c23e51ed8ace159422551eb89fe1b9c079847ea3d31f043e951e78e7a47962eb84cca3c713548a751e181d603c401151df89de1cc426a87c6a3bb10a424251db88521254226427584ea46ea8ecc1bf0415475e1a6835107c947562689188a3a717f42f88546a3a31a9c35c8546a39f13bc89a8fcf0a15473630183eca39713548e05135864244d28e4c4d523823e3c28551c7881a13b48e2c4d52382470e7c7850ca3830c0c048810ca0cb199483251bf839a09628dec5d3077146ee2b6814ea3731b7c106c4fd0ec5082610682e9041146de30183e4a36b058415551b38c7646b28d8c161213e081a8d7c4f9235b0cd43b241738b2e05ca8d5c431019d46a61868f94a34f01840b851a589fa3f7a8d1c2fd026209628d0c5690295457e068915e8c8714dc321519f89ae1d0a8cec16302d60b228cdc8590fad46663708762a32f46447ba810ea32b187c3ab519382c2081a89ac4ef226946462f684d70e89205e26b881684ab0b640e38254a31f18ec820518d85aa095a8c5c5c5035946261d683caa30f1abc3a647718ee220328c2c6010bea151a8b3c4f322cd460e18e8758a2d313d48b44809901211aa8b8c4e10626) (ReplayFast.packedGroup 6 0x864551485d84322a7c5308a890d8e18bc7994287850e046a3c8c05925511bfe183935a850f4e544fc885d05620afc15e828727320a1c8b68071000e086437f93a3061e01c467382f104d61e440ea8de780e237ec6f38ded1b9e061407c80bf1c2638441cb8e0c8dff2e1c02c8057022e219c27f8b8b16f61bec36386fe850f001c1878a4114c245b47358e2f050e4e4c05e80c123221e7443784db060e07143a185df20360d7c20d8f110f463b42143c30f2636290467382f1035e0a1c9c9535989b60c1c18f872f021644c43c987b30f8a0a140fd4287860e290418f872f275237ec08882871bda180414281e505ba4c9604593589c5f2904735830f000e45b41838a61063e1cbc0a0826b0f224c9405e91910f264e6c17881af03aa1f1471782851c554e6e69d80f71a554c9698d8287948237b46fd80e703e60a1c5498e171c32163c80886e90c9539ae5308a9f00b2015c08b886709fe2a2455186fb015e1b1c735516d89b60c1c18782ed04b64c9242ed39513f20ac415f82bd10ba45b49cd8071043208c45c293a1274737ec0be8df2a743136c183830f20ee41cc13f81e50d1a177c30387451eea4c229cdc85d061e4e829ccc219168d4de60f0808b03c64c8e2ef92b5860e136c991516d90ba0c3c5208a9f14c24e649d093a322da002406d827f0d1a4bfc55186c7256a466c07d931f81f2379a95ac6c71ce637b407e919aa2db0c3c9d08a41114622949c9937901ce2a4c27f8117256a45b417891ab20294ad618792b503c64c7c0f05379953e228c452830f2736136c18388a3114a0c3c068810b0f2e1e340808487091a2a4c06c84ff085211f480a837326f14e8e26d8307061e41dc839827f03ca1a342ef874510da1dfc95b860727254e66530830f02224e849d1939905e206ec9d280db04fe1a349d480bd261e46429d5c66707414ea66ec81f11bf54e9e4378744a74b228c452802323c2031c549827f0d921234346919aa747136c183830f0f36428483b800b006e079413f80f50bbe1a343a28495085221b47d3877f256d4e8626d830705da4c960f1932503c121761878127027e096c13580770f224e8410c88ff00e2339c42e53a180ee22949cdc85d22db22942649399019e008c03e8ce7017a341a42ec2f122da40523c8c12701be04449cd88ff14822d1c5c3807119ce0bc40dd91e116f61b2424681030f121e443df885d051a0614388539f83ae0bc29cdc21901be049c4528a9f14c24e6417881bb03aa478454986c9091a4e6c9cec0bd0172387a9cdc1030f121efc14681f11bb14e6667380b91a3d487e90f81e0a72f218c7a0913aa72b4e0c08d53938442086454e53258bbe4c929c8c5b10a8d4e3e9bb828aa71b0bb40f0536180e24d846fd537f8646459a647c62f191d44c618391311e954c9e18392b71eea4c9a130c26105e14dde3df8792a6b31dfc8c8509380ae424a98ec05901e9313e183931c93f34ddc627937f067a4e340dc9377189e4dfc15e82b1057e32f46108aa113fa27e4187823119724dbc9c28cc1040e409464983210d8e13d40a8845525961d6443b87c1051a4d6414480df194e08d427f82f1099212128fdd1fb00ed4e369bb8c4f26fe0af4550821917114e2e1938340a11f016484750c780b6431a9c4c20b040a164c9c3c05b0fc547ee83991faa70b497c31a86392702483a9c1c30f06814e0639d92e0a6ff4ddc627830f26fb0ca41a0537b8022027a9bcc1e305e21cec8c25027835a069402d90269ea3016c7a8416781de059a9bbc33902354dd68b48c92a6970cd49a55373890e04129b8c3331e99497e300925ea6df0ccc31d933f25ad4db606f8116a6d702bc64953698dce03cc154536780d64d962e381a68783135c1e087429fc31dac7f05363800e05c20b9c1731f3a05c40328480a6c337cc0c08e12a1ef08fc35982010e7643da9afc32d03720c3c09b82b302c2078c7bf866303494d7618c833aa6b73d2c3eb92db81a24b6a9acc0e70da60a32412c501066e209299bd33718414d5e176827ea6ab0bec3a053538de61d9a9a8d23123822bf2933c4f516114656363919483ef07dc3ab50f7847e0804196873d24cd17ce2f990f6a69f04dc0f2534da51a32529a5c63f0c7a4b829a4c60703c93ec605386331f614d1e2048c8ea68b15a413f5343882a319a9a0cf571fad4cfe19a863f040e165c94c504d811607a2412c825209a4a6299ec6031fb94cee30381e2a6730be491853379542054c5c45335a33e31ca8a8c4f522a14cce54f8a61228a2a22998d23118e5480e0289202a2e70ccc0dc863b22e64a648318f7ea65f1724395487da50621f2996c4bb098e0fb2995c5c50cd94ca609692e2a64f2a748cf8a7ca64b022c991c7431eea4642990cf430f2a136c8c887430116177c873531f8c0e411a98ecf430f2a0c3c26d915f23221d0c420c2ed0116210298dc73d037a0bc2359c30f02821acc13c53198c2e19ba98bd269157521062ef81e68b9f49d455d42d9835e078a0dbc5cf036e21042f741f785b207dc144531584823d32989c4db060e4c3c085420f8166083a3e6c8170f9a4bd2988d0a1022d4c3e7ba87d6a61b02a4433530ba4623002984d23116c94c1e09f9018a60b0d7c8ed507d8cf21c1483e530380ca05d2980c41b1fdd4bfe05a88669f233e442f752bd8b72050495e52fd8126))) (q (q (ReplayFast.packedGroup 6 0x50549f08a3324ea1e4c3978a6100f2294c11b917315460c84a19c7c5038e506a7eecfdd023550c635886a3252948be26d914e9fbb503c185943100f208947ee5173a45e18ec8b98f66a86301e41128ace84a33d2c76682510fad509e8a787930f2e1e743e287bb10de06bca13542f8fa24d727b9c30709b61e547a18f72a85b08dc43a88770f721f043bd8257051603e4386542b80660372a14d14f0f2e1e743dd886f284f094c3a1812f0bbe078aa12ce131eea467aa11c52b0d7d50867a09145178d507e18384db0f26218c7b9d1911ee61d0aa0bc32122d13f767ee9416a8370c04a0d9274a83b010c86c541b81ae50663cb87bb04a5505e06b8e031d0241dc019801301b9505603c8a53146629045508a61046e504e0d8830524ea0c7c39781fca8232cdc10a8acea81f4df408d540d8abe1afaa05c1af0f89502604993a0a80f08dc26d80d7229e50167c48256a807004c97f5401973e1f5c26d93ff90da1dfc8a753fd8016004c03b53fb846e3e0626d8f80a7f31ac42a353a189b60c1c9d09190a7eb079c0f19393807643aa717d3931c5e29029f1c01b001a027a9e2c353069a112a8bad3c516391a86350917518451a8634e8cbf0d9232a234ec6c70da63292291c6a10a461a729efc31d22d14a5631e9294a6db3d048c1535b82d641da9a8c27b007e09e29a3c42b099940ae815934718e13c2637d8f08a6670074007809ca5a70c4435d874a80f31d3c03c5267a51a2a228acc36901b63e9a7dfc4e307da131c22949f1940627c430e89be953b49a454e4fb58a72163c96980229de74db407f4e198d1a45626f3c071153905be1c58ef280f305bc999807905620acc577407980f2046a577d2d910f74fd457747718a7a14d437e4079a6660cf415f82bd067e01e20dbc4950852033e1af8fa680f31dc40f6816f27c219349208de70e5e499c43d80cf1f6a2b7c5918b1f046a0c1c1908695161213d489b88750f2a3d0c3b48e1323221d0c03c81b69bcf2c841128aa0819f1dc40b793e1248221ec46a88d9019d21ee112887a819f1dc40b793e12482499c3468fb515be2c8c58f8a331fba0c1c19086c727c606fc6f393df019e185c3ab8b0910ea13d43ca8f4323224d449ad8743017e02dc27190d50bbe45341d583ec9bcf002c00380db04fe3efc01a803b08a2386437d906308e2379a067d3df27f201dc0118e1901b210b406780eb0df54fe6059820900b6373c05b8dd8a7c74b041788ce71b86425c7b88206a4cf499c11293e2a7ef159430853f5844a29ba9f9c87d0eb54fc60958129040d4fbe2b48610a7db185c3aa505b8e7a416a9f5c429092a4fa6271835f089503be07780e900454f9e9ee806504094cce999811aa77f0c9c9df533386124e2c3b8487b95464ccc43d9274a7cb32fc1908c1ea4cf05bc5908b23163e2b7c3eb88631e82499c89b52c18e764b029f1d3a515414f869f08a3304562a729f0c22504622c729eed3dd04154f7e81b809d002206fc8ec93dd840a164c3f153db8622461a427c4e3109d436e048809315f9020e04190daa7b341cc018801101393f760388a328bef139c7ee85f725894f5e27f884ea7331e548e047718ee205bc08d82bd27314f563649138a7a7054415253d18f1a04029b4c32f26d126764ce89a100454f3e4318742a79b08545c4519986624662967c32f054d059e1978166a4f708fc93d4b57a59e2d5a9ddc1a5035a016c7d64771a776046a0aac15702aa1dc29e5c21516414f26038810483ef0c7c7a087bf03ee1f129e3c4971e894f168b48b08a787121c99753c180ae01da9dfc30906814ef627f8116a7770c249be53b980e203fa9dbc4f110a220141fe84b308d54c5e5c4931717094ed62e1872a9e933d243eb53b389c60f929d8c4ff01e6045a9d7c5950df14eb618f832318454ea62cb86f890f71dfc43d53a78442085458e53a5a61e49d29d1c32b06814e863ce93a68b9f2e2498785cea73f024459045f38c6617ca9cdc4c9097e11329ccd399042a086451953999482089455d53958a023d5a949cf5f0675448e8918104989b4a4c537823118994dee839803126f54e162d7866ea70713d48a6538180ae016c10252c58e6e443c05385010b1e4d02958d2b125894d2e15e937ca64f0c7c8ca5321861e096c9cf52a98a7214fc320416f8e9e05ba8b6c30f0d7218243a55107802205c27aac6050cd939ae04981089c5f08641188b849c270c1c91849f9831a060c76d485d860e3d2a0b7c11b065205ba143c4fd235905be08d828710ba4e0c15e910705620afc0dc89f91eaa05bc2c68e2f1cd601c46738e131e9a062c12d8df29eab06e488292c90fc64b5c08b80171eaa45b426291fb8ba24a7a8bacc1f0d8a30528b9c59725ad45b69c090089cd739ac551510783721ce499f8201220e4b2403288669eab001c008830f0282078c0f0860b013d2176187885d13ff0af41a0485d850e06e410280b31efe27e49c182bf056238bc8b689ff22e621724ffcf7f1eaa27fc551516d9efe45b48ba8f5580e24e8c6738f54a2eb22944519384a2db1d4c7bc88651cd63cce0388dfb030a384a735d33310ea0c1c9904e2f861e47ea4ffc73903720c3c452934b264e050430581e290bb280c4ff9384850f4e54143811b057a0afc1589175211a4aac412885d14822d1c5c38b8b0d8e01c470c485d90ba) (ReplayFast.packedGroup 6 0x17a497d8798a39b0d341a89333239944e620d85c70ce917de0d291bb0355095612a811a851318743aa40e18cfe1be2028c3210f261e647a087bf0f0e1d74144828b0c2e054402880e10412081c2c080a9035e1ea4061807b00de1db212ac0910606072418681b300f20954920933d014617dc5298bbb17c251649e591f309b22f745cf87930f321b1c1908f410fea2f1c27a928d0eba177c30b8d058b8e19b22fbc30d01220c0ca1d87970f7617dc68280d705aa0c0c9e145f78606024499e943b0f2e1eec3cc87f514fa136406b85f724cd34160488d05061a4f2c1818091267a50ec3cb87bb0f321fd43c980d701220c0c2fb93e5046e44e29f2cc01181a32ee26c928c8bef177c0e6874b0d1a096212ac30303660724186807904aa08ac9f093cb17b631c460e91f3046e1e5c06b93e484ab0c9c39b830d1ed60244181807909ce17dc3a6868d04564f849e58bdb1976307439883212842035c12a945d9f12041aa2dd405020d5166193945785860d02a2ac30d0e994d4e1989352a87f1a4434c8528a86f162c2a353b1801240fa9d3c6ad0e914d0600380b4836706cc08d5309865e4ec20d9c1c90e6e0ca41868f6b03661404053910f0b1e4d0498493a715754d0631984e5268107be186834083670724186832900f24c245198acf15762c8c17f8731064606cc99e834115fa0b0c15b9231163e2b7c3c982370d8e1efc3e281b583de0a220d9cabb16460c8c3988079159e0bfc46b88d3163a50cc16182b7163e2b7c06b8237232a1b1c43a8877285a1e543b487c10d221a6408381b3036a0a24145808f01c20552984c1c9061a50dc99e8079060650fc10a8a41166e4c2415b879701ae2d1c3dd82372785514e346939ea87f50cc0e447858f761e12a1bc21504562e12a19c30d26f94eb69d68b4706422e2aa10cc1d01ae08dca09c1fd020d504611b830d01ae041c3cb93e58f764f0a9e8c30d27970ca415b8340a7874e7c3468256a73f13943a653738bbe4c5e27291a8a37f46fc88f52518d1a4f1a8dfc2ed24a545de9e887968393072408d45bf885a10ac125408383fe020a0e4c1c90b7e4e7c8bb8c21237e01e45ef823705fe2c8406b81070f261e5c3dd825327962e249208cc10e62173e19085cea37f2c841158cb8a2ef0adc9cf807917be035c71d88331d0144e612985cf838e1f122dfc1c90b7e45dc2e792750f2e1eec04893e500f244e410a8b87166e1a5c06b91bea2ef16fc0e493e5227245da8ddc035237544e61949138a2ef07242df85cf24fa4f9419491770b8a0d041709369042a2e2c5bd84f324ea1e4c7a09209274a177c34694210cd945de0e485bf0b9e085498b45cfa7ca173c03c8acf163e45d6a1b922ea13f058484f912b2369173e19485cf157644e61a082e105c6494c895c111223d173e93e8b2300f22b3c17f84db06520c8c2e785c506820b8491793690f261e745898f4110de44ac346926aa25713cc3a285df0cda185c3ae86c109461ca22e7cb23064601e48ba8ace8b7f07249f285bf0b9e45dc56f8abb063e0ca49288079159e08dc91787931e821efc895910f23721b0489c8b12a4a301e45678adf046e0bfc2e2922f01ae1e5c3dd825704a61a3409790270e4945de92885cf8b7e01e4a0885bf0b9e08545a345cf846e173c2df93e528264c5c2e293728b9f16fc2e74a9d860a1cbc0fe92748b7f4f942df8adf153a49428bad22f0f263d048ba4a9d80f22b3c11b82ff065248bc06b87930f2e3d043df878d0f76095c129868d025e2a7489591b91626039c9e18100a2572c8c1909174953b49042e28b230e4a069419086c122ed16fe54e85bf00f249d43cc87f5287e2f1c97a8bbb2412177c7f545bf953a4f94194912b0a0249047f38763014e1b7431e822b183a08dc9b985bf045627b280fc3210da6407c89d54218e4a506e30b86c10ea944ae54e93e5225649d43bf83050e5e08ac60e8cbb046e0c84a0d9415838e0b72895d2750f2e1eec3c98f4101221714a0a8c23181a035c9b984f505aa46fc346912b0e4946fe18291bf274150562e2823726e749d43cb87bb0f1a0c1406b941b04ae04bc34681ad0e5601ac9b953e580f24f94a0893e505860adc92885cf842a173a9f2c2c3056e2a74928c07915be2b3c58f82ff245e035c11b869728092a7654e9241287e49d43ce886f09b61f641158cb6953b01e454e8be117ba2e7c93a94210f2545ce6118cbf1fbb08dc34b8aef81ae095a54ed2750f3a21bc3c983050e5e3d8c60f93e5046e50ca0e4caef153a2a8426d8a3323821e74437879300f2294c7ee8a61282a08dca0d81c9154649049f041c994a6298411b8a330e5e0bfc26d83210f8a07243a14fdd80f2294c26d91c10f3a21bc15c9172953b3f745508a33153a136c51991c10f3a21bc03c8a5322e628cc93a87990fea2a2497a8a7d0122229445185c31fd6177c92893a10d1a1c9297ed2fd10d5514619293b1204a2f4430b8814a89f078ca26c03b2897158c0a65449848e1a8c80b54479bce32dc65180d7229e1234891544589b6503c65b544380e2510606b9130a87f01e4567926917b550f62b181e4a877035c08352f788364bdaa1cc0cf098e3fbaa1bc79d10de3d8a2e7cb870d2e173a7ccc3251f3150d626d8b87281f4ffc7b14fdd9fba046a8b9cf63153d3f767ee8aa1281e0b8c17982df0616)) (q (ReplayFast.packedGroup 6 0x3f767ee8f899f12453aa3ad471035e45d4a39c2ff170e307c8a7831f046e07f2a38c4db03c251be178812f046a518e17f80d7283350648a7545b89c60bc40f183d70b7e13327eec2ff170e3f745a3542585fe0b54577534d9ed60bc40f188710d0e04ec2a34cb785fe30747ee8cb6a66b0c1ca1252b785fe3d8c99a9444a4cf00e406e47b581360782344c32b28ad06ce0d9811a83ef1a24218824a836707dc0d9805115460c2c19387b50e6e01e45f082ff03720bc411a80d724ce31dc26c809324621e643cb87f50f76094c097925d0bbe4d32933c2ff0c1a3d940f3868d0116516a3dac07917c2330418581b901ae2e14a318c2283ef06cc0fb87b500f2294c17f8051037251b495b80d724cd51b6189860d27ea3d92933c73706660c4c0dc82f1046a0bfc3cc87970fea1eec12b82530d1a04bc7b281e303c229f42ef808b09b2499aa35d3f50e951ed60fb8aa10f6a01e452984db05fe29bca34c31d28691ed60fb8aa109b601e452981b31f32014418584db00f2294c17f81b901ae453c3cb879d0f7621bc90585df03c604bc3da8a61046e094a3dac2b90f69514612382a6a87705841968f7ea7e70c749f953e581262eea9e1d19117bd4cc68a480bf0182373a985ce65229b02e470651499c8602f470641f783ee046a747ce0d1d1e03dc75b42498e7609241784c5f8a76150432048718a860084125469d8032002c04f41f7836601441858327037201e40fb873705e208d49e18b8528021a745cf8bbb17b613640498415203e2f4427f88710fe2139421484cd07560f2c2ef8f6924ba02048a448719e82453234ec051036607dc185832703721cdc1788b85278608d4a2b82ff0d3a4cc4a1d930b0d8e022c19080d7229e0784253812f0eb221c4129469d80a206cc0fb830b064e06e439b82f128022e149e1823528ae1a723abc60504a91a763cb87bb0f321fd43c98f4106160bfc34e902b27ca317c04980d70eae094ca0fc5df025e49729f2c32109ea505c3ac86c7196d1d5e1908c5f1922136436383cb095e1d6234ec7970f761e643fa82ff1802024c06b8253025e49742ef93e484ab13947ca41f786160c9c03c869d03ee2f7c5dd8307283e384c7a0879d10de482c2ef8f6924ba515c09c8bc717ba40648a29451173d07de34e830b037207243c994691e821d5c12a8321046e07dc27a87590d8e519c65e47578eae13d40fb41c985fe48c40e48c748d3b01e434e8bdf28d651a45ee546b8616507c7a08bc709ea45143ab8b9ea29b505c5e3469d86161a74a0d808b1ed2181ca35946d28d24f2c12a832128360bfc30e80b701ae4532a36c2ff039232e2a35c2ff01ae3d2c649541b85fe50ea34ec2ff06160c9c3c987971e821eec34e94570c0e497409781f709ea1d5c12a9375846e035c1294757864e058415b909f28363dfa0fbc1f719251a7617f830b28d24f2c12a832106160c9c1a093cb0f3a21bc3c98f41038a1a742ef920b26ea3e5a34ec4e306420c2c7be832703723da492e809b024e063c7bf82050c2e045408892a91ef6083c241842d23ce19042c884850d3a1d5a12ac255183d51a61859458a8cf035c0da54658b92128c8485463846e06d2a30c2f511a5453627a810b020e12ac05f914ca8bf1b1438652519e961f5c0689250a86b4a4c8a7542d824e04a40d2542983ce06f432541b38366046a86dc32905920d020d9c1b321b62a8402894011c5d509e185937ca8430ae41a051f989ca47e286dc1b315462904028830b2842298403c8a53046e136c398832305fe436c02854218366503e26d807914a61ed415c8f99a81e2a7a3dacf9900a106ce02881b30f6a01e4a008b3704422f6a9e9c3ad08120ff23dac051191e06cc0e282ff27a61ed46118c9518ee08dc06b923109b2024c1d684090f321e5c3fa87bb078e1e8c12947b58f6a500630293168f6b191c81584210f6a3c929e9c05127870c2c91953ad8272026c0f24c8f80a22e1618593ca8f6b1ed45c2861d16e11ed630f8c8e83670144185832900f206cc5ef8be10f6a2e7ca2b8bdd178e01e418384db228a21d43ca8f43246246447a587d70e862eec8cac08b01a21a342ef917386be3efa3dac07903662cdc5f08bdf124a24a402887b5178d452609c809e8f6b0c2c15b8323060e136c19480af0c5e454443a88790f2a3d0c3da91910e86022c2ef81e703ca06bc17681bb027207ec07793d2a1b7035ca13501f81ce407a0fbc4db281e32420e4c0d71e9506d617f84db285106ce028830b27964eb4194834105860bfc0e481b3036a095486d823703ee1e4c3db886324623d8c63a860701ae041c8a48252836b32f45c38c9109b6453c3c98f4122a106ce0e4873105fe4eb403c91730366095486d887510ee08dc36387690f8206d28b9cb87044232da0e4c0d7039107de39886c703ed436ea1a8b8884ab45d461041c985fe33048b98f891e9506ce17f93ad03665114a1a84db0d2e1f64a008869232a1eec8b941b399822e2461093271971014612a81c90366014408d88d511b20c34053910f0c7e18f42728fd680a3014408d48d3863a0cea028c07904aa2b3c0e481b314664f4456f830d164608dc19382ff11ae234ca2c8b1f0d8e2c2427a93c3163a4cf486d8afd28760eb42048050a78713d4363832105fe0a2443a942d0f2a1a348a784cf0e994bee20783f8a3e7) (q (ReplayFast.packedGroup 6 0x128c1d35471863a3f42828c30715e910f621690508487090c21e52578606495aa35c60525a5519e66b818d1ac1516e1a985430a721be423d545185f20432a23c12b03c551162b4861499f333e4a12c0bd19b5311e36386d3188d50860498c38a83f372405f8dfc912722141138892a47b13bc91e4df7950a2a048e78a5c93f327e46fb81851be937de4fc8dfe9be3507c6fb817d1be1507e0c481831d894f9609393e4a837089c10e88b4a0a30904828540f8a66150430a51198ad2446221ec6a9202d10d621e8434a5730c3c95c54038f2a04329fccc3524762bca9f2c12903454a7619886eb28a10996132929ca1571ce411f90aaa7c30bb4171827ea6af158c2af901b03ca078c01c9356a787140c08d5391842a2d52514ca2927214e9e26984d1186d4b8e7b592e305e14e469c88219042a28b29c8cab3044a28f288bc185222d457618f915c9453089c10e822d14514e3e2478710a5670044959536b8a8614e437e53678d464fe29acc4e5274d48ce9198116a69b13947f2874ca4170c1c3ca8f432322482c738c08b1ce14c163c987b726094d0626c914ea60b0bfc06b914f04ae133c346874c85230bc41488204a5ff05a40d552ef8c8a3f7a7c1c55d1f054b362b686bea56f0adc15e824aa55f15a40a752339bce0bc28f4c33724fa46e407a514180f632e26f3c2a11bcd408e01890189f5f00249a04e2f9eae4abc26646ab8c121aac3a54de7819a32e6343824a93ef13d405789f6989b13942254c1da2821c42028c07900a22f6c7d7823114a501460288faf1899014660e823100a130767d78de7204630743878c710e6e0c2c03c82ff01ae48c426c87970f1a041407f848701be38bc0dc832723d20d04a2382c905e213fc214829308fd307665c94451972408c185923303723fec60e823728cd48ce7d78e2ea44b1bd424051e9a0460c2c8fc502b89fe4122811cfaf27c1401e1868ffb864a50827eec30d23f13ebe0bd80509f33091439a4f7785f61d0a6f2c6d91bc93d2e21784cc9cab1b6437191849bcb1b8c8f84c8f8b2a3fea4fbc62f27a5248e180874490e314ac2b493ba8f6b14dc82747358576494a387c31324651a469ae91e9051912d609c87b485b30c4c178428585760a9a11ec13b03c908ee271835f07d907262dd9390836b1f1409782d8836707842e881578ad2183a0aac0850771032619b87391ed605547ca407b8032004c05a4051823606cc0288079061601ec0dc80c92466055c5298a8914fa0bfc26c809324621e643fa928d0bbe51aa0abc1b906560c2c39c8b851ed608ec17840c980a201ec0dc81b306560c2c39c807905e2055c550940f21b629845298501065646e47f38a930496039c06b80c9019a39ca0abc32b06161ce40dc850100f21a245c28de503720bc403c81b517be2f6c99a8bbb0b7e3df47a594770136401c0ab41b583720bc411a807905fe06d40e4902b0f321e5c3ce87f50f7621bc95b8c9318ea035c1d684d90126094ca0f83ca836b06d4a0d808b28e251e20dac2ff05e208d43cb87bb01ae06d41299479025e516a11dc87103724cfc053910f0c7a1a1c2a3824b1efa04ec00c800b013e078203dc07b03660144272830b06561ce47b591a902ab17e4962407b80f62a8426d872f00f2294c17f8a4103660cac028830b0e7208ec530831f047a2a7c34b8f6310c621a443687bb0efe4bbc0aa423d846e0cac8dc910f15261b048a780e7271d08ee0d9807b1542136c03c8a5324fa3e6203dc1b300a2323c03d415789c613341ea845282ab0c7c11b87c5035e3dda03dc30b0d12071403c8501104a01ec5ef89f713f62e2465e8c2105fe088406b831f046e32e47ef936b1bca443c30b8c93035e1b04a3e947b04ae04bc348869926ce0554045809303ca3e5c63a4155846e0c7c06b82ff28361e4c3cb87b310a21efc3e2878d03f60a2c25a84b10e6a04140ab840110561fa4407407b86162094280868900f21cbc18384db0e1e248c4938b3717ba2e7c110831f17b64e8c7ef8de50c2e2f1c0d780af050a39549f28bbb27860eb420487930f3201ec3d987c50f0e1fd40fd823d0476030c946806f0bc617ac0aa4e558c0e07940ce8fe8850b02bc0d7831f060e1cbc03c808b03aa4f0c3c987990f2e1ecc3e287870f1a07ec142936726b2030c08180d108124c145dd470f89b60c2c3448fdd06161a2419587390e1e3952738c5df03c9395626d872f28e932de06b82588e1f0884185832b0e723dac41285010d1201e4045941b0f2e1eec65b8fdf0c6e443c319870f1bca06ec0ea809f2422003c0058007034e4bfc2dd922501e937962808fdf0c66443c31b830b06561ce47b582f1269a21c43008fae8e1f0c2c34482210116506c3cb87bb196e443c36085011fbe18cc31b877b0f264e8c26d83070e5e0cac39c8f6b104a01e404d80990c0e4d340d781d528e61a5ca1287c5046e4b3406b94030e1e138ca40470f9caa04448118e71034e379407d870ea9030a042b591daa807037481f9402a60b138c246930517a13d2e5ef830703ce0bc42ef860b28ee482c436877f09c616fc7a583d328ff034422952f1891a4bc2a3ec2ff0f6e1ef43e2877f095a453aa3dc0d705fe518c12984ad0f0951e6610823703ce0784178860b025e04e4a3184cf28ee16fc1e9900708a551de34186be9f5f140488786871f5d) (ReplayFast.packedGroup 6 0x5ec05e94c907be42246808ce912c90f7ea62817b0996131425f84c90b4615343308d9d07be48fa2a6c703293e0daca628d6b033a05ec39c82b3026e33a437d854d0e0a166c92d8f3120ca365a330c38d0cc2496c2a68d0112cb0f7c6da46619b220f7c67b45a3a98a05ec81e85210a9a19846d0838d1b29160615684491a1e369a1bdc15d0c9220d43d487dd298a15ec6b5817b0e761cdc1bd85a319da0d542c0826d259a11243818d0f1f962592687c0fd1a551606a4f856f069a1cf426584c5097e049c687854d0b0236246d08661191e14843848dbe8b47168c676cd7f0e3f153c83045a388061cec39b85a30b0209b496687030e3e14822d1c57b0e761cdc676826d259a1c0c38f85a299db15ec1bc8d89244e360a1bdc15d0c9220d4a62857b1ad605ec09382ad19da0d342b7949f06f60e34687437b8a9a0dec6c44d0fa1de1cf426584c5097e36046ca8c8f0b22365c6c987050cae168a676cd6b055a05743d487dd298a1e9c8308d7e8e3f1934a5e922b1b1916062a68d9506f23622156c73b0e6e09b438f92cc82bb53146b5817b02ba0ab46bf8027101d0ab6a62815d19da344c024817b298a057405e88350b020ab41f781ed1aee343c67a807d1a32410c696805f297241a46b64d199aee1cf439c94b31af5344ea62815d19da20dc3ee87a720c133b63d3817b0af6169411083ee901f153c39d873704da4b34381908b1f0e169a0aec04902f61604407815d0182364a0aec80f298a527c0bd8d6b0e761cdc2c780bd1a320574a64922919d2344c1ef8cf719da3402689c73b0e6e36446da8ced8cc2444c9664ce98ade1cf439b826d026e36d468083e10c290576a62817b1ad615ec024815d055a203ca4f858f1a260fbc0f68d19208602f439c88350fce05bc36486d30c8e33a41608137057a2cb41098c5899d335ac0ce8ced022234d46744ced99da34d61ef86749a3303046cb4d13a93e16440608d8099f309b4966480f82f601242c094c5055a527c2bd92c7106a02f468c85910b1e203c6888d8b208621860888d2e901f527c0bd94c50af60ab40248581258e20d405e8d190b1e1f9ca5a880f071a0ab46d18cf91a26410c03e90f31a61203e2bd880f10c252ec69c4d198fce346467f838d06f201f46cf8d8720d2203c02f8d34a58f05ec0248581293e15bc1a694c51ad60674a5a873d09961cec26284bf0e6e049ca6494c70b1e323c6d98d87071a0f646cf861521124b1c6dc87152599531ea4f94cb0b22531aa65d49f06f2166aa64c65d05f9531ea4f83ef03da1ce42cd86470c9a199417e8db6a98b35ac0ce8db090931cec39c86f70df2115c1418848a9871b146e14849909205baa1bc73d0e760d3ca1b54c18e7a132c26284bf1af635b41a78c8ea97f0f0c1ad522b8e7a1ce491549659b0635c46cf8591293d256630e8dbc929f25944a786c512b135a63848d68a97b195c6de54b98e7a1ce4a5c54bb82223472a5cc5910c9552de3848d5ea96b066c6b554b38b1e192aa4fc73d0e76049c1a6856f0a8d4e4e39e87391a8e35642bd908110a63594326922a8f5f36cc8408d748f4f153c2a68d788b0b16140be87af0f4e48828c3c18500aa056a099c1cd0265446e3ce8e12a1af0afc9c5500d8b0e164c0d345a78af6169a389c713206916a627185a908a5056e2bd815a9e9b0c74269949e9e03187c7e84eed8c0e19c276ec3050bce3e82731c30b1ee520fe18884e1230d201e19587628fc3009c2aa908a8fbf0644839471784da4e4a32fc30f1e9a4c6c32245278506415a09ac719026a149c1ca8e028a4f04d438c838f01823be209ac7190e2e3bf409a8e030172398c07d81111d5911b6403846c8a4b03f4740416f8b0a403209ac719026a38ec1cd80bf1df104d638c839b1df21c4c77680310a4a3c042e48f070a4e3b34017904b0fca1ddc2ac87df02de197c09a416f9e0e149c766802f20961f6c2c4813121ae3b743f08f050f5a05ba3f0c5d10cc6404c0b747df8f46197e0be90d71db9149e0cf92148a4b1c641cd8ef90e263c1c77685590e06197c1de83570fbe1f8441e884d107e17bc293869f049a1494766819f2895149638987190e2e3bf47838eed0ab20e6c77c83bd06ae1f7c41e865f107e17bc29287db0fce1e8c0bd817d1dba0a8c756880f02dd20fe0e281cd22363b32411c3c3005620fc41154b18f2a217243ec87d230552be26e844aa95b131c25e844aa957137422594a98982147aa53c4e308955296186874a9e8b13742498f44a4cb0c3c09b9264a947136c2838f8d0fad3e7e8f6860f0e7a3e7aa50c237203d527e17d924b25074a0c413549d90b24d52a4dc48f0a1d4cf6186933ca9330ce49e1549785fe042a902c3232479427e15b909e9cd7136473541638666058a82ac18520a9414617c90508d570c4c3555151864645428f1c55f2409455e17f91e2a1c315ec8704707a7e2455a36ac7070da93e862698fa0a92b0d9421e8022a91b0be4a4654938dce11ea8b7c4ef22de142aa48c48f09162c5a828c30320a14276094909ca91f48ec56c548da5260432a45cf75102d52267098b2e9b9702e405b80bb1b95371606080bf1b89521e0088007013952162cc8546a9070a8c23d5481898e12f4227516fa2de206aa3cc21515ed51de2779182a8eb08741138ac2a88f049ca235307861e078c98381e6a8e7))))) (q (q (q (ReplayFast.packedGroup 6 0x33cc1fb876f08a5011e6bf815d242a15a441c8359008e0efc0c6818519e6332c67883f70ede00d42cb86611a020534681824d20f9011e6bf815d242a000c41c854f06d60e8c361835b0fba011a41cc0bf19f51b0e2b4815d242a00b40158ceb07ee33ca023c3f10afe05743f4836f008e434234dc00319d235fc293866a8cb30efc4cb452787e21cf439d81270ac619642a38997077a0efc29346598ac60fc439e87370b1a16bc30785e10b470bbc17582070b4517861de865118c1168e6a7865903e62dca1cec05721a10d666bf800319d20d1c0ae873d0e761cdc39c812706b200b41ce85550b46158c41583bd1506226c44b8a8506b6151c3ed85730b66161c2c485af150229fc32885e11b761b0c3b545a386b2034425f84c90b4615b422945a3873a15541ac802d000633a41a3815d0e7a1cec39b8739024e168c34d8d8f077a2a0c44d8897150a0d6c53f85e10a8e1f6c32885730c9236ac3b590090b1e35346d786cd20ad1a6e2d1839d000633a40ae882b077a196c53f45a3873a177c0018674873b000c6cc835901a20e749cd45279b6e057438f439d86b203440018ce902ba12fc26484530ada0e7424a85270b46128c54045a382ba1254293869b080a168a34dc4a3093e2a7a2d1c4a31519149e381815d0e72149c2d1869b093e2a4c2028a868d371ce4362849f1546101454845a3950a1b1453d452782ba149c90a85a3017e340a2d1c73b0e723f8c2d186f71a9a163c3d68daa8a4f1ce46d48fe31e610e7639e87370af221cc326860f1b6d0d660018ce902ba12fc39c84c91a56440c225882b073a00ac1df889b150a0d642518495093e1f6c3ee8a8114f629f432488370d8a1a6c41c85270af2211c2058a7890731cf439d8737024e158c2a385890b5e183c798469b909220e4293c7391b5e168c37d85271a990e76415815d1a56440c26484bf0896000c674839d0d36210c1de83570fba20dc6d888498af2196c429484382ba440c1ce869b1ad60fdc2b48da924b620dc41a87dd0fce422c1ab80010812217a34dc54f0ab236b21cec839073a057434d92150182337a41cc56302ba1cf439d8739024e0ef444d8a85094612542a38a8114f61624a61482b800636623d3c02b297d1c7e90a8d068d370304665466182ba0ef41df8d27242a33aa17ec5c3257d000e001848702ba344c17e4631831a337a17ec003090e12fc264844a809700d40ae8076800735ac001804b1b850a3e25f84c928fd017e39d87390b2e0a6c37c404b9b4e0ab425f84c908a61c6c694815d07ee09ac29582c905360e640258cdd1a9a060c424404b99ce355c0c38848800734a41b58d6b0006017c1d240039ad6000c32685831a520d1c0ae82ad073235fc0258cdd19c6153c38285a1106e20d43ee87e71fe2014c6678cd105fa0fda025c0031afe34a46d885830a9e0a3c326804b0b410bf62a7815d0a5615a4882812119c636d46a990611f0e0bf2090c54f0cf21c142d088370fba212c38f908b06ae1a6c3308cde80bf12fc264876f0895013e68b8d75009e153c41c4003800634a439e87391b6236f46bf854f00be36dc32e86470c8207b42c991871aad012e090804a80bf153c0ae873d0e6e1ce490a85690c1e341c1dd802b06b61f6c32480b71a3e21143238d5703da445a001c05f0cae000c295805f1b4e04842c18d2902ba012c3d385a1106e35ac3ee83f71b8235fc7f88d2a87ef00fc87d405f9a5236c2001c8810006017c090c2ad1ad5017e0ae81270e761cf42a3800f029a40446948db100be0e64673405f9a52012c0ae805f0cae22a45058187056a1f8c6ab405f82ba34a403594670cae22a2001cd290ad2000c6db864f1b61000e694856d009615a42a48583000636a42d088350fce014c1fb8d330222345a001cd29110215b402585490b060d1c0ae85cd000635cc6bc85a10cf220dc41a882b0fce048445380531a920e64696910528cd000e694856d0006012e6d887051b81000e2b68549110234a40ae8db10b9a160c1a387390b4220d43f3884300a60fdc001876b0cf234dc68d805f00961b2c3188aa9073207b46718175030e354a025c04b0732338a001c5830b4220dc3ee8003140a3fdc25283bb084122062c186c11a520dac1a3815d098a13246cd8d7108f6153c44085690ada36746d0864f0b9a19e438285a1106e20d441587e7024228140298d4b0e4e441469848818a9e057439e84cb0e76131425f87370e72132409385471102367490a860f247e0eec015865706b628544ed87dd0d8a4302440c64f0b9a220450a89db0d8a1b2c7f04d29872e346625f84c908960574689d1032735343e6dc91031a5133e669391031b6933b60c18d5699d3057426584bf07ce48541f243df8e061c146ac83df1af125966d887eb824e158ca1b47ab8e7a1cec1a794848f531cf439b93ef0c1e077c1dd8ccb00563fda330c5e3000620aa0aec15d031e35aa2d1c73b0e72165c37b415d82ba355a2c0c5811a960ab46a9837b1aaa1534914437b8e761ce438d837a8b030d3c39e84cb098a12fc09385811aaa323c2b4856d1a9e354c32e90590e16430a2c0c54f23fa153641b87dd0e3d11be39d8739275d0f7e39d873719f10576a5a815d19cd0dee2ca846f0ded05be3858ff282bb53140ae87a90fba33b46b594c502ba1eac324883506f616043f5816f08ae) (ReplayFast.packedGroup 6 0x17e2a885a480b74eac4324049860a179c2698742800715543d340018006017c6ae804902ba0004a0e856f097e132402d40698dc611ea02fc06902ba0004a0e805f04da440c691812107220002090c0fd19ad01a60248da680bf057400080491ad615bc1fb84bf0992113a024c0031b320e3400040038002017c1c980690002527c00180490b2e0484000949f0092165c2c785950006351c6ad87ad1ac9012600180690b3a0004a4f815d283a13142648fc50092055c0ad8a97055b0dcc23d415ba96e35a46d1415780920574000941d00d216740018fc5293e13142648d5f1ad204842cc847b19120d7c2048c6a809f0c1c7b0920c8093000c0348001293e056c156804902b6000c03480010ade049c0ab40499b4e0124027415782ae1eac09042ad8b2604820adc0690006369c6b4815d000250742ce8fc50806131425f835f1502147c5468405153d000e02f80010ade057425f84c900050126024805e809f185c034859d00be013c000949f02ba50742cd815b055a48541ac8d8b0e12117c69781110c2e0bbc175820b1a224aac0fa82991f8a2dd21acc45d08b634e468180b729750ab66c2845b1e610a3e15a8fc482b70fc41fa8d8b1a22117c43041579b0e36ec22d8d9e824306146a3406980be00040ae856f097e13241c9806900071dbc001406980be00041ca8d6080bf03040ae804f19be485405f8cca80b709b4001404f8182339c0ae800121aa177c17782e503ce131417585272621012e2098c7880070fdc22740018006030400040038006012c3f58d8c80970d64000840319d20574093804b009e01a466f8cd9242a15a40ab805f19961eac326857500b63352034c3891a31017e1a78001080633a40ae873d0e76049c90a856902ae1eac2a3864d0ae6164467f8d5100b70614423404f897e132466e83891ac2016c225404b82ba012c01a90ae8097012c2ef834f0002100c674815d0e7a1cec0938cdd19c233642a5865b0b220ef42a3856d19c6013c02f90a3216220da02fccdd0af615dc66a8ce500d2418ca33867514fd013e382870b19ca336c1bd8cd6809700040248cd9077a0d1466e85750ca2185c2ef840319d2057417782eb06b619bc5b38a7f0096081ca33806320c6016c672812119c5012e53f861705de0bac10590f116ce07d42f0404980ba012a000c35912ca35fc6cc800100060a3c6c6400186b200046cc804f0a960ab46de873d0e721644325864103da193402f818d0b0201240ad42ad9b320e041a78d99009e1cf439d812706ba15cc2a3856d0cba0e743ee82ac873b16740359467106e14846af870b1acd0d762ce806b28ce013c2a582ad0fba20dc32e85a4855b41640ae8d591ace426c8818d2280b70574881805a800336641ac83851b320d642ba804f0c9e152c0008cd9031a169441a8649055a352402f8d58855b07cc1f7405f82ba1314264859908aa01a4842829b1f460e0423f40019b320d642ba804f0c9e152c2ef815d104635ac1ae8ccb0e2e338c00087dd106e42042d082ad0e061c1402f8ce480030d142ba815d209604840008ce51062204466a435d831a420441b87dd0fc10d6e0f681f321e233521acc0031b19013e0018d8d02ba1fac0278da9242a33ec05e838519b9013e1a7873d0e76049c02785910a8e15a46db416fa0963e1c0b7404f824e013c15687ab0ad20e1431842ad830a06341c28cd4809f0d64156815d009e36cc90a911919fe02f4670404fa10220dc3ee804f06ba009c1c28cde809f05748d0804f004a486a1acc003024e35d46bb85690f5653046a483df105e01241c28cd8855b0d3c0ae873d0996131425f8127055a1ebc84092150ad233fc3d58c8f005635449c98dbb101e48a46dc42ad906e1f740ae82ad1b66485467f802b2136412c68742ad906e1f742a785750cae0ab41c0838506b215a40ab87a90776009c1ad435982ba367466f909b1f8233e2156c8370fba153c1a7873b024e0ab42ca9185070a418466f42ad906a1924156834f02ba0bbc39d82e5098a0bac264812721e2166422a80690f5646140a18fa303ce1c1c1c080ed08fd0ab66ab81f307de0a3e1c28ce680b70ab49cd404f8e7a1cdca22404780b601da001c82b06b2000c674815d0e7a1cec0938047009e158c2c390110a8e003c872828f05de0b940f380bb1a3e2114676907319cd0a3e39e87370cc6183a027cd7f02ba0a3c1de83bf009e36a490a8cfa809f35fc14783bf02ba1c7c0238d7f051e168c2bc83bd073a19341ac86310cc206141f98d631a9e013c84b876f1e621c146da439d800633a40ab86c31b510a3e023800306d60574147869b073a0e8a361c5a30d371cf417782eb0e7219043238593040919862bc815d1a2e17842c9818d199a343484b876f220a347468d8d090e0a429402945a386b2057442285a3031a0e7466a45a3830a0d62147c0030cea000c6748569008e0d640ae85a31aae060c6ab8359030a33741ac815d030a35843b783f7051e34922f0cd15030a342a2d1c73b108a48044cb83f31a3d011e0238dbc8a4f015c0254047800635fc67483f10a4e011c2f081571b521954630800319d235fc1b5852707e2011c2f0815707460efc67e85a300b61f7a0abc73d0e6e055a023c00319d235fc1b5852707e2057439e873b097e1cdc26481270d3648542b48615008e46144cb83a3077e)) (q (ReplayFast.packedGroup 6 0x41aa429c31104f5212e1a683530d7621262728452908f3d7c08543c39e220f0c7214843847e0ac413d483985f64d72092c359135e14fc298800f069a0074052861511ce025c91d8e3f1c9a1e541de8124906b170c33a482f858204dc13e46499f1e143a1a1c40d1399014e0298f5682bf0c7491e4053a78a128c0008d45023e0d346bf8559069e363439c853f0a720d0c01080170a8635ac24a90cf0dee1f6c7de8dc30c921f9c2c1867900a6203469d80f505320a0c6ab805502be403c0f686270c9636f2415c35106a637042664811a7a621443c9480f881a270a3f5c4130a191f8606f80f7022e02a4061437b9f9e141a1adc35b06f51ebe1a8834d236d1eae17f946887bf138439b83de86f70dec3d5837b09c242b23d6c4e10cc313e428f437b86f6198427c90868cc31ce4330437b8fbe0dec3d6853f0a7219041ac89af139a289c2038fd886f71ebc1bd8a0e8f5f1eb429f85390c821ebc1bd8a268f5f0dec4e6840f1fb11eb629f85310f5a106430747ad8cc210643d7899713861eb44e647af8a7e14e432087af0fbf0d6450747af92b2289c4d987ad8bca36da3d5c7370cc11ea63d489a50bda237a3d4c5e50bce23223d3c18b02fa3b8a3b4c3271ff9155e1ac89fc8267155c099471f89c213dc28f4585839a161238bc1d107862322383c4fd09991a6e356869a8d870c249d1469b869a0d4c626466186a20d4c28a4631869e0d4ca4945a5882e283a2d0c4df23ad16662e68f908a2b146c28a84cc87eb0fd442e4581847e0c3c8c04577a91648ea2b7c30b0d11145e32d8e12824b20742874123824604943b443f78612435a1f9c51d0a2614646cc8f5687bf13ec7ab435b869e005c007834d083e0e841cf85c700ed0d661ac849f07bd0d6600180058a0a00141f984a322ea15ba002c0030a0a09340108017001e0d3400e84e3000a2674709879d10de1f5c3468598800b0d6c0078021003a005c00184e3133a145c43a84bf06b2280c00284a30ade125489b89d512a24dfc1fb88fe86b3000c1ac84a30ade45d4282454b8612148611f82b122bd0fde26d853f0a7214c42a1852110da1dfc91d914f07ed148629f85390a62150c40b87d907ef4b9c100892886b3000c1f984b906b227542bb852087e70d341a983f686b30fcc002800306b226fa1f9c34d06a63e9c1f7863086b3136c397834f0042005c007801d133a027c7098093075a1e4c7248e4108b21f2a002c00309d20fcc1ef83590a96280c0028577869e0d4c903454b89ea26fa1f9c003092a127c002435980060f7c29040058b422752001c35909b600141f98003069a20743ca8f4310ba46443eb920d01a2022c1c0c68d07010fce1ad83f3103a145e3ca8f4323220f0c90643f386b2136c002c50f0a1a13b4002848f138d0efe2bb89ea805b123c505400589d2152a001c35909b6000c1df850d09d20fca001c35b069a207440f87951e861e3442e9191241a00b400185170fb6121c24a899b10ba034c8c8887f06860234002806d01ca040a1f9c34f06a6143c286848709d613bc4cd920713650e26257850c86b70e241ac835b060e136c0108017001e0d3400e83f30b4a160440e8661137e26741d692310cb7024c89945a586a6169432d87d710da1dfc42e80d1019d19862a5850c8cb71694346863189c64f122d2c4a307110fce25c8389069a0d4c25183f32789152e1a7835309d613b427789bb0a9627422c0c4a30a2d152e24e920687130d641c4854a877f526c4d4438986b20d6c1c484db069a35fc2c08f5709d214341df881c8b030d341ac835b0712160424383990a1e381440e8795017a46422c0c58109c6003c1a6801d013e26a40498e3e8b030d3478a835906b6123c1c4435b8a96146c1ad454b869a3c421c4c3890a4327d426d873f0a62150c1a6850500f21f6435f886d08a21dfc068885c87130d6439f85310a860e244fa850500f21a5c35f8021001e0d3406b80dd1d050e261a683891e210dee20c852086b316041ac854b09461694201837a8b4b0d642a5856f060e127c2d2886d0efe48c22d2c4db0fb214122d0c4f1137d15be24f89f48a970d6424384db0b42152c40e856e8b430d6426d85a5103a16822d2c4030b4917860e788c88b4b3d0c906834d0f2a464404585df07d2168e20689968b43121c2b7c4950add160624f835886f72684271837a8adf15bc285435986b20d3439f85310042003c2a1858107be01e435f859981ba11422c0c403069a0d3c1cf83a1002e003c2e480768a43137c1bd450580f224a21acc34d0a0a14841ac450588060d341a783a109d214142b791ef01be01ac1a681030a2e1e2a2bbd1ef069e03cca2d456f89da13ac4dd4563891e122c4ef454b860e1e547a183c123210d6626d850b08060d341a7839f06b214d42e18527891e149a29ac535132e10444e14535880a102c4d24527935210144e34521903a145e3ca8f43250221721fbc3f308950fd67ba920c87bf0d341a984dd07be0fce22683ef8d1a034498943df869a0d4ca5743bf869a0d4c3ca8f4310ba1f5c068868d08a50e7693f881c8713145c1ad43818bbe3efa1bdc351069a475c1f385df06bb022c95a435b869a35fc28a8f5686b30d441a6835309c6112c9d983e70d1a177c04593a0852b106c95f415d80624b420adc2952129055e2e885d50415048629585350c25) (q (ReplayFast.packedGroup 6 0xc1a185570cca1354333840300b6185c0a7863109de3f4428682cf0642207493f89488c63053c1848539002e003c194834112ca0af4a5288b300ee1f8c1369360829f0c2443240038686155c332805b0006053c4b2400380060d0c2ab84d5080613bc286881d0f2a18c44d4888924761d5c47146318c2e0d0c20186310aae199426a8fd109de143440e87950646003c00e8689013e3e2c92a885e8c63000c1a185570806016c30b88490c61053e4d98531001e00743ab80a5029e23b404b8e4d122707347164631935226243188a209093155c201834300b6123c287881d0f2a244c424875709aa453c42f49139326244c47fc4ef24a922de76c81851d8d21262ab84030686016c30b88ff28e22592318c4d128e1000e1a1884911fe155c201805b0c2e22dc243848b0042003c1a68353000603744b28fd113ca113419084b90c62257a45bc849080619241ac893890c30c847e848498aae19949ac46498c92455a34dc9d1127e13b445345a58aae016c29f85390c950d0e2ab88b70686155c02d861706a20d344b284ef0b4a13547e8850d059e20743ca810d011621822d2c41b0aad12b62a7802f031643b21a1c557080612b41ac83428aaf212400292a912321a6c95485a5090e2124002855709c6155c272812490934aa442485a4937713b428449a589da47223d4c7a9141e239c2f489ae9343003c1a8834d003a02741f6499d86b222ba34dc5a507e64aa429f85390c8a1a6c00e800f013e046c0dc83350e7214fc2988021001e150c18581e703c20bc430781ef256e4a9c0a6499ba53e0d02424c5190aad169ea01881c886f253c36386c913d505662d38fff02b10426068808b021110d61a8834d06a610dc21a884892fb470c91d489b8606073c08645a58b4a1a6e44d92a8877f0d6c00284ef09d61a6c1df45a586b610842d2496586b2289a4acc00105de0b940f145a586b6001429c8531069e0d3495485a507420e7c2e581a1101e3be22d2d3c31fba016c19b8557099e4f0c93e85011fbe46e4010801723d2201c360811706b2257c4f285a50152185c275848b0a12039c40d93b71399254618488689253470c8a7453586a20d3420183e50a69246602d880f882e203a485c359121523de3fa882091b30c6c19d475786261d5a45bc70f239922a61898f94912b1014286405ba932016a444c3591435221e1ac89cc90ff0cdc8dc485f923248ec45d4689a2ae23c202dc68900b62254920821911ed016e2808531069e008400b800f069a00747ef9241221e02d4433879b23d221fc18593a310be016c1d2487f90fe221c10c88b690ff089410a88888d134f0c2988017001e0074344830b0612053c43f88a9016a171c887903910cd22a615b863b02c23d9a43fc6890612003c298830b029e0b8c195853910fe0b0c2e293bb236618ec08a820a90ff005c29c88d90c763eb434483090a620c2c007814f067e171c0d246898d124e8c9e588d90c760af44548017003a02d443f48ff89a613444d748d986563f7c3b084fd26d5232605793d290ff14c42a186bf069a21fc887886726d611c422848a989ca155a453c509114b3e3c8ab489b89c6155a439c4e308a521a615f834090c3138c1f345a38826168a3dec1310f6f08dca3146c385621b0a3d7c0d702011d162e182c88aaf1ce49ca4505862618143a544ad89ce1eba002c00512fa155c028853f0a7214c40078543003a087411388ff25ce06e438783130c0a027c0f341758b8647fa087c4072311001629f85390a62150c43988ff000a043c4f684ad058605d2256c5430a6214e429f810f13da001443988ff0a0a24a417f886113ea21fc45484ad056e254411b831f04ae1edc7a087bf264e4f5450189d509fa4bba256c5430a6214e429f89ed02eb086c452410f8a0a008400780dd095a00144398505125205d44a88237021d05d649488610a7214c400b800f056e0ae4452814d02ea27d445487451cfa05f473b47458a62150ca0086be82a718148d4410f800a21cc47f850512520bfc4308539002e043c12b8253115227d416182b9114a05d44a881530316170c73d410f800a21cc47f8505125214c400787bd0efe1d144fa82c3057205344a8810f063e06bca3e47458f7621a43de877f0a0a24a443088a90e8a21748a789fd099e46a23a2c4ad0a0a24a417f85df0c0a27f426d8744821f12b4185850512520bfc43081e303c2181404589fd09b6043a256c00510e623fc282892905fe21842988021001e23640a781b111360b0c15b80dd13ea254411b831f114e22a412b87b70f7a1f143bf84ad0396043a454c34d06a61a3434b884913f9229e69087858f0a094a44dc8d911fe08444524005800a50cc4fe487390e6280c920805090e70c9c439850510c20084007889b06820c2c46c933301220374711489b90c214e42988017001e0b0c15c887f00ee22940a687e3112f01c46ee817d1bb521ce2ab8731064e141449482ff0042150c39b830d10e622949e58951049608dc19082f128164c12439c30d0a0a24a443085310042003c00e817b029a21cc99e89a1110223640528131012e037471048818c0a497243fc021001e0372439c17b13ea1d4c29f85390a62150c4f685cb0b3e27c43208f2e8a0b0934282486181a2035c430892890cb0ac486548619096155a421c3091085217e0108017053a) (ReplayFast.packedGroup 6 0x4752052c119000a07bc0bb802b101e005c38184d512ca0294443848f0a12206c7a08289029e14c20f7c003014d014e19284be802f046400281ef002e000c360929906521c0c1a783530ac6008402980a509fe11ec39b843480430ac47e14017804e0c2c29c8021002e003c00e8fad279642722b1c119000a14c420b949b10363d042a188f1127e155e277917e8a87123c3244531823200140158a1511fe24c20f7c6c10e0600ac0138119000a000c29c8017064e40940dc805b2532203c0f787e30a6200b40888649097e24c20f7c0270372000c812832706160464002943b014a07bc39b82f08a63009c18585390a62005c00787e3022212fc0a681e303c240643068231133914fe20b851386463c020f7c021001e150c1258f5d2472183480c4175865607ba02dc3271efd00ae013830b00562464013830b26fa005c00780770a72009c185802b1ff613147d68119000a016c29882bf029a144c0ba85198e424d82289c017001e01dc4598891111a5284450849d02e91316013830b1ff6000c29c83270372516496b402b8232001402d80270006005c007802b098a22240528965091e13bc285881b1e82221c2069151121650ec03b8359115e192403889390562335c10044c58232135400243f189de1faa1dfc37b2269029644484d512ca123c8e7835912bd00ae3ab8027898a3f7408c8005004e13540158403077e0fc4286881d0f2a470405243f1823200140158403098a009c99e84d5077e142440e8795114e1d3c42f43bf800a13bc31840278232001426a83bf103a1e5440d8f41098a0fc48e080270a0223b48ab88bb09aa23348b4884b059e03440854027823200ac26280270842139c7ab43bf82320014262802b0806000c286850f09d2121c7ef83be898b0464002835911ce471c4e644bf856243d2256c2c3231510de9cc881c87e3470446f42fd9d96062c0be8eda85d7170c3944295891247220c6c30d28ad00ae015835126663fba0bbc4ef0d11029624788e2805714fc298802b0c2605dc98b853f0a62184c3d48f20805700ac00781770a62171c0a58ed1001e007405291f51c8505fe2aa882282ef04642d180048057000c33940278232001429f85310e6e009c015817702fe18540c6829505fa367214ac119000a00ac0bf8518831b14fc39b85310c2a14646c8417f80560fc20bbc4bf0e6e14fc298861123ae10da015c737005614fc2988611097e268408c84210057000c01580270e6e14fc29882950c2a19b2050c3230c5e02bc9c1402b85de0bac0018021002e003c00e839b014200ac2e3820b213a05da015c0a1073605dc01591e31ad500ae26284bf005505de0008003069e347c6738d451b1a36f46ab817f1059028625f87370a7e14c405086111b6e26843d440a18736009c26284bf023200141a7835106a6106c2e180a1022211f42b19425247d009e0bb83970a2605dc39b853f0a62009c20d8610804f144c1dd81770aae0eec0008003069a009c6bb8d3d1ae6193c0e6841b11bd009e0008003069e06340138d871a7e193c2ba84ac831b15540008dab1a82194c87c81cd0b31009e2bc855500021974256802721da06342bf40278002009c2bfc39919a5155e0008003069e0d346c28db31a8635d46d48657031615fc017855b21d9144e0bb8513000614fc39b85310c2a0e5c33640a1801e007405045138a7e1cdc29886150f5236da1f8c34d097e144a0bbc4bf069a0d440bb83f08a6b15e425645278ef21d0a1f8c003069e1cdc08c80050a7e14c4007834d003a185405085191b0a36cc6ba8d9119fa0fc432c4519801e007405080010e6e0d3428c840d1da235bc38b8cf68a3327344cb85ed119910de29f87370a62185425f85350f523642029c437129e288436989de8057014c41540038006001401584df0aae10742d08607069a144e1a88177a6660f9a015c17700560e721dec18902fa062c6fc402b82ee000c002835b0a7e14c4007801d0a32144c04f85270c2a3d5c049834d005633f41de8cf48a4f3d5c17282ef078700040f0439d86b226ba1a1cec3030637ba0bbc00307be0012092c31d291900ae1ad851d06b633dc28c85131ead000e30b884912861354a388617068621244a1800309aa25b42778fd10a1a0b3c1ce40038b4a250c1a780031e2e0d347888d99109213bc1a185570c9a185c007801d03da135404f8fd10a1a0b3c190881b103a3d047a187550a4e00ac186938b024a3c843318f1f0a9e461c1d181771dc10496721834d07861782015c34f1e2e160c1a68f11003a003c04f8e430056135429f85310c2a0494790848b0daa0f0c3a089ae8a4f0c9c2988021001e150c18581b9271607841788265256e053217ec48705fa149a4a1c3430b452466161937c90cb024c4d948498aae016c1a189b3109210144e848499092155c02d83431366134400186170a1a206c40e88510fe627441d683fd10ca19d42ef80b723a9219630b855700b60d0c4d989d1075a2124268850d103621441fe8003069a198c79083c3229a007490848498aae18c602d86888007155c02d863100061a2627689d08007155c02d83430c6226cc00184d50d1220743ca933913251a26201850c8c6313bc398800306861354201861728e23f44286896d0642206c40e89431e8221443aa8971075a0ff41fc87c70152118498489768007)))) (q (q (ReplayFast.packedGroup 6 0x73c489496d801a006c04e49659d8a0614769489789b64ffc90641cb9ed60c24006801f003602740e580dd112e25944b6888b01ae0cfc7114965839604a4093833f0345225e00f800d01ba04a4093822512e2225a0e5c00d002a01dc0e5833f2859072e0d089f50612049c4fe80bf1da2072c299800d003e15144e380dd12e21afc4b289771d1927f60d0800d003602742a085330b8e184471a49f5867e0e6ca1649f1825604b418582f093db1834189944693d70ca41868f6a93cb0b0c99749df8616003409581270036487ca2349db8252005400f812d259e03d24eac227046623724e8d20b285d09467a18795060209421ecc11907b1271e2e4942c91ef107c96143d991ee271c48783d9126a0bec26e89a9121a0c6444890fe938f23dc1ec800d003e271c17a89a901ba21fc26e93c70d1a2744511940712c1274626e93c70d1a0bd4432895b01ae08dc12b87b9139b1f4400b49c791ee10a426e83d913160c0424d800d003e26a406e8941089e035c11b868d280a21724e1c6d3105123de1ec8015003e13ec47b898b094226fc51191e910ce26cc1198a0c937f005c4d7c31d0f9e1f447a08795267226ac92689c922d2283247bc9af003e003406e88f70942137427d851f083e260499a841912d123de27d88f709ba12844d088650466284247bc4db229e1e543e88015003e49f488791e911ee20e44a649b3802a006c92080b491ef035c29d80151d021c6c7d188f6935f007c00a801b121e24844d980f5121a26bc49d8867016a4904496c233125926be09386d3044e26bc45c49b3825204b4093832f24fa24ec11388b9135e1b04142822d111526be2799183241621d24d4c129025a0cbc07986e7055d265e26e84a10a3d0f66250801f001a03741ec44c18832147a1ecc3d909c21ab422789970982268620f851e87b3138427d851f26b21ab41ec8450933b003400d809d0e1e4f8a4cbc5410a6647e49ac83130c25264e17f94348af704b409386b504f105662bd8158931323844bbc8b90d2e23924b8c0d7117125b6048888492cb0244470495f8dba1b5c2a39358897b17c425e87650972130c7ca82e30bb912f616f82e91f2a12f42ee49558c623f22443c6ef110d253e203915a8ecf18ec3b3458b8b16420a4a5c1611f8525266e58dc51bae02f470e4943882e103458545a7859e169a49fc20b0b4a081249cc01127b924c600887e2923f0f7c3f58587073d242e10593f1041d241e0d282fd110900460088007013d240e8bb885c889b13741af8f9b093e131c22648f989b2024ca464811902248c247bce731d22117474348f1875a10243c387f50efa030c1e383fb00d60d541b583a491db122c28548e787e61d8a471c43101d611fa46fc6ef0dd20f7a469c48b2489233618e88bba2ce22ce79c8016915f0bc4341874c9143177c969484785f2211c00b48918f2a3d0c928488d81a252c2020c44f0082112a444c8f70789221e27e875e90cb0c7442fc2f509b650d2425c4e109ee147c35681ef06f24582424c7951e8621747a98740905b0c443a641dd89f213843b183f30ec9075e0eb81dd05e120ae2c4868707bd208e3a684b90ec63dac2f043f38b1e3e542e883f2901f1b8492747eb8ba216441ef4761a3f24d6417082df1fa61d8431b854683d713dc0f547df8dfa42ac37b47d58ba602041dc4003800652523d4c00325711de600193288eaf000c971472180064d3238bc00326cd03be00180ee8dcb000c6f246d58006395234dc00325291a260019430841f000c107465d80064b8232cc0032189195e0018fb08c9f000c87b463180064a4230ac003248d178600190528b4b000c90045a3800646122d0c003241d166600192728aff000c3724563800647822a3c00323a514e600191f08a63000c8e84527800645c2241c003090513160019014897f000c804443580063f921e7c003079d0fce0018fd687bf000c2a340238006008a1cec4d309de149a1adc35b073a2b242f28ad0873b17b42f38bbc86b72f0456a85e917c9072600193e5039106662c68199270d0d66276925486a700041ac83531a850d660e681cb19f90d4e0e78cee86a30d441a98b7d0c3a2e0a1a9c62f0c4232ba1a8cc8d16de187c643434d8e321c846e1845b1b4d0a262068f3483df10a4249844a82ef000c0f381e300fa3eda052c307012e465a021c2ed05c609da016c04321aa439c86c401d844608bc57f400f80064a7494a400585f24d72001c003000a0d6c1f98003000a0f7c201800f06a20d3400e8887081e10241ce8f9b0b42027430387de8057135492587d5002d000e28180030235005e17c88d28007000c00b80278a023f7a00bc017005604644078004802f005c0138a211fba2592013c017004e02940bb870f1112131401641778056009c1ac870f141d029600b802b014a282c01583591fba283a052c017014a05dc30f89071fba00b20bbc02b0232000c2108f24814b00ac08c8005000610847ed84c5138d00b608c8005082e13544b285131215005e08c8005005607bc00b8703004e203c052873702ee0a240168a150a62135490291cf120608044aa4177823200140bb802713a2123c26a88a7240a473c48f88f90402252a144c119000a135408c800502ee00ac40780270a1a206c40e8f410fe63db4247869b05120d3e30692d2851326cc43292d30bbe) (ReplayFast.packedGroup 6 0x23744ad46df8d1a1cb2134c4f70852137417c833b02561b7c39c88ab066e1334837826929011b7e27b89af1445099e17c83d9056a0b044ad88ad06320cec1ec811d09ee1f4c3c684290d6a3d1423f80d101be4ee200ac11d002a0f6416086df0e2a099c45688ef045e2832133c8d104ce284411788b08b97177c8264267929a099c7a24015823a003400f88ef002a172c06e8267115624b22e5c4f70a6615147a286bf04d222ac4df8a22802b0474299800d003e151400a853b8d7e03747a24015802a172c45540158a76151437c8297056600543abc94d0b97099c1348f44802b14ec29985cb001a04ac00a801b143a22c450882270b3e23a46d8830f0ead24b651180170f9e3d048c184f5139123be08e88d189ba107c46348b589b60be4093833b12da013ca4687d1039e482c4c448a3861e1c0208ec11d114622ac45a917511a223bc187892c91df047445188b522ea2754468c9fd283622ac26d8127061e23bc18d948d1ce2013a45ac11d116a23444fe821d120923461198a06916b047445a84f92332005400f89b301ea219a45ac11d066e151419c83d90e7214cc29d812d0f52087a451c8b511460f6429985450d7e003400f80dd093e49b245ac8a307b224d44d5800d003e037445a80d727c6024c24f8e2491470474451830f1155228e08e88a311c922ee159894a914708a41098a0d13fa242210bc1290256085c62f8206911b1a343e8888d04f91c06096812703a309e41f78276823b04741ec853b0a8a074438082b511460f642bd830f1109228e1ec857b061e049c4658883863a0be426d88ba83a304741ec81d10582007c00a888301ea04a409388a3061e23444ad89e1144622b436980e71d2e05f475048d187b2253446889e6929b0c744a648d192c222c407388d100e244c2468c12d024e034435a827e914704741ec888311a2221418e82f906761f3c7a088a2929b0be4096812709b625b496d884683a304741ec888305f2049c2bd830f03a227844a689e709b60c6445dc96d1c32211a0e8c885063a0be4093833b0f9e1f447a087952276256c45e804f23220744766488382520ad44ed411d85f204744ab89b7063a22ec4418a1713ba13cc4328017009e25b43e785531e821d6c8c185cd0d9e1b2c94b49db93b60aaa45dc9b7063a27d445d89e093eb26dc18e82f9025a049c26d88cd12da211c346869701a2248413f830f11a3089c46849b78a8a14ec37b8a2313ce287426d812b024e089c47489b70f2a3d0c8c8920d0fb2022c2ef89f5127526de17c8129025a1e2c3e8833b062e0a9c15780df22ea1234081893b00e20acc458495785f204b409389571446258450e8319000a25b43e8868d0d2e1e5449d885d01a209fc187927511d1255e18e80170f9e3d044ab9167129a45144db495793ba44ec4ab49139226285a139c00d003e0d7c06794ad04e603724ffc4f9249927f627c91b293eb0c3c0f449c789f6421a4ddc2fb250a1d024c7c79522ad25de094812d06620a124b8c4d326a925b67a4833a92d3123c8e74941891a1b2438649079c223aec07b8e9091bb0cbc094812d01e6485a463c4f70926147a396c0d11e8915062a081cb0e5a0b041ec811a91731c6c88748a3a276231a447c35309460d7ca564885844e23a2396c541110a223c45188b904ce1cb406888ab044e2372470c091020d237645e88e906320be4363833b108e1f3c253936c91ab1aec13f48cb844e239245cc8a3110a22e4463c227117922e645183190396046c113800d0036027447c844d118d22d650b848d13c122ae39c83371ed5228e2a0888f110a072c4c288c1278625e44518487091a25cc21488ab1e8a033c34686bb12d2262c04a85ed274122ae21484f709ba14ec094812b0a8a04b4093826f04ce112c8fb81eb08fa1be4089901c9147072c9e1897911820034095801b1156027404888a3116922ae0e593c312f22304006801b013a024445a8739115522d64a089850a76151437c898f0d8e127c72348ab89f614ec0958545025a0cdc17882691e8a1bf43b148a38e720cdc837488f910a15040e582c6910b150415988850396243c460800d003e006c04e80dd0122035c71348858a820acc1978884911710344dd4885839604a4095941b043e089c10388b90c2e18ec46582f511d221a627a93f28e5b089c4704541a85a072c2e3821e89970cec8b58710843f27544c0822b1181085e10b88b511ea08a44804217842e230410f88dc842f084c10b898083970ca40e541f583ea07cc72e435388364a920e5c1cb0e5a14cc39b84cb0a82003400d809d06a61844980940e8e5b21a4299854503961cdc39686bf13123702396c1cb11560b0c39688d511091cb60e5886907b222ac16182b911aa1cb439b8739024e222c45688b11146223c18084d3046e0c846a281c7039a1f149e748ab83960b941a0486983960b9443481cb05ca27fc0e582e50682072c48388aa92271b1c4ad49078396235609481271aae05f46a248ab856222ac44785450e7214ec37c88b10d8e370a0e5c12b025a072c18682f084a30e441cc84508397072c095812d067e0bc20e5cf6b0396241c46e88e509b60c2445c8127122623841ec88d504a2207479b88ca92270c2429985450e0625dc35f8f06920f241c18485330a8a170c35f89891e0d241e0948127120d072e0e5896d024e)) (q (ReplayFast.packedGroup 6 0x1b049f68206921f0c8c206862f1fa124363038f8a89cf13441f8411d86560c34273811c9213117c22d8ea4920b105c8e248ad9d4a3aac22d8ea8801b0034456489f801a227a3b0c00d0ec10476006811c824f00340934129801a04a2480c00d12a91fae00687ea91bf003446f48fb801a247a1f9c00d07e5077600681dc82ef00340bb400f801a003a001c00d000523d60068e2e8e4300343904717801a1c5a077c00d01dd1b9600686e48dab003436a4267801a099a34dc00d0d351a260068688841f00341074657801a195a0f8c00d03e118c60068630862b003418a45e1801a17822d1c00d0b45168600685a08b3300342cc457f801a15fa2b1c00d0ac5151e00685468a73003429c4531801a14c2293c00d0a4d120e00684828ad700342b54435801a10d21e7c00d079d0f7e00683de80470034011455ba216156c87148f38bbe4c62477cdd10306062472c48e98d5a4faa44cc4dd1131239e269828891cb105c76e48e3861e42aa46ec429092611fa468c33305b1232e09d925c918f435401f8450918348c464148bd88aa520a45ac6730ba219d2458c6c522ce123460e4779827e1de2456c0b30162008c0778f989157171401ac1ab006a0692451c2452355227e27286ad26b217f42f8874d0e460b842d6901707bd2166269869710b21f622afc55f0aba1d2244cc49f1341225e005800701e9224e52d8aa3153609a61349156911f13b42758a86911b229479b476192be1ab43b04881865a0bb4123893e90e322ac962435389c60d4a0ebc00103ad029626c80a4832700040c9482b89ba231a096c12d10551f563318f828ecf00cc3cd41eb892607aa389c4ff11c51966185938a8c9f0cd43b34021864a00820f7c4dd03dd185601c903e8b97157c389412b85d204aa2cbc3d70fa915ee2fd928887b300046a24315a4be1852148c32d0521099e2cb8fb4830b061487042658aba21c20fac001264107c615a864e8397000413240c986260322095c2ef0cb104a627e88df0ec5049e186832b023b239c7ef401f865646e200ad2830a1500360e5801f001a0c5400a401b83ea39a40f88ee8802b005448489df0442283200ac12b024e0c2c0f0808b2646511a006c01f039600340958127003604a4a2381e51e7a0c4c045811d002a262c26d91910f3a21bc3eb87d90d1a261404f857b09c6223c4c04015823a022c10e8015024e242447d888d09b64644479879d04ce21bc3ec89048253007c0e5812907b208742bd890085b31cdc16c43d98c0a224a10fc093256904a62ef812901160c5495a898a8253177c0e5812b024e0784189830f1316225c487401f9102072c006812b003e049c00d821f0252262c905881d0b961e74437920d0fae177c34681e51e7a027c48780dd22ea261427183d9278e25e446989728b97136c09581272322453c0458f5b121d04a6094805b0b96277c39c8c5e843f1cdc2e5821e910322040e5421f824e087a440c339024e226410fc3131102087a44cc3391127005408d4891866a0bc2446c2f913a1221626b8f7691071364a46475782fa062c7734343868605f40c48df48e0313bc8e146f9862622022e5c32713e10c5639b81cb06263dac18a83330b9615ec4c0821d1201172e0e583130256049c302899d03d115ee119822111e9150618e88f8839715040e58893045a0894460454589c2147a299c31124f5087e006801b0a66087c4f6809e8a77199410445338256049c299821f06260782299c12b024e0c340f081ca862b1cdc4f5411d823a243a13bc0d71205099e08e89a904ce21948ab89e704d31e5440e88d284cf26a4197811d067204a409686e1115625dc157831501be099c413826904e7263c3e8426989aa0be4093833b05aa482c3c580d711a6518c07f8189113d099e3ce9156823b005419c8127124a24d408e8267103a209c3c08017127622ac905831484cf099c46989a91241099e486831909aa0be44b6935d009e523434687d10bbe022c3ca851101a2085c8b98914842f0c6447c411d926a04744868319116904764998015124a24d419c8127091e3d3449d88dd124222ac92283152416207200ac11d0926047400a826704e6085c094812d024e220c380826905be0a9c379888484d3049c4418269117a25842bb8229128a27fc4a9426985f20c649ae888d12d9085e10b8269023909ce10b811d0a66003400f85450a76099c00a88a284cf085c00a811d025a049c37c826904ce09dc068827305f204ac093833b0fa21e54083808b03c109ce37c82f911ca0cec3e8879511c1099e08e821704d20c3c13388e484d314cc006801f0a8a14ea133c2e5023a1be427b92571356137c21482730999085e00a83d90af60c3c46583d9002a15ec18782df023a049c8dc8217110623a210bc11d002a0f642bd82df061e15dc19c84f72372088c10b8541249a226200ac5cb002a1b0408e826904cd172e08e8533001a007c2a2853b023a00543608757221e172a3abc7570d82244c396c0f32055172e09581271446136c11388e9061e40ac456804f0b965232134c3d9056a0f6426d82f909ba1ad49e3889101a21f44423887f26ba258200ac11d04d21cb418b801509ee10a423f8763115b0c6418e80f312c11cb617c833b12da1f4434687950e5a2172134c015023a14cc006801f0a8a099c37c82690a751be618e83191446) (q (ReplayFast.packedGroup 6 0x1cdc09384d506960d2428590c924aa2074169893d0f2a042c96986bb01a20f3422983d313610b5e1e08fdd143e049c26a834b06921abc4f4850b2192495440d881d05ae0b4c16d893d0f7e1e5408586bb27aa03444ad46d98782049c7ee865b091e287a32dc5011309194619c83c1024e289432d848f0916194232dc1271352049c26a850b103a1e541a5834921920b4c918898b135919464c68a1887e70fcc3f5847a88db13f416f876523ce04a2208c4fd0852139439b87491f2a1adc16f812923ca1d921e6c3c1024e177c1e6841114251106272834528aa35f42208da487831b6409384ef09aa0d2c1a491df103a143420187312192121c24783c1138a225479b89a714120d7499e8a188783049c26a846d0f3a453c328812709aa11b43ce82cf021a022c08580d10db213bc1a5834923be207428684030e62432424387c910da3f74a1c865b096e24dc1e089168cb7049c26a846d0f3a0b3c086832109de0d2c1a491df103a143439887c910da25741e089468ca31d7c390834b0692049c8ef887509de1d6c26a873108da1e748a7881d11a61b6428687c910da1fbc328920d0cb63f744f1465b824e13541a5834923be2074469846d0f3a453c390875f0fde196c4ce86b512391fbe4ec892f13461ad49f5475f86960d2409391df10ea13bc3ad861709aa2074286840325851c861a58349024e477c40e84e68db3049c27784d506960d248ef881d0a1a1cc4864846d0f3a1b64469848f229e25d44c389110d6a4fac209896a8db3049c1a5834923be2732357c12709d613bc4f443cd824e13541a283490bbe18141e6468b861a1c8225cc4e5086a1d2225bc6b5108511b609384d506960d2439884ef096d119e7d1837700c6219a173c73727b648dc18886af097612e42fe85f110461784173868b0ebe18dc2a343cd91d6025c91d83cd0f3110069ac8497113e17f42f883c58dc61b641ef4127878a11b44bd812714021cc41a5834908ce27ec26d8865124e10043f7477d837e03ba233c3c508da25ec0938a01002e0f14233899f08da25ec0938a01063a1f3c7a0877d124e249404587fd13de180c97b47fd878a049c500846d136625ea3bec3c508ce267c236897b024e28049698603136d119e26c84668ec30ac49df446d878a049c500846709b613644fd899f1fba4cf44f989ef00f2249c17f80d7137a258c4b7861d0ffa1df416a87b910f2095c40a868d27d6274a233c3c506920d2c0938a010e62119c3e58793078a272a233c3c5024e26bc5004401935e1f2a093c3c508da27ec09389f30ec227bc7ee897b23f20c4c11488d6824f0f1423689fb09ca1004093897a88030f144de89c1124e0f1447e89d3091a2754278834b068e0d24428880508d2037c433846701521b0494d840093ab035c17c87890f26041405e810693830f14236874f13f5260621792e8897b18cc25e48fd878a11b44fd84fd130a046a3f7c30709b60f143c987cf10c6514419d874301160c6c0e785df0fde23f2236c3c508da25ec2808051236627023f7d0e711ad11b61e2898113e6007c4e980a7221e185c36089bd09b61cbc1a58347069213c43f7846d0efa037c986840088db136c397834b068e0d242364981878a275434b898093ab4c3c1e284db1397453c4c049c989fe158c08b49c1843a23f2444c2ef037a06ec89346e58b861ca43728fea88230d141a484d10822222492c49bf938a122c00f89b893170d7c4c549b793de26ce9ef89bc935f13d44de48878c6e221a4d5c495205526a627689ca93430c6400a499da7d626524c6c9e3003e26324c8c4ed139d263e1e2811a88e3443c23884791e31049e280812693170d141a583491afa43224c4c417081a27024c2c4e5024d260e280811c9303249c1e2807892f303444214517868a0d2428b46df9e861e5442e86df0fad237627b88dc9097212c356804092ef13644c9495f8a5a0ee2203c40707f1196e398834b0692196a4abc0d112bd196e27a8956889b0cd40ee43c5889a107c4bb83c50806106432d89a292ef08cc1e24973847e4da24b7d1690ffe258a2d5c203055d0d761af85ab0d1a4b7ca5685df06ba3fba226c49f138d0f363fa83cc878b0f1422684f912cb127c84349618d1a1d0c2ef92de91871e54709444d8232230c4c6899112de13d4397834506960d2426d87cb0fe211344b5840912c1113626d834b06921cbc3e5879307760c1c26d91910216022c068844c92c713d41a383490c3a4bea4b0c093078d257e35d8f4491870f1427d84e1093e147a1e7c4fb11310f162018419083e0f1408c8347069226444b5896f13061cc427a861d07f21ff426c892c878b107c20c840302320f3c1a28349131a25ac4c184d70bca0f1488d87f8879f0d141a484e1079e25ac4c183370192077446184d905e617a41e287f90f3a48c232dc34506924ce426c865a889b11344b5495b9086258a260c4df0981255e89f916892ab13fc8b049538612402a3d3c7a712c907560ea81ca929b083c08b494b83720b8412281e31ed200ec0114853847e214a4a2c90f0956028249dc4e71f1e4d021f8c4d707e124d618594569267453c9bb8828925b0d241a587c6924b0bd406b9293020d24861838fa08b57138c98987d701a221b499285aa923f170c20d83a88ab700bc2ad4915865a0adc8d84913864a494c8da816105da) (ReplayFast.packedGroup 6 0x185c31b86c10cee0e0459a869516fd0e0618383810ec245d45e284ed081a02bc4738811103620745dc88510f2a181c27183fd23220eac04588f506ce0fb23b0cc8917aa13b420680af22ae20443c98c6b10a20d7c303841b07fa0eac9d94381870245d410a8acc8d2b123c42c4677a21e1b042808fdf0c6e185c32681b506520c2423382ed0bee07149d186c3057a1bf433b869516de239c40e87952416384c0eb81d525ee2d8a34ac7610d2a10343ef4695824e123c8cd86950a1e206c40e881f10a21e547a1877b1c2648349c787df09da02bc1fe83ff076215e42f7883b0ed6086444e47df84322a1a3b0c219152d17de2808fdf0c66020c0e188670d864aca233d2c10fbd0e0610a8b16836b029c28088070dba49f47f38739036a0e0446b9269266a119a274ca7b14a208dca31871706ce04bc2b844678652484c82f85d90bae0ecc1858427a63648cc03d824a87672c1c57d88e7103a1e548c8808b04750e065be8215162a15bc10c8a94836b140440386dd1fce195c2db81b5080610342098c5d0a7219d20dac6570b6e029c3198501100e1b7493e84d3065225440da8b35168a2dbc11b84ed28c6229c09784870e2e0d8c95686650ae106d6194927d104a029c4a886570b6e185c28088071fce06d41858467058606ac2fb82650e560e6433a41b5860e1b7436084d30e5e515c23385a30cea0e0427680af10220ecc18f842722ae08dc3c981b528c5109e10c8a508767106c5ff4381978a302c43c8a8681eb19441c080f507662e0c1108cae87670ecc1e0c40d09d10ece27784d311e61d8418589170a1a20741d9848f239e0f04289814f16890f062908c16876732ac2898b7e81eb134c07a8b8319660ecc4738c8c876745d45ec8307103a1e547a1927523221d0c58d808b0bbe4d3c47e40f589de0ecc201840d0826109c07a83c118d645d45dc43c189a60f043ca881d11d50f068ab8bc481eb2dbc18384d306460f04635848f239e481407a8bff0d8216bc2e38053260600821e0c3c1024e0c8c18381c509de193426992050a1645bc1ce881d0c5618947a187410aa619e4836883b136a1daa213c4ef084e2bec6358721891e4722213c4ef160e4e9490491c90d1a177c39043b389de134c286881d0f2a0ecc8ab8b35121e2f121d9c4d309de143440e8f430f2a249c1d98b7f10ba1f5c24791cf01a21a344218b448767071426984ef0a1a20747a1879510363d04326872f0646243c7e887590c4a384c8c8885d0fae483404680d30aa619e42f7883b0766109c3e5492789de249c8e28ab8924f134c277890f238a2c1a1c0c8d70702249a494c417082631a2493c917123b100c20b841318d2128c1ae491789a624445ec88a510452446277850d103a1e544638513122d231e8ab8bd28703231c46b8329126a244427783810806104c48e851716c5247619185c30cea19cc2ef86171ede483248bd15716690e0626984ef0a1a20743ca8e131e861e54905919110ba455c3eb920d283a022c0688381177124465c188fd84322a6a463c4d3118e23cc3b0c761082e2c52479c75f09de49a465748c791ae23cc27788fd0806104c46393a52412472434685df090e085496f8b62918f2ae419188c691fb13bc269850d103a1e5493a9157159923ce5c182151635231e277830709a62bec2e188c711d70f0428548c7903620747a08f430eb623cc3a148418f2a3d0c8af919110824832411c4d311ce14342778c8c8ec32c6c55c8513162919463b08651195a105c46388eb1962208c2a18bd691d7194465684170a02201c7f380a70dba0b4c31e869b191616f427688d717ae135445384870e2e0d8c4f283a508a21e4483b48d786522542463c7610ca232b41108b808ca3140419491b3191619445c084ed081a0c2c26a8341118e32c424788a717ae0af410c8a98918f0ca428091b31702443c360927d28ae254460c8a9917ae21e611b915726ee4572411d3bf057a08c454c4761904621e465a84ef09aa1d844948bd690f31034645476189aa0fdc658848f239e1d8460c4823904632d2431c40d1289208e5c084d5121e322a3fec9610e811fbe11393908f933dcc7fc475f91ca47149d292090aee4724201868d0bbe31a4390c48725bd1b667b9881c8d5f08fc8af46519702085458c45178c0e3faa238c47116fd13a620b8c8688e31f6459a4467842a086451844418b46252a1e9c62f080a454a14fc31303b907461878137047e0742066c29f00cb033403240f589a60e74479916e80cb019407a43cd89ca03221e0c48706b90d2e205861d28e10d2615e938a868b051c89488c685b70bec89b8f3926b90b5e26d879310c6226c90641e9837207a2169c59508cd049e4c783c1024e0b4c32882db090e0d1424589e908520b5c4d893eb07de033a16bc2d305ae19421a2c2d30ca2049c26a872f068a13b44968347903a239a1a2c2db024e123c4df42db824e13541a5834905a6194439790c909da0f044e782d30ca2049c26a834b06921cbc86484ed05ae13ac274899513720d144c4850f103a3d0c3eb868d05b50d162718739085213341db83b506560d141a391b308e204a408b8367016a018c78642db824e13b4275899d13710b5e09384d50826145a169c12709aa0d2c1a486d905a611044c284e921910b4e36c83c1024e3f7450f82d709fe10a44c884e50782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a483686791001213611389fd070308cc58a4347862a11c43fb80f5068e0e0418e822711f22bea1c0c22716350d1e4fe88eb24d24cd457d431581ea1fdc23883150702213419682fb11e6185c119822d122e181c43c891d10ca21a41a3491d83722f6454d9175223e4eb40068cb2922f0bec48b48f3a87623cc487c233045a2a52426c90f0c2e1fdc07a8471062a0e0442682fb0466245c43c84db13262f144348bd8922f321c4348cae921f1fdc07a8471062a0e044268233045a23cc17d8c17152a274426d8993026e2f4a479c41d1dd9213618e83191835200e2a9869f8d3e213440148838e763f1a1c0c9fd0372220c17d838091070cd44fe84f9101e44348d686d70d360bec119822d182e2a5409d89d0862b11c43fb80f5110627f4199822d062a23cc18e831919662a6c60d917526be2f62479c4db13260d1c48784f511f22ee46358a7b26be23ca18ac333037208b44fe8315063a0c6454d8c1b223e0aec0b088ab00190c5626d81b9132623e45dc8a7b061e497c18a92c10b8a17d42cc490f91f231ba441c0f508e21fdc44181b905f6243c1c0c233045a0e0454a88e3026e274460b490f901e08cc6348217182d220e1198c690a8232ba41ec31d110511c623887ff01e917be2f78801907a2002485c23316f920ee318910e88e31fdc07a847110761e643fa890f043a2dbc97a8ab8824f049ca1f4823824e42ea3bac1270ee920060938800901b049c4064529824e14a2401c12710051dae093876a8edb049c3b644719216243c26d933901261e643ce87f510de08745b7928d0bbe1f5c238822d0d1a208c51f490b9216243e10e8b629217136c99c80930f321e543ce87f50fa221bc10e8b6f251a177c4858b8310ca1f5c59a822d0d1a452c51f490b901e20e45a248fd837603ba479c2db17fd23ae1138b148fef22743fb458d80e2030a0cbc55d061619640dc902500b617d40cb858d25920f7c39d815a91cb12949da48a786163fea44ec11901e91fde07a83cf0fed223e199811690f30ccc303830f0372497c87392c112b2026c2d09315121521b6303886ba322216604592f690470c3c93c813701b6406a330c4df083219823fbcc4501ea1fdc61884df0832127c8564661894a19823ffc419093e0d723fbc4db1c26024c2f287990fea4a3461d47df817e387a3dec39f0b2a4ab23afc51d1c211cd628e8f148ca3128c391458386be128c48f43ed8836128c96f43898bda0254435886d0fea1fdc1c483ca878318a43aa858307f103d607a811a868f2f14543830f062a04dc2fa925c81eb03d4653834700a249045bd84db060e01e45e8914f01ae1e4c3cb87bf0f760854589830b27460f04652869704ae08dc60a8219056e2a4a1e0d10f0d8249045bd832924fa515c60a8a93046e45721a3c0f500a203d46548347194e1cbc26d830700f22f448a787990f3a1fd44378f63194a0f0418581b91ff6321460a823728c604bc0f181e10bbe181c045928d18cd0f0603c8bd116260f04589807917a213a460a83ed044a2a4a274d14f0efe0c8411b941528c50fb617182e122561cd21e0d4591ff62a4c3de8c14868f03d4653834716f50ece4fb87ff22a10d1e194807917a2136c8a7879d10de3d8c6528215162624d410c8a9281eb194407a83b3248213a41e0830b0fbe3dcc1a343c1a48213a41e083ed09da239c3af881d29221e5449094a3232221748ca883a8c5b1a3404580d122e513a692085010e72134c194927d100e3f9c05386dd0c7a1a6c1e085bd0c5a0c2c0dc856f07ee0bc411a911504964ff44118231111e297c99a89210bbe13a2411ca9517a601c406b94630316378a316c5011fce029c34d85bd24820f04194862d07da13b44a884d311ca14344528acc8c5b0f042698c87162a13b493a8795103a08942848689152a121c161872a876703d432883b30c5a247442c830b1ee62074411485991e6134c1948b151636105c99a84ef10462bec490881d0bbe1e547a19157232221743eb8acd011603443468309057e12dc7df827b15ba0da4176824110c2185c48543b381ea19441d9862c907749d47098afa8f932c5c2bb8c6a8c5b134c194883b081a3234644862d09de123c18587c8907720ec42c830b1ee62074473850f091e322242cc62d238e2b348ba8b1690770c2441d81b9277e072c9bc483b89a618b427691c711ce2c6c58b9491103a473ca51879515ba1a344bc885c8c5b32346448b070c4f13bc39043b38c4e18b4206841318ba170c25183b28c5b13bc1fb84d30a1a20743ca91c522ae398c56646278c4e1034646462786520fdc5ec91570f321fd42698c8d09da229c24385c3076631bc04992f511e24a3458d80a90bbe0c2c49a90250ed23e2c7fd863912610ece20d835f0ce606d631c92ac81eb19440da80f4870332ac8ba8bd2836b06d41c087df11ce20743ca8f432322217470987d7241a022c068868d0bbe0ecc8b98b628767049c473881d1e861f5c90685530bbe1e548c8808b1c260ecc0e2883b0c42189c3168cab13ae41b43478f3a907702bc473881b10a2103427683fd0756088411d8c688fbf321c644841729364cd440e8c5d0ec31e547a18677a32221743eb919524190ece1f684ed081a085405788e7162a206c99a8621124221442ef83fd07560eca1f6cc8724d22c1a1c0c1b50a021ce47ef8633221e) (ReplayFast.packedGroup 6 0xf1627f83270ed222f408b400b861606e41fb832703ee13fc00f8a0d022225d423e86e325ae3de491683c503c6002c0a6453d86162462217c497085e3f749e1442fa7860c2c9be842f27860afc21485c306163fec00f84ff06521ac44e7857b0a791ac600c800b00f6272229ec9590cda192c29e852d0789166ea2781e68af717d436a87170e4510be9e1830b26fa4f0c1858ffb003e140c1618173085e191c210857b27d628444c3871d0b3510be9e1801f0c8e10bc2bd82c30852033c4ea8767137d16ce4d38e64885f268c9e1830b1ff60b0c15f84ff065210bc2d99093022e03c450790a121a21c8c3588a068b670ea4a0e836306ca281c80c930a885f13fc38c85bd0b6610bc23d847f0716044498549d5930e13fc4df871313aa04444bc809b1291284e39d89a912b128469f5857b0e2d283e3cd84791e9d149670185251df92836984891c941743440f04a098a5642fa503d12103c9280e09b92eb1eb9280633988b50c9527ee4fd8dd9017a387a4ffce110172399a4fdc0b9016e373a0c1ce1103063b9248ec327061640943b4891d1ef63de482d84be923b0c9c0dc93dd204a004c48e49f59d12382c07b8eb493e74e0483949f183ce15a40f041f7899207dc178442f885e07dc4f7d31b07bd0f161e28cb9263527b62e1866c93d708dc57749e98852125c85c49e7891e31624f1cc55266a316a4f0c40d082e30f24efc39f006e0e9a4eec4fd2365166e1b9859a93b712ec93b49d9837a0f7a4ebc031203517ce0de85f28b1316542c483a692f71af44bd49d5885211ec033904893a708cc10e822d148527462478c80939f0dcc03449cd882e32624e5d3eb07de06da4e2c429092e47aa4e0c09b12f126fe24b902b130f125c3718986937b0da404d83e891a306e446849b9812630d24dbc03b203126d61b283a492f325e404c80229367484c82f81bd03cd224639c81b91121262637487391312092c98d88de931314ac297852d04963fd229ec53d1312411229ec5370a7a41120aac5d702a926b690987648097105c0254845908a26b23f1c24b0a6e1f8a4b9c2b512e526c625d90e8935f0bb493149ad847e0aba4d4c60b0bf60f7a4bcc9790045269e05d80b71c85268e20b840d082631821c6c3730b6a0e7a130c00104c101161cc838d0089267e26282d8933b3c641c28e10932b10342098c64929b0ccc4a649919dfa3ab407d8e02931f10bc23f498d882e103464d498ba83a43ac225498984964c6a1e8c3d11291261e2148717078a25ee1b394a692f313147c24975893a11fa4b7c0190862449a4b5c6051ed1258612282d892bb06e40f049319726218c64e49119676218c5e548c7898a0bc20c9c163032650041c0419392ba140c0b1870f03260e04186873712c2244449882012796231a498c95d12c2058c38785030e9e24c2488c96102c625743a7891092c740c47d54961879a058a4aec163125b3f741c049119222105c6578bd311fe32aa463c95d125a20743ca89610a86231c1188a5092c3455c5ea493183262574496881b12623d04635913517fd244626a891112bb32cc2a18bd892b7143c2478cb29263206c40e8f410f2a4d044988bd8928f056c44185a1040d25165498225162524a619e82bd2211243e07b8e80907b01c45184193832624a465147ef8c3a4e0a2afc5a10ce10e060b1811b09c20e0441e86030e9210748aa87ef0cea19c42af86a50b4120f6487816302360e048aa8315128a089c58d883d15f525168aa831509c230c45768c3b0606136491d87990f2e1fd43dd928d0bbe07343a48f950d1a0c4465b8bac927b1024721490f8702058c08d915513fa1fba226c41925f10e0622681630e1e0e02226c11b02c611344878c69190e0eb42048093267213643cc87f5043a0f2c5be85df127a0494657493d89c213e48d687490c7e18f421a490f84661132475c31323f111361c08c4502c6046c61888eb089a312c1998c3b09ea187439884fb09c21cdc18981b905e230ec1d684d90126311420a890f127a2eb417f934101ae20443cb80a901721e34779493d9eba48e42cb85df099a108c7c9406580ca0812226c4d90126138422680c905e62bb461d91f3246124de04889248df302bc40846839eca1be42b683130c063da401d81b910f20ccc87582d902ca1a0c2d0857b07bd24c65ea9135173924be247802a925b139c287848f18d51aae3558927814e443c36bc6d70d35247e30485f907bd242e6258c4717e523ce1969192870323cc1c047ef8fde242a48ecf7b0495243e4878a6d0462311248bc629163520062a9880092172ae410e8aec87e3384c7c783f091e7089c1158c4487030e0457648eb91d6242c5aa48eb843a088462248cf8bbe4cb244ec30709b6179497e919e90d32c5c8e38c8890032004836484d89a614347c688168c532c5c3638adc862b024c0488afa8327105c9a1416381ea0c543148869195a10744268b8113fa32d408c8c49044e08b458c8a9905f2181c0dc831d066621e46458bd709ea24949f9808b0c2e0fa40f290cd1efe058c0c9484d843a2132434c233109b04646244629862a22746248c6d01ea08cc10e8cad170227f42a08cb488e30c3c23343478832127c96f431581ea0d1c18a84710fee213411383bb119e2c6c18e80170f9e1f447a08f43241a1f5c583855309ea45a43ad91830c46)) (q (ReplayFast.packedGroup 6 0x4f0c014830b064e053414983d11346140c210811104190a4e0dc938105250f4628184210b6505362818421278600a432c830b029a02c41e89211033625721e8c0292786140c210814d0222268c10642ef857a06e4185868719721a744ae89f1031e120c02d414d86164f2c1938659057a40943b48593032a063c4a48a0f0c8213f434e814c852706e44f98a0a82ff18cc50e402982fe00a49e182ef21260ca427f829285df00a49e1830b06520d0435882ef1f5e4fac0db826f01b90bbe27f811713f603c44e042af8c423312149c1170ece06da0f9c90f1d590756303913882ff00a49e1830b06521ac49a5817f1f5e03740db417f89fe045c0788979096a4eb404d807505de0f44427414d8ec626243b24129992e2e343178cc480c332047098cc8809b384405e8e48809740cc8ed402983aa013484981d5009a4f0c005812900520444025814f234e0ca48d2830b00c23ebc80c814d1e6601c4334838f1c2a385c6e7817f1c09053624a814c80c319cc33885af0b464b040ec933080970c2c194834121b61ac47d79019009619b4a25901a809718048b2804b03c20bb42628061055d075602693c306160ca41a081d50336015c03a86b12032166a0ead3c306164d2c026811100520ca43588faf01ba4f0c185934b0252469400585c71a0a19cc7aa85df080613540f9848f03aa13bc49889110a1a0c0490c41f3892a241a0eaccc9043e32020b8c64917d5013601493c306160ca41a084ff025246940059309022e03c402690db02e2075483990d103e611041cd8399029a1e9c10c848f172a2e4c1f88b68829b13544e7848f029a39220ead3c3001604a40ea41f38e6e14147aa916d0d4e097c2d787a883ab0c2c8d2832906824c2486d84ff022e03c40b885b313f607540f989cf091e12544ff41f3a6c201c4477866907060e3c7048dfb1be638542c28e04809b4f0c19484ff022e03c49848029061604a40e2934b0b8e3414339804d070a0e441cc8075114636c41ec90dd1afd01362e3804c82f323c43cc404d865213fc08b9309061627ec0ef81d9034e07dc7ce8179092a11ea025c6ed0dea0a4a014d3c306160ca41a08129234a002c281842113463c94025804d1f5e04448499019005101362208e6526f606840ca819b1e3e3b840268ed0809716cc8a48faf203100a60bd93cb034206540cd804b1e4a3adc7218f1f1dc23b44014857503e6480a025c4170826012c63e8c03072713544b4420da292411c747414d812637da094c00b27860c2c0948faf07264064106814d0b0e42d4a14414da786002c0948faf07260834323830b0222406427f86ef029e154433281e7203606f40a6852b0c9515463238a010b1e1542377d3c30616002c0948faf203204441c9820d0c8e13fc03d8a110aa219940f384c500c647722ddc4ed22b5154632385511401083619484ff06163fb43b186e90dde083486d85a30c66406c0a08a1c87274f0c09483291f5e01ec185834120320e4c02b819b0b3713140f0439382523ebc9e1901906160ca4088834109fe01ec0058393221e1ed495b931b0c9615462c891dc87270c2c9e5858f142226cc3748a1b0c660cf62dd83de82534f0c185833d20ba161c094814f1fda4f2c32581bd0b3504a619e858720ba002c9e1830b0a060e4c33381290c9606f40f181e70aa2513419486e392b20c2c4cd4551a7860c2c0f1819f0b6504a6185832b274618cc09485bb26ae0b221c9c9590616191c1068645065628540de8341253e286219ed30900164f0c1c9820d0aa228443718a1726f60cf4332839903ca437c240433d86164df419e84ff022e1e6c01b8495073d1b8e0058393278608343718a1f8cca16ca371d3c3065213fc08b80f10d62002c1c9830b26fa0b242a88959253e06f4262864b027e16440f2803d092a0e922a8d3c300160e4c106830b09fa0cac9d187630c6e18cc09482c90dd2168c95e420d8616191c39c832b0682083416481bd23f50e4e00593c306164df43718f51142a154433285d10c0228745088a170f6a4f0c185937d0aa24d2c27f83290d624adc22081d905e207dc23d83931b3236c468f8d5720aa35fa50ec32b02511b8e9e1850306164d2c9be8a1914361ed418584ff06521ac408b92b701e21b8c0008139118d286e1958633134e04a250cc30b0c8e108427e832b0ec6252434e8988942f0e142c88a00942b0c2c323832b068208340cd8a0e94233dc42c7904e941f06f497949a7904a0f123efc325110516ce98580c101763762220c9a70fbe16ca106c647242608320b5c16b08820bc2506c48f18fd15ee0dc830b0af5281e3b4919d12f11106123816d088127be0b5876885270a4c4f747078e721c1a4ecc55d2879275e72f80b71c61275627e9352939f2a3455588631489272604291bc936f4c249b189c892eb397c05c8dfc923b1a5c989491999064d045f645958b2a03822eec4e5123e1d442ee8434914713fc45148bd82f211f2451c0eb098a48cc0fb847a906303b4451471d82762762371c1a7201a3eb22a8c19b13ae0792026c04d0aa220c2217c5b508690f1609d81a680174f0c185801f085e06e41fb83270cb251647fd84ff03ee002c38d83c5204a1da448e86d5822e18e488243c5822225d2005c30b03723fec1fb832703ee13fca2c800b078a04444ba85170daa15ee7c589b703c5) (q (ReplayFast.packedGroup 6 0x31404a83b907ee002c26886f50bde1e5440e82890ae91bd61fb800b09a213bc28686ef903a1e5435cce1311850ee600583b909da13bc2ba43b989a2143440e87952476522435c848f1c262caa0e0c15503820ee22fdc5fb0a06046c1d8c73709fe13941d891a90be225ba2fdc5030236002c26885fb0aea024c144881d0f2a0c122fdc4d109de143440e8795247617ea33dc2b71225188e15c8ffb05c24da22fdc00b029e25b22bac96b1621031626884570dde1bd446284ef075a15d4426881b103a22fc56c8f4110a21e547a191df10c20c848288759078221743a1867b0c4603142fd46d58daa123c4f3870127f125ae2bb8ca0929f13bc18e8014928f0cb480545db8c72176a0e0c1c1040d05ae000816a918b2bac20085771881230e8a7923b15a91ec68a7923b15a51b9e3ca881d29351a3e428894e8bdf453c91d8ad689fb06e44ae89f10002251a1bdc4ef06f61d52257c7750fc90c168c8923b165d074e18285ed0e5e48ec04b87930f324e843e287b103a505e624e817883fb470418181fc87630c3439b84ff065210a43a784e51f2a1d3426685f10772021404393092211025604a800b07622ad48e38b60876313541d84437a29e2b22029c0f300a510164d18af918c610dca4d43b1812a0ec4005821504422bfa1d8c00b012a4f0c20283b1003e085458243b1a786025420283b1001612bc276821516062c04582802724aa18dc3a58ac8895f002c25743b1812a002c1d8848f042a2c021d8d3c3012a101427f8329001612bc057840d0512206c40e881f10a23d0c3bd821507610ffe15e81aa876313b43268b01160a23147ef817f294648343b186170a921a3c36083ff07fa4e3c2bc83b10bdd12be10a8af8880b025410a800b10c62be20bcc6e702f10f4e8a78b308713318c4b48bfc82f30ae41754095882613f40bc838907a60254202822b171d101626884ae87a70e240bc800b09fa2af499a8ac0871305e427e93c307120f4c10a801f00162ca499a8b2e8713002c2688513042a0fc45934179801613f426893c302f2230c00f8405172e25ac1c48ac2918713f40058179118625f42478b930f9a2dd24bec4d112f310dc28748c3956e2b04276857511862072202c4fd02f2002c27791c507e22b020bcc40509fa0f4c9e1801f12f2121c00580930b8608542688b11291213b40578178880b13f42738863001610124bcc3d30016028c049849d1c9125b6461893b15a91ae626883f115ca473c59543d3801613f49e180a309fe12544b683d3015e1ae24b6c0931c91101640e8795042a384c58743d38d720f4c27685751fbe206c30b840487a71ae4276857507a620743ca848f00c11016428840492d72e5c40b8ac28d73123c35c4953891e327a4a5cc9d0a862f320f9c1f31c0516ee2dd83b8922317942f48ae4917b024c721447b917a11ea2edc5af0ce513f620993c31fba002c27e93c309a22444277850d103a1e543f9894b0bb6024c9b991d492971344277850d10363d0400580a322a2024c10a8b0d091e1254724491192222e545bc8ac3091e2692488c30d26fa085410c8b2d1472150c15e8ad6912b471c55f4643842a088459445dba4762ada2ddc5db05e113f69e184fd1309161617b82fb16050f4e19183d28aeb134444a448189021612220c21d0ae90926321844082e709240b94405880a16ea138c2ff13d509861388260921f0c3c4d747f78e7e1fda47dc32512a51d9e190876691df0c4c4b541938016064a463c05720e522ee0dc911e91470cb445d480d85f225b23d4c5d111f51d9e07389c28e9712f418887670a6212ec3a585fd0a8e237c9744015891e00523d3c31b063a2db23b3c3110a621d32399c137059512be42688170bda12bc89246f595ee15dc61c46efa74e30dc62d8af509de25f236ac4d50a1e206c40e8f410f2a4fe436a8c39239e2fba36ad23b291e44d457b45fb8e6617ea35ccb0d0aee3272334c21d044e2ad2320c3110d721d2a2fdc5eb10190efe24784ef077d166e63e8049190516162ba8b5904562aca2bac221042a2bc22a8c61f187912d6619822b15d1120ea3c8b5e890308cc10e82271579110681687ea87b34144086416b837205aa1e8c49520910a66507864a82fb3b940be8ed6849343c484682990901063e8d3815ba612441c4db414d9972231a014c30b2695002e9e1800b005205340ad818f04920bbe3038959121a026419381b9061621e405982f11296436a106c959253d063e9e1802902b6053432c83270372002c18584ff031e04442bd8601041a168c2d0837300b64b2c8ee420d91064b04164418f864e409436a876882b705340ea93c3061600a432c82bd279606e419381f7029a059400584ff02b602c4088857b0bea168c1dc873b05e2133417784951361056e1858659204a1da40ca818f143e49720a6d3c3001600a40a6820d04920c2c32c83d102b60f6402d415b837205b4509815a87b30c2c0dc83d10fbe3fb40a7870f1ef21afc9f543d182221c3c32c832703720c2c16486e303ea17ec30581e1243a0a1e21e820e8493196419390250ed2164c88293bc841b05349e180290cb206e4005830b1efa4f2c25a82bd041a0c2c0dc832703ee13fc088820f04920a1c24a847e850f120c02d82872751083615e830b037212d47be8327204a1da45038593031e092450783de829b) (ReplayFast.packedGroup 6 0x13ac284881f0f1a206c428805b0a02014c7ef93a3221e185c18280a91f5e4f4c80c828b0ade1c6c849804c860b443c43380df053a4acc44b8103013e4e72145d10f0d8213440c9848b082613ac28488210f0e20743ca881b0f7e140419b8093246239ac70987e1059e0b444a5828b0d8630420b4c23f06620acc0b442d99e861e5437f413f826e1ce4187927b03760cc411f931b028204fc31880ef253221144334169a2c614c437881691f850afe2c7846684fb0c3c0dc83c326e1016ea4c805a84f70bb4171827a82e31df493d40d591fa10fa030c2bb02c222ac006911f0efa46fa02dd3c300b60182062c0e724c1018602980610146031404980d5057e38ea06ac4d10bde1e5440e828911a63232062c09308260354062874f0609035620984d10bde03163ca881d11a6256a030c41309a2064c275848b0a1220743ca80d500c203141fb8e1302e23f7415f8aad0d6a04220b8c23104322e42062c81d0f2a0ca4029850304fa224c0c680c480c3035426881930916104c2758509103e1e3440e879510361efc030817105b20c541859231059e0b449ea934b14cd0c56185934b15550b66038810301ce08c4614417189a2122c20984eb0a1220743ca881b0f7e05c49189341059e0b449ea8ba680c3018406a84d10326122c20984eb0a1220743ca805305b21b5473542d989a2064c245841309d6142440e87950616140c13e93cb112509f69a0823117cd035626881930916104c2758509103e1e3440e87950616014c281832901aa229c4a89457112601c408180e726822e9a06ad40100c313440c9848b082613ac284881d0f2a206c3df806101aa48c470982cf05a24f5461640d583261344245841309d6142440e8795029e0316709891880db1b4c404405b80da104c13e805b01460312069c30d09de122c285881f0ef61b14a29870c818b0ca424584d109de142c40d8f412276024c8e2881d0f2a48c41679167061a390c72480c528ae4f2c57140c58732373c0388fdd146d01b6209827d00b6014c26884ef0916142c40d8f41227620743ca86b9246239ac1f891c5059e03445729167096e031202dc41304fa0c5402d832909d206e416c84ef0916134428388210f0e20743f98795103620147a08503012648c4735893b059e034c06a875b0eb2185c2be9025084202a405880b30af6030c2ef807100da03dc8ea83cb079212cc1d7855b08d23b441b787790fd2246c3b644e984fa016c18a84ef09161344283881b1e8244ec40e879509d248c416791670f92144c7ee8b4a8f933f7461244e984fa016c18a84ef09161344283881d0f2a206c7a092311cd624ec16780d122ce13a43e485131fba2cea3e4cfdd17c51ec608580d10e031aec4294315882609f4277848b09a2141c40d8f412276016c38087c9062a0fdc3d847c989a20fc4613851316991c06277827d09161344283881b10a23d0440e805b029e13bc26883f112762f943808bcc80b7104ca00827d0652016c3e4420b8372459c40a82cf0c2e0e7410585df0af51f26277848b09a2141c40d8f4122760c544a887b187e224ec5d2431590363d0489d881d0f2a48c41f882cf22ce30aa02dc30b062a06e43ef86290c02168c2d0816d00b518a60dc830b12b215ec148937c862b0c5413e44e783ce079417681bb027203bc154431589de122c2688507103a206c7a088a70f2a48c41f882cf22ce24c213ec0530326028c18a84e7103a1e540c98163082609f47ee84ef0df639448e2862884fb104c721819302c60c349e5827d1b9e0e647249007091e21a213ed23b1079042609b8a03021209f2380c731075a18747b683f908c21f1a2fdc68d1281101662386c517ed0efe0738eb885ef4d6444f85fd0be215fa0e6cb5b18b2454461f40c589a20314469881d0f2a48ec3d893f90a962caa062c7c9196102de17b82f51591014e02993c2812b453c5d4405380a6007c04a800b039a031405b8c7d160a49a4641830d28b2089454240b780a6073406280b7134613bc26a850d103a1e5440d8f410016471421b8af912e6505c56d40b7839a03140058aff238e3182029c095018a073402983bf0016140c26a84170bf6108420284ed1e6e20741158795082e10dc1848231145e0af405b8175160502de580848f0f2a528c8c8868d027a457c05b8241041e397a1dfc00b18c213b43804053839a031426a88610016101427784170a1a20743ca881b1e82002c7b686c104560efc029843690c313bc0058700909b470457f470198f21c8457f46d581a213a635d88428763150c5db41cd876202544ee8995012a002c36a862309aa0fdc1d880c5039a3f7427441cd881a002c26a80c515f22edc5fe9209046e0734a3146d5876202544ee8995001613bc1d880c5081a2be43908c6289d31cc45818c0717820c0c27443b18762025406289dd00161b5458291c718c91b561fb84d5001613bc286881d0f2a1c021d8c09513ba0ec42fdc00b018a2c144e884d512f10ec61d884ef0016031426a85fb029e1b522fdc5fb103a1e5426a8701a38a10da37ad14f177d1b568e283bf96020efc56d45fb8a1a143c2698a0c8aeb13948f68410818b03142fd8575134517ee00583b9018a15d64ee8094818b526406289a3018a002c1dcc0a30a06108445e40c58826031420080c5001617ec26883b10da9031600585fb0772)))) (q (q (ReplayFast.packedGroup 6 0x57c61c802b046631f20afc1cf00a6016c0248c6f02be3024073848b09d61354469881d103e0ca43ca878d0ef6453c5e1926123922a1458282bd031a3204084c5fb0211073e029805b009231bc0af8c090056320c269843f103a3d0c2cd8b05103e1e343ca80e709161f5c42e9191241a09dc34680d10116177c5e19265018a2a120afc04900b6014c015815f061a1cdc1928c6f09aa234c40e8795229e09e45e1415f80a6016c0248c6f1906134c21f881d0f2a3d0c3eb885d229e1a34068884317850126015815f0092016c029838101a6300c1198bee81a7122c27783210da601b4254923c8093073c069815f00921cdc015832f04160c4411f927b056a075a105c05b09aa10fc40d881d104e3d043ca8781012a518418e8bbd22d22eda069c15f0092016c029874f09aa10fc0698f8f0129073e0af802b00b6014c6348c3109aa0d2c62e415f80923f74029805b005601240af81cf0416135402d843f10363d0489d8c050d8a3db41c4420b98060e4c63c41cf97fe13544b481ce82bf057c024802b1fba135402d820b06520c3439b822304f30ac411f927b03af4b4c35d85d504f2075c7a34223887e206c7a0881d0f2a1bd436284171eda0ec2105c4d511a620743ca914f029e2ef20afc05300b601240af81cf9fba31aa0afc4ef24aa053c5dc404989aa014c02d802b02c610fc40d8f41227620747a187950916073c105804917de057c601420b98f630dc8a78511125e08a41178bc101a231fc581828b150501267a187950416155c024815f012a2d44574823f04020c3c00082d8841730cc17c892f10ca0a344b88c79177a2bfc34680d4839f014c02d802b02c610fc40d8f41227620747a18795039e301c6019191102648342ab808b15b6177c7c58b42839f016c015805302c610fc40e8795039e453c0a78bc0839f0ca402d843f103a3d0c40d8f41039e155c024820b04460c242be42239e86016c0e780490f2a10dc1858f7307a5082e21f881d0a9610fc40e879510363d0424584ef0dea10dc92a820b1661073e3ca884d229e0c2c2908bbc82bf0c747bb865322dd01b689d80e700d9034e069848b087e057c41386c50f0251845df40d3977231ac17a894e80571354029805b01a6073c17c828f091610fc40e88270f2a1e04288914f26ba03440158bc3181251ac35d8b0510a60acc1118a848aa71c04602428f98de0c744c9874f1771073e17c828f09d610fc40e88270f2a3d0c3c09451229e4d742ad8c83178630247bb857f1902154c0e78b048aff4d74604823f011600543d381cf04fa2c122adc48b0055154e35a80d4851f26646378c6d09de0c744978865051e2ffc41c89bb27e6013c3e785530b9a3d04a3b86cd0da21a7a147c92f18d621945dc86b501aa2bec16b8f4128ee1b0414684870b860a3a146d24b073a20743ca889a81a71354069857f00b610fc40e8795051a1d3c7ee8094851b15fc21f881d1e861e5440d8f4101a6016c14688d7187230dc89d87d717de1a3406a855a8bdf024456d4593a3822c0a146c57f087e20743ca881b1e82034c02d8095229e2f0c5e0913b1732229c2c940d380b615fc069874f01a610fc40d881d1e821e547a1828d187230d461b937f232248345a8808b0bbe439c2add27515d10ffe0df8022851b10fc40f877b0f1a20747a1879510361efc7a0848b0ab63204641885d0fae034434688431812039c3648103051a1c440358151030e16741ff8df68ab73d0c3ca913b0ab6459c9bf82cf02160434068808b0bde053c60345ef873a1f5c2ef868d10862d0c873927515b5156e1848c7f0a423012069c5ef087e20743ca86f5012a034c2ad45ef887e206c40e8f410f2a3d0c37a914f17862f049bf83071752453c0868bc11662022c90685df1f16164e93a84368aff016c0298c6f1862014c02d85030afe31ac7ee80f48aff13bc24791cf24aa142c5ff8bb9103a08fc158830922be1d3c636457d856a1aba2add14f17850f0e06b91768387029c3199241221e0cdc39c867f0d0e141417881c325460f0a283c30b274513a638b865084c30c8c3ae40d5861e0cbc15a823f22fa4d4413c931b0d6609842bf80d489a3039c49944b789462792259c233193111a61198b8e887f13ac476441385f623620b4c31302d10ee6189823f027e2352032c33700c905a611f931b02d10c56187927a85171ad4417405ba786016c280805305160c544c2816309d6122c26884130a1220743ca833712a21ae21d7c22b15e50dbe578928f18790c569e1805b0a02261402d850105160c5419b8053075e0ee49208fdf0c6e18cc887836f0612020e233808303860f0e959886687730a2c20983b8875f016c280828b075e0c52010d2130c8a164c01043af8d860dbe268848b082613ac3778508862b014c4c2816280cb0194433428ba786016c32d81930916016c28084130a060a2c9208421062a201c32c871b1e390c56185805b0516224411a85032482108426881930916104c2758509103e1e344108787103a1fcc3ca881b0a020cdc18a81b90f7e024c9188e6b1c264d043f082cf06de4efc10681cb0206177c76880710ab60f221b7cba527aa2fa218ac4d10326122c20984eb0a12207c3c688210f0e20743ca8501066e053c5c280931cd6384c9a087e124c22962182c30b027e0ac4800428b861613440c9848b0826) (ReplayFast.packedGroup 6 0x2eac4318bb48bd30b4c84c929887d7138c3ca8f4310ba46443eb920d01a2022c34685df07d6176626384528baf039c364846a8aeb4644906808b119d114e271835f08a50d463ca85d681070d4488793c30106002c053858f012a0c242ba850705621bf4342934b0502042430b85010e7200540c984e3099a0eac2ec43fd87fa1fec44545d98c0e13ac10c84d5087e206c40e88510f2a0ff42eb8a8e87fb103405783fc8baf0c1c14e4083810600522c9d10f014e18cc46f83090a020cdc39c85d88107443c28080950e72029c04185932426175c42787708107443c0538501012a0c2419b87390c66053c04188df0bb34df4271884f08521af41b392d520de114a2cdc41b25b9020e2c783370105164e01085d911f515fe8e489428afb103405793b68aeb0cdc053910f2426163c0de84668aa318bc2a84547880a242a282c21516591226244850482470c8c26a923d22de1b2c3678625024512fe3108c42853b138c1a9835f25ee131c14e845286a352641a8874f005612fc26a8289103a1e5443182150a8e140c08d8607005221ac10c8aac8a8f1354144881d1e861e54597830723221d0c04585df25ed12fe26a8289103e1e3440e8f430f2a218c10a86430326122c110857486a30d44015412389de1354285881d0f2a4724709812286a352641a885470afa0eec28184bf0916064c07a82150afd12fe191864d09aa45bc90286250c56164c0c984ef09aa142c40e8f430f2a472425f83070e8219e4091459389aa0c8c8b7862b0c4a481436286cb09de19348e481231882235c64e412389de1354285881d1e8645bc3988307073a1d0409188008afb310c99e8ca10b26122c2be4593a67a328428189cb01e915f618484eb11a6472440e881f16221e3442082b1057a304c0628a9086a31d3c2be850306a2164c24580f509aa14fc4e58c988b2713bc8e443518afa140c1a8848b032603d42bfc9cb161d0d4619184ef09aa45bc285861f103630f464c8b0b1e820c24005819326fe0d422bec221193515d662a8b29198e0c1c8c8885d0e821d0c04580d10d1a177c421926518520314554456980b62f022adcb9122762d22173c703122e1b24573410985ce0422074c0e908790abe1578c9e86a313543178351192e10fc069881d0afa303a2a9c4a30ff9152e8e38b328a8f180c96945319582471c5bb4521881a2f22288cbcb11ce2fa2282c6c52479139e0189036897f472c58744bd8db6512225ccbed10c62f32227c6e120821c9431986370e2d10de11b831f0f090c6e1da93f685eb0b8480142238b1e0f7a003c00701b9086e17a8223067507261ef81c925fd082e272821a8213082c18880a7063618dc08443ef8bae12fa1c9c0e70725009e06b802702010f4e42b8710878713d434743b988521c1a1d8c59f11610e4e06b848d25e21b2427880278092009c3c44389876a10d21adc3e907d60da41db802286971a9c4c043318262298218dc8870e950b662148574853b03448a3428f86220772146c4dd089d0a2e2db86010ce909e6278881084ef0c1c4244043826e3d7450183ef008508be252841f215908a60dc832706161cdc30288ef0a0a4e2c2bd86e30d3a4fd4148892884473d6412c410f89b217a404b923b225a043a10dc3130ea24b4c9fa41d78626182446541cf859a251c16541c383720cb44b0416989e2058a0afc5b707bd042688781c30df901261e1914e804f12a43c14015803a1d3c9e1850300a603d4245801d002a00ac02d84d5087e207440f87950f1a1dec0248027018a164c541856f057a042463f409586562542013c50300a603d426a843f103a1e548c8805b002a007402480e7103e1e3424580268093135421f881d1e861e5424584eb180e47248c8885d241a1f5c56d808b01a2177c3468f8b24ca2d0c10c8a5c803b005402d8053009200741c04049809200ac280815e8093016c00a802b00a6140c07a811b09aa10fc40e879500921bd440f878d091613ac1348b9901ce49848e48a4d0ade10da024c4d5087e207c3c6881d0f2a122c275925517322f040739191004f02f4081401d891613ac1348b991752135417c89a0802b00ac02d8053009202541058739062249ec11f927d066213540e784eb11a620743ca802705f214440688169002a0c6c00e822f04520ee451782b303ad0076188927b047e2d9c9b881d7003a0acc53f41698506154c63c82b3045e2a02013c81d0f2a135410580270e720c4493d823f02d22ba4181810b01a24b4c35d85d5268a184a0b4c027041630cc11f83310e724dc40b48b51043629a2105c4bd014e443c31b86eb0c62151c32041cf8702009e39c831124f6009c158910f0bb21bc431885310c8215a49754095809200ac280805b00a6057c04a418d897a029c88786310c6e17f425c4095a4fa13540c684eb087e20743ca80950dea453c17c801506362cc49208233177906365dc8c6b24aa13b462e415f930a00aa024d3c309aa00ac02d805302c610fc40e8049047e0ac426a83090f2a457c2838592809300ac26a805300b6058c21f881d1e861e54198914f17824644906808b0bbe01245de835b06163e2c1e9821b149a0adc27381e724161bac378871c80931e5402492751591012688785011fbe18cc31892410f2a4644045850724160adc14e908d13b2050c526886727823cca015c04900b6)) (q (ReplayFast.packedGroup 6 0x43413140f5a7860c24126800108520ccc9de80eb01e213fc24a80f527d604344bd905b0d520f7c13382ac84c70364011424b86120d22095c2051ef63de42c8812a82af055c9fb418f837e3e12086c42922b1042620b8b29238e326a07ac1b704c64faa062c5c50e55025633886730b5a14e200ec3090039016e7ce847a80434cf400a401d857a4e8a000c0010042007402d8b30803b000401080951672105c00e8b3f09de031407a8b3d09a63b742868aaf103a064c3ca848b2946217434680d1250d03d604a800100422ce400e8b3f09de105c38791c5155d031600080211676000401080951672105ca4d881b1e82123c00e8b3f09de47245578193102a1874599401d8002008404a8b392786140408e8b3d018a00749348aae818b0004010809516724f0c280811d167a134c20b8b3b293620743ca8f43241a1f5c18380298646042a010d3c3012a000446b80210056008407a818f021a063c084881f0f1a206c7a0881d03260c241a78029018a08fc158915f171e08c452340c58ab603140698231147503165a780c51491063e247848b16fd043607a83090212206c40e8f410f2a043426a91cb15860d0c55c823f0562459c8af82cf0f622b02086d1cb157d0426287841711a62df207ac74f0219008600a85010a06047408680f50212063c24584eb0a02047439c830906522e4c469881b103e20143c6877b04962d3411f830526361af401089008497138c2eb92f11282108c068868d0bb21332084c50301ea04240c7c4d3087e1d8440e410d8016272c084cb8f1726063c5604095821a140400093c3012a2ccc00a84ed081a135408e8b3d060e042459d848f0a12471ca51881d155e1a343ca8607053904260008501023a2cf418384d5166613b47ef86330c6e21fc32b8717166a17fc2458509103a1e5414e40958a06005404a8309021214047ef8637221e0cdc12580f508ce122c2fb86070a0e00a4158828106a2291c5a680c51f9a234a1a8c01509a610fc1a8881c8497002c2c9410d80024f0c086802b267a2cf426983ab166a092c21f43ab8002002c2a58aae821b00ac281933d11ae0eac07a84eb07d62e5c5c9848b09aa234c8e48489103a2b0416787950c0e216408643eb89a6140c99e83ab01ea235c21f881d0f2a21b4269843f103a3d0c3ca848b09d621743eb80d10d1a210c8e4834287574cf446b800b13962e5c5c9862715810d0e5618abf12d22ac214ac05b1779069629b9422829313fc4274123891e2b4a041c6c50da62e8a00dc4eb17c60a5456840018036020c0008193002a1c3c469881d1e861e54091822117c9048e33b8014803b0c2c28091991fce201c28083370e724a840de84268003020c000801b032600549e1870f11a6122c27585010e7217cc7ef86170c6e443c3608517003a0054303848b103e1dec388859d1fd100765f48bcb0a2213541fe881d09c608641d5920b11ea04ec52b401b8106052400080150a02020c00e93c31fbe18cc30b910f0d82048c00d883b02fb17fc2cd41239fbe185c08e873909aa048c5698acb091e13b41fe83ab109d048e8e389cb1799007604194990002048c2808503003a05f422b84eb091606948cc8807014e1b0430b801a834b4724563417d82fa260c43f8bac82fb03d400f8ac7175e49a45d941238106000428083370e72140c43f8657014e49f4295852d0c2e411408d86c10037140c00e811d01ea13ac245817309a610fc40d91c915962b14073857c8003020ca4c80010036064c09181a502f90c8e8ca9190834b0c8c0d2833f89aa14fa0d2c1a517c5048e0c9802b02462ed499e88d317da092e40e841b07d5048e191824b06461934015848b267a06940918be884972ec40d2c4d50911063e20b86e72395006e00080830036060e56b91c7179d006e2778863003505ce8e48ad480372b2c3908bca8003020c000801b02e61c3c01541738972134c0ad817310c605f61108be682e72f3c2898bc882b7105c290401ba932020c2fe8fdd00350526110821515a1006e04194990bfa0524161801a8293020c00084b9029217240bd84d30c8e00aca4c85fd06521c0c281937d05c2056c0d684a300ea1ca40b986c1204e05f49b4848b01e9056e81d84a30e5646ec0ad417d9e563c7479492050caa2f9a0b9c0830a060e441c281730916138c07a91db0d6203720b9cf151e523b5c3d08f1882b71ca439583a504ea0ddc0f941498106006e10c801a8003000428b802a8003526404185fd00024cf40154147834a00d4957401b842a28aa000c083293217f400082c304321882000c503000203d424584a31df90006a4c80830bfa0ca402986b102fa121c0a380091f5e0d0c98482c3067e056c310801b0f6a092c00081830b86106c50b89de8003000487e8148828f05f42439499010617f40c78625058605cc9e08146831f13fca4c80830bfa0ca408b862505861e6c0ad8147828e18840c1c5c326c105f6a4c80830bfa0ca40c78faf06860b0c0ad86210306434c24e817c8307125c0c143439f5e526404185fd068601d4256803b13f50d0ea4c80830bfa0ca40ad86210686434c2e182fc86870d0c88e89f8831f526404185fd031e189415c82c3234e4f0428c418f89fe526404185fd0652045c984862505861e6c0c78519828e188428c8df08c4b014c24e86e48c43293c4318a5a8bfb) (q (ReplayFast.packedGroup 6 0x83c4f7802284db1354452850a84272b1433d8a2a83f308cc554416b83720cb444185a100b706e419688831efe05b40b585a303c50006005800100b600ac0fc82690326058c4e5853083f307e47ee81f90042084c277805b000209b42028193112a00040fc802111fe084a136d25516e9084e02d800100162de45c884d5111907e600082ed04e6016c0008b5309aa455c3ca881d051104765ac861d16a5016e000824d001609b4015886304260ca4149802100b6121c24581630d62047421480cf2856160a08ec48b02c6123c00583ff0055016e109829300420ca41368863001600ac000833f04d2058c27f8429092e369c8f5884f00b60ed477289bf130e044408e8e6703f23caa19fc4ef04d249548e4819316190a4e109826d09de00044529243090e123c1498fdd07ee134c140c2810a190a4e431833f192d084e1368863001600ac277800104262294921848b091e0ff4139c27328c1084e109848b0525084e000826d09de218c200800b0056142c28784d3082e278464c870f04262c2a200c81b104e3d043c0855728c230f21fecc3b187e10044e58c4087ef218c19f8c9884db0004005802b04da1cfc134842684db002c015800105da09b499e826906f7064c1bd426d85da002c00083f7198e13548ab84170f2a150c40e826c87ef0bb4000800b1fba0fdc1348193114a143c247850487ef002c4c6437b965e471c65042ed880a002c0c982ec86b31034650429383261102136c00b04da3f746508f37198d09b60058c9f1e6e331211dc92d216d080e5fa93391805056e1138ad0823b213c24b83b520ea16448224029a6c229a200fc22b15e9002e9e1837b003e002c0ad811d07ee00a20adc6ab005104761fe811d003e0dec0ad85010372002c185832b0e72058c275823b0ade201c053865909aa48cc38c820305261434799881d1ee6296211dc37b023a007c005816309d60ff40ad830b09aa143440e881f0f1a1dec00a8f73061622445f28be9047616fc5d292f112820344346845284772e141188a5880530c2c44881b9267e1ce488789630cb1007e21f8501008a04741bd83fd0052007c7f380a702c613540ad869b09d614341ac881d002a24843ca85df04da08ea014c045023a0ff400a815b09aa0d6423d926915a62b2ca4d8307091e13b440e8fa129461e54014447b808a2f248e38ad086b3011456a91c7179904762808359023a00521acc359003e09a40b1435986b211ae134819286b300541fe826902c6272c1ac827f84fe2caa1acc48f0c92105c1ac423b86ce4644045823a84971034125437b86f610fe4c1801486b3330c1ac8c9886f700541bd8405084f272c0b1437b80020ff4202819302c6007c26a91570f2a2074144837b082e526c64e440b891e2f8a1fec02107fa490400f8163080b09a400043fd80424904000910f0d82135413481630326014c8ab8795103a0ff414483ff939632721fec0010d2a49542768b0f042a2dda1f9c09315d10fae27287490d6e1a942e3859887cf04ac35193ea85d7106c2e184a306be1ef417543c1a28248ca1d5c421135249ba11dc23b094652b21bdcb27042a2e3a132c1e303ca15c40dd803d07b6027a0afd24124fa209432b85b70a023f9c0538633221e163c1618265277606ac0af83990e521cac2b685e086d30d8c956415f8ce219d4319815e860b0c1462c86c917f50d6e169910e86a30a2c32b43498aa212fa1a1cbaf000a2e82191c60504150c6e03183a086131d4c2a3406d89e601b2182c45708090bb6a3a8482832f198c0cb4229a67a08a2173c001166d0af61f98f9485630c4c2ee42ad89ea0f0214ec73b115d0a1e201850d103a1e547a1857504ed0a06201835d134509fe8e38c9c84db1a24053426786ce1a6a085d1c30215098e205861d06f5094611f92528497105c64b4243987244ec5f7420d812617ba104c6c514cd07fe3ab88b683eb128c9f440458a06046c022824d07ee00020abc31123f1052e7dc9082828b383c6f584651c0d03d61138a34808b005407a824d0002011492085030236053c22b86fb049a0004121812b8836176c29c859b0abd04361ff93dc808b0934000804504964f0a080c5b50b820f7a032c47702560822022d3c301ea115c126800106660c240328115008a3f7c88781ff0c7e119a022c309049a0004199806502220d0402281b9041a07d40f0824d0002005404d8286808b1d3c184824d00020ccc032811101660d040a7843d008a083a07bc6c505cd011607a84eb091615fc00a80f50916036c21e84570df60934000850f01ee098c1b484e301b6040402283e706b60c6c2d4410181b60ccc136825b028a45cc82d861080cb0c24126800106660d040a780f508ae043439c85011fbe443c43380650c7e1b0495d80df112e4dc4140814b04fe0344245810109d61e243c68805103e11ac254850a821b0054126800106660c241a0810d0372083430592c1127d04363a7824d00020ccc0a780f5021a045c26184eb091615fc245824d0002143c40f878d04ce01ac9ec81051fde08ec068815704a1099e245850f13f6098e045881d0f2a206c7a084d523824644572913b165d043622b908f2566225c04e89fa81ef3cb47488f1d1d76119407b899c80cb0bb411f806481eb03d4029810c81eb03d4086c74f02c503d6126800101ea02c40598495036e) (ReplayFast.packedGroup 6 0x3c305813b06ce15c4905859d07a512261f38119175e1b7c3e8801706863fb45f3400180022512241c001256111ee000933688db00047cb446b80022aea229c001171111060008cbc887f000463a4433800231ca213c0010921105e0008b46881b00045cf440b80023002202c001183d10060008c2087ff000461143fd80022b3a1fbc00117750fc60008bd087cf00045ed43df80022f721d7c00117bd0eae0008be0873b000456f439980022c821bdc00116110d660008afc867f000458e433180022c7a17ac00114a50bb60008a4085cb000451942a78002298214ac00114dd0a4e0008aa0851300045514287800229f2140c001153d09fe0008c9284e70004606426d80022a22131c00116c9092e0008b70847b00045c341ed800231c20edc001178d06ce0008c908347000463b419d800233020cdc001197d06260008b8a82e700045914165860623820acc46d0ba621c209cc093186d032e24f8450806b062c0c48cdc801f07140bd8161117650ec04f8165036604e40cd80cb001e00d40f281a7141240142b2839907220e1429783ab033a40142a48a091f6615942e882e103da0a0c0b981630346076c11e901302b21e7c3ed848d0e6a488473a8ff11da908f6772845d1d361e8c74941db83b6056476f8e7901f23a720edc48d1e31068e0d181db047a3c2a0edd0130f3e1f6c125845d03b639ba125cf1324423b4a0edc45d20523aba0d1ce7b1d3e03e47714035819622eca1d8161013e059409c81b3006a04ec0ce82f50346083a0cec0b101dd003ea1d8161013e05940d9803505c20cb44ec823b03ca067481782a7001e03cc3f640cb917650ec0aa809f02ca06cc17281610272066c1078421019614520cdc1612876027c0b28139036600d418582e511760554058820f01de0bd40cd81db0276068c065811520f2046a0cdd43b013e05940d98161027222ec05880ef05ea163c1709253061606840cd81e5200a3ecc2b381730f7a127c08d4139827201d40ed40359176058415d85c9006a003211ece851e36488c76741db849607920d1c58f086620c434d86f682cb027c0dc943b1176058419681650c6a05dc2d088830616055410981110236045417a84dd11e905de300823c813f22eca1d809f061e076c0b09023034e068c0bb826284d30eb420487a3078d098e15d802b203200e401e82e502aa1704131849f08a23dec35f426389f21a6c26e934682ef027c0ed88bb00fa05849089364813f22ec03e81b902ee05ac0f1803b013d05ae300816a82ef50ec45d8161037201f4008869d203248440bb8139049740142ae81a6836706e40d98f68848b3cac3f68f2c8477157480242138e761cf41ef4135826a443a0c9c5bd0326170c2e489d28327064c19a910c83271b5c8d740838002020c5a3418380024f320b9c33513aa1bcc2d540d381a60ebc628412380024b6208ec00116ad042e000887a821325d405d80c11ba9034e11982271649026e9cb874080f3000403c40838002308c60683b318010116000804480a7000435040518bce1794574404586622b7a020c001192900ae00080508043154408e4015a8be215442b8f410f7246343ac4001808a0002005c1b9061e09f43bc81e0800300049e183390016014c3fb400b81060004005802b060e005424588d3073a20742ef801b8f2a21aa000c08309de006c9e1801500820004005802b004205cc245848f02c60f9c5f4408380360104005818280374f0c00d808300824f0c00a80010452064c2b480d30c0e02645d24083a786005400082290082002c00d8bec802b010400a808309de026c085829515a2472424381088217026c041801507e213bc2698041082e49a42868921159220742ef87951e8621748c8862d0fad026e00a801b2785020e9e180150082002c5f3926915ae006e0c9848b05d90056020800109aa4f0c11d84ef002a2f944828ad50326122c0698ba5179a098c3608231213e296200ac23b09de4f0c0208fdd002a006c09189050815006e11d93c31fba005400d84ef09aa010400091c90a16042c5688ad3103625a47a08ac5046203cc109401b89de1354020845700362414a488ad30d8a098c5654015a7860c347ee823b09de135402080010326005404d860d0916020c7b4850b247a022c2d3423ba7861354020800100162f9c5f6823b082e3f74015850f12f22fac40f8ad70ef6026c1228ba68477002c5f6802b0916123c5ec88e917d5042e8e48acc8213138c26a835f050e0d72020c2690212042c11d80150496135427784870002122c0b1826d22ae035c3ca879d26262074437868d0a1a483420185df09c610a402086710c6a26fa136c4d522ae1e5440e8280849713bc000848b02c60f9c26a91570f2a207414489cd0a1908ee0848269002a08ec24584268477002c245837a821704241348015091e122c0c98163139609fa084d3c31fba4f0c134802109aa04242779157091e1e5440e824b0a190426005846b05fe122c00a810909da254a084c4d5001608ec0db80d10212042a11dc00b1636241411d426984da09cc134829285db00040c9830b0db24912134c26902c6014e4e580528527002c1ac86488133256404c427384e609b6277826c84e7002c9e1846b0c9200840844245801600ac0c985fb1ec9026e39b860d01330cb40dc830b1f160bc404d8099048a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c4270822e85ef0bdc7ee811a8783039c1c043bda94a429c08d42f789420bda18ac4f30629026e04d8079077a103204dc3bd01350c9e27f849507a24fac2ca8954813701e41d58079064e06c4183809b03b6451443a87952462272c1fb409b80f20c1c26d832107e2459c073848d013621d4481806d0d1a1e547a180d1084648c48c8920d07ee022c2ef84e320fe176497243bda2ea06c4193c64d00550b7633c85cd0da2200a13bc0632131084627886f8832f114c1cc821105250116022840c806b06e4193830b025e078c4ae81ab032e1a7400893dd204600d417887e30779048e21982770335021e04382f08217048c085420d812602441ac41b18362046a0fdc6d3203e0b4418441b180560834200832900f20ebc16e873924821404053910f04fe114c30b81fb035e06c41cc830b07820bc20fdc40108a60c7c057823705fe035ca3d812f07d6041c3c987b310a21f1410a81fb09620e6423d88c903aa10fa1f5c08b0126024421f934907310b760158079075e08dc17f80d7033a10bc19083eb08a610dc16e877f020e39ac0458091087e24341cc4437805601e40d7827f086e024425c830b073110de0d783af05fe035c083848b0f3204bc3fa8437038e0e6221bc30b0356078c21f85df19750fae0ce8321085e08dc17f80d700560fac1cc830b086e06bc25c810709161e4c0978851035610fc4fb827e89730e64045809303ce11b421f443785fe08dc217819d06420fac1cc82dd086e1dfc09781071cd6022c9a4843e87d702440d89412841b1d3c10642a79f1209c2106c02b280200ac99e84b9081610341ce820d268213643cc87f504e64a3411282150bbe0a9c1f58416897300ac99e84b907fa0d649a0809309b21e643cb87f50f7609c434694a50bbe4a341bd44b9805612e425f84c3844a0bd225fd33d07ee48ec3cc87f509b24cf41fb809103b64a3410a85df07d60b9a25cc30301225042196c32d056e12e417083408973044415b925287df0eb420483c6811306fc8ec8089040a3de47bd83ee80cb052c03240f781ee245a256c4d7102e1f6419844a785260b942bb8286893738cc71480fb1b910fce04883f28903069c0d6829b24690cf62d8833c88cf3b2474a80fb1bdd114624981eb1bce45820c4c21903110d0e10a8342885f1cc4397819c88230d944da842f08a10d26159858085b33a9c6fe80fb1de904fe25283a6804304fc0108c5484f7242477842098d9208220f6c289052a0a4c26d884683272dd430e8b94827f00841a48b5e813f010c619811903d9010e0f68043013e31ec09f8c7902b320fc24d84e10852212a09fc09f18f607b4021813f18fa0c7400b87cf1e8205648c184a71326211c4ab810282b307b436086c711ba03cc601413f813e31ec02181ed01931384249842908220b640ac8706813f010c0f686df0fa2005c41c8c7d1fda300a021c13f18f231a40648c7d063a064c63d8865020608b41138a7f15fe0b0410e8c4f00862d9c43a809f2276300a0c9c13f18f207b441f810311d624dc57f40c9827e31e463481ed101e443c60186c10632039c26e8193020624cc26d822718f6032457f4193827e31e40f6819325da0b041168a7e827f31a44668c7d066e12343818339014e443c2c786c10902009c081874f18f6240c8cd822701a21a3457f813f061e119c9f0873304f512064668c7d221e029c2c781ed066e1ce40738c030902149c63d9175020608fc32f4481844e2bfa19fc865020506f627c82e9037206f44d6910c862b1b14184c31d10f9009e01384a7009104fe39c813f27c20c5215ac48d004d063e270882c82cf1ad47a2413d86120c1462540e9894a10642a2400d962a12b425c833f097e2bc4261880f165213cc1168a35056a08fc0b3833f107e2c9c25f8af1101e2ca435a80e9027a008c00691830d82228c240400d897e2bc417d88750f2a48c48c88aff01161204006818e89870cfc25f8af10206203c5948865164e1ab41168a3505764cba25fc119067d12e619f84b902322bc225cc4b90f2a1f440028ae089732b8418c82f9067e2c5425f8b27107e040c25c80e701ae20a408387c3017a1e3c07f44bf90ba12fc06b8102897f21740688e1315fe1ad494344b98d821b4c8878b28895b128419f449789261cb2128c2b304a11246198813107bd123e08881f28917035ca2e9374891345d403c82e687cf1234a2f43d3842613321b3c1a302e601043e6819c86870864172427783660ecc11e4267914e046a0d5c30b2675061e2b085670ce9056e170938c808f065402341518e6e0c4493d85d525a5040e1f3815102062f940c38bbd0e1e056a0c3c3e702062f9404984d9024a2f9c19b829f02b5040e1f38119175e061c5d08319020623e45de41038206087459c410387ce061c5d084db0632040c25084dd09122f4c41c804f291a1f3c3e885df01163d0413b913b08564cb45f38267014d061e08183e7101e2f9c0c383e7023222cc5d7418782060f9c4078be702322ebc18e822709122f4c279892b23061d6c36786cb009e203447c85cd1001040e1f3810302a304645d74103860e12245e98be3091a0ce41b38ba1058e0d0c18c80e70d921f4c34884cb0f1a05442ce810300d6061c0d58a5486cf136c2448bd3091a23345f3910f0d82527434686eb014e089c568873f043a08b459c8a550d36) (ReplayFast.packedGroup 6 0x54c052816b06b20b9493e806102e611ac4fb837a82d7006c06b811502a6029411782ff041a041c3ce886f0f263d040b593a110b6177c143932b0b8a185c0bc84a3089e058c3948061034613cc360826104c505ae117829302bb01840c140a5866210cc14080a527a211020a9c325041a028c03c870319e638dc223844308760004719848d02c613fc07983d1086e13344af9034822b028c106801b01ae0ae415b82e505020a1c05280010525017e00d828100021a5c14940018036035c18693cb0076193427291a90e9a17c421a85af1c4e15cc00d82ff01ae041c3cb87bb0d1a09643c684430892017c246800101e60dcc4aa405fa79204147228e3d0a9a017a086c225073100ee01d809881ef1224229403b914e0c2c01d810d01ee08f2086c03b267a006c8ba84530616006c8ba821927960a4a07bc21927960a0204cc30b0036035c0a994970f2e1e3407b85df0bea1814300815d021a1f7c2d1811502d604149e4806b01320adc0e4416b890e12340b183732449057607b86050bbe006c06b8153292e1e5c3c688a701be03cc0b1815d0866087c220415d891a1eba086c0f70c0a177c00d803b06160574038810d27960266143809928120a4a086c8a7021a0adc140415d837603dc30285df0036035c0a994970f2e1e343cc87f50076229c082815d0866024c65d81b282bb121c246816b02c503de00d80d702a6525c3cb878d00760c2c19280f7022a057406f806703760414243848d02d650040b1416b89fe4c2405a806322c1054e26784db09b2054a0aec01b01ae510407f878b0f2a525c9a084cf02a7054c21f4115914e00ec11e810d056e0864140410d914e141c09140f786164f2c03888a7038a006c17f80d705020a1c26c809326821e643cb87f50f76026412c87a307de09b204cc69728020a4a033c95928de078a01dc30b064a006c06b8079037208a403387df0132016c4ac81e300760bc40978071046a518c26d829280b706e4300816b016224fa01dc1b906163e2c4ac81e30af64dec34e803b052203746ef401b80f2046c00d831700b603dc015810d05ce06e403382f500e2045204cc607013104560dc806700f208a41d781b9114e0c2c32c84fd13e6022c67392b50522177c177857a821b01e408d80f700b60c2c9e5821905e903de00d8079081a0c8418f83ab05ce0276920802a80b7006c03c802b00b61034190831f07564904173405b80f20ff4261805b05c601e41fe811b042a0b9c033c32d223d016e03c83fd02364f2c261401b80f2046c00d83af061a00ac32681b127960bd4112940107f9006e0158079013a0ff403383ab00b60b9c18381db09ea02bc317881107ee181c07b801b10e903de17391510755027603c805b042a0b9a033c0790a02016c1738307023600ac7ef81db0c2e18cc057821507fa019c1fb8e1301261024408879909e21e1c10c83f101860bd47f68a1d00d6171c4d3406780f2016c173821507fa01e408d802b0a023f7c31985070c0e106c88783510cea171c2dc86310591016e0158067023601e492083ab03b613d40dc830b06523dcc43a875b0eb2185c360913d040e02c402d809b081a0f7c89d893507e2044408a845503ee1212033c0790056019c92083aa80cf01e41fe84c300f20ff401592750f3a21bc3c98f410236136c18387530e86177c0ed84f50eb61d6430b86c1122a026c99583de80a7423c9e0811680330064029806709f61404193406780ce0f5c1f185ff0836176c29c8213268d014e03383d707c617fc27f80528033019c1f086070c06106c32683bb023206c44e5801880a7106c2ed84ed02550066a4392410c9a0ccc02986fb01ee057401884e7013a00640df91d9021a08143ea819503223bfc7758e5b0a6a3bc20aed2410746171c03c82c908f503dea4385db1f45019e20d80f702ba11dc03382d300c61da4a43406781ee057420d8333036e13ec033811704ee162c3354067866613ac033811121323ea20dbc0f702ba06dc193c4d508f5057607b89dd06ea106c2e3837d0236137c24c815d06c20dfc1f283b70ac60c9a1b0c49909be106c1b083a908de0f54239437d8c9a04644e581b086eb03dc4ee837508361154839847906fa0d8403c809b059227e4140436186e613fc26f84990e2605741d4894d06c20f5423a83d286fb11e407b89dd09fe106c1c3837d13b611fc06f864d08fa04640d8807901360a04a2183de88fb13fc926811a88f303dc4ee8479064d0b4e84c93851f4506de28082d30c9d03de89c81b708fa106c24a89fd02320b2c9ec86fb097604f4116822701ee28da24ad139036e01e4164924108f511f643c868303720b240b1936f0df610c41e7805301363aac073840488630ccc08893e6836f44e42188039036d10c61998431022203c4075810c886313fc4a68431092a11f2276c2131e9513ae95988970139138e8a780d72245135603c82c689a706cc8ba81da8923124414044cb9c7202fc77b44bf818202f471844bb9dee0304700402d805a079225cc9d7017602fc70d44b189ea013a23dc0531e1110de2668085022d10be0988292802b123436284f300290c260498cba85bb1a7493342db88523e7a0e8c2b303a1010e47c8042809f0c7417d885f009e203416d830905ba4fca200c2330126010a1f5c4bb29510bde6e6845f1b8d08be39f864d05ee)) (q (ReplayFast.packedGroup 6 0x29d439b80650372455446885270402082ca368a7114ee0b943048a6905fe220491880a90f260bbc10483c280cb226407a404380860f3c03140438466018c02d800b001203d455381b90a4e082c0fc860d063a010a031c05b0016042c14981b9064600aa02dc00b00121cfc02d806300f20bd4015918f01ae07b2031c05b0016002427d880f113203d40f8806314e2292c18384db266a453c1a8879d10de10642a9406384660cfc0fc405b8e7e002c004805b0702018c08d800b00124c2405980f309fe0194166849322c22374376804b20ee01dc0f7940d0752106420f82dd080238ea03bc37906ca0d7c80c81ba809713740258f4480cb002c004800381e64c2405880b309ba000a031d309016202cc079829514e613748ba8a4b000703b4001820f01b6476a02dc05b052a29cc0318a71266a1ffc1a840638012002c0318a2d052a27f453b86c50e7e1234048920909b60f642bb82d70bbe1e5c0db8f410ef6107440a86170cde16743884063865e06e48ba80191495016e08d82fb044e08cc005800900b603d419281b9062a2aa48ba88e30205016e17d832f00b60c5451b81b910ca006452b405b93fa0cbc51c8aab037245d452d801984020c3c960805b12b1002e24183cf03290026004811b083e065407a81b9001613ec19d400b8012046c20f819501ea06e400582c5061e00640f0825b04f9006600582c50596055c08d84a50012107c0ca80f503721064463833301664c1c01e8a0925ae081c7d983a510fe17a2005c0090236107c0ca80f50832006405980b10016231c80c8039091d0066004811b083e03d40ca841909f602c428d80190e6e23441898f950bf216fc89340198012046c20f8195016602c40888419003208cc116809f042e298a00cc11b0012147420f80f508320d4400c81f320ce024c24d4019883e10641cd81db21a20794504938705fa29c499a8a748013046c063801927fa20ac1c0931d00c601dc8398009006e01f4252806521260ccc05a80f50372002c0a582c513be09ec0cc90a91efd02d625285c3036a23da032c82b0032018c83990d127fa4c7427d811705be0ba419981e11451018e03182cb094a271a031c01900ae018c2528327044606540dc810880c720ac1c080c700c5006600c849900ca0b2c27b899680cb09ac2d940198b660e0405a82cb094a03e40ca80f50372044403280c1027e00640a283330295006605f80c100320bda09fc5890e32420c1d340658b6602d4165806501f312942e188f704ee0e9a032c0b50596129416283810b66031c0ca81b9022203e412e833326e201946c0834d074d02d62d980c7051602d42528260816b02d41c040c785a6031c19a81b9030e0b640a9813f05960c1209fc135027d0c160c3828b1df10b660c385b3093221fc165826b8516098608882d8830f0b4c063833503724e249c093c120ee00dc13080c713fa0b4c0dc8335267e4e249e08037030e4e0486888c703ca42cc24f92ac830f21fc09a84a52559031e27c88990329018e37d80631cc202ec77b40b58df6018c77b407d85960e0437d84cb00c7031c11683048033100c2d9807d05160d8424f82c50596006407a81950372018c13580db01b23cf480c802307c20c6a031c49f09ba0fac92440198d6a01f424f80190b86419ca55818728e5006624f858306be0e84031807d003202d2145c0c11c05088e2e188f711ca1ca414588b504450c9e514832701e90d8603c82c486a3027c1a1c23114d10cee19993e7022d0c9e47b88e50bb618d438b4325864a2a941168c50864b08cc1188a72830f19cc33a83eb030e1fac354828c82130ccc2188117271213ec03c82c502110c5e05181b912710bbe535823118790bb61a182ed044a11aa173c0790e7e08ac10a83fd073a0cc434b93fa833b066c1d58697033900f601e83db20310b965258233044e040c8aa8a2a85a703d44fe8a28832b274c0ca422b81ee08f207ac0f5045a08c41128af081eb03d41158233145903d607a8a70841329c4535861d14ed031e1048a650da62aaa03fc0c700721854011807f022641ba05bc359016e2c14119866913fa027a05bc0b7054b08cc04f40b786b20b4c3a780b7062a0a9457d42d38b0a2c0c1ac831d062a0cec57d86df0fa109ee456827b1dde119477d427b88ba09ea152c41f05490afe41992f6855f129426042a985664baa152c4990e3d025e04b85ed07950a4683d82910519088e33f82228523163c2b5428f857e1d92130c4dd23b506561308195044228f2130c19514e1095e17f941882a73ee40a9423b85fe122a11ac4f708a108a617f9374830713940c142078cc608ea0c7c18f00f107061478078810b02140e0401384261972003c013000d081601f91111315076e20c9022839316ec26641bf85824bb2076c0ed087906ee25f941e832b08b40ca41b7836e28bc1138a68836f08941168ae8832b08c410c8b58832709ac88841918326187c15741838d4a4a2a07cc9f5030603e407e8de883073a2473680fb1bc105e626c82a682a711dc8418204822b0adc34685c524d5029600d80d7041a028c0a98115014a388a0a9c32500360bfc06b820d020e1e7443787970f761e34051817b00e2468c07f825701be08d40a982b906623d8c0b5c0010731054e7118dc9054a0aa49ad90c6814b006c17f80d7041a041c3c98851022a) (q (ReplayFast.packedGroup 6 0x28c419933d07ba08ac73f832d0176394a021c0bf114e02fc02d802b138a0ae403082eb0085016e05f805b00560ae425e807905da002404a405b8056016c17640bf805602fc133811c812b171404a86750bfe16940a340bf80c2000a043c087039102d60b9828902620eaa059c66f005502c628e8efc815702ac57440ad8a5616f41b44087810e1332055c0b7160102661478762812f035c00d40778a023f7c319910f104a1ce4185832902fe21fc35886e921b632e419e817705e20f1401887910989019611f88a302c205c49a880751fc606a2031c2df20e1012e051820d0036193406b82ff020e1e4c3cc88510fea018c381804b05ce06c2031c2ed00c6098c125846b25ea025c11e4063842a0d641bd833113ee057c0b9404b80360294000869701ee08541cc4043823600663268019036200d41868042806b19340d882930076043200cc0090032170c33a85df00f200d4143826d05ea018c9a040358012006402585c30cea177c453807909b6006c91780350f32024c3fa928d005a01dc139404b801200642e186750bbe083495a401980ca00ec03c804b041a46443cc879d0fea21bc00c84ad06b1019603c82c926fa0c2c0324097845e19340d8815d0731020e139840b25ea0e72029c4db0036453c269809b0f321fd403385df061210ca00ec6331075002600e80090836107c08d840300a600ec051820d056e38ea02dc1150149014e00d809901ae0bfc10682ed020e1e643c3804305c60c3489e84a701521632021c099041a028c03c801b01ae3fec713800720ee02946e7807100bd007620f811b0836107c03c801b0012029c04d83290806014c18583410106177c00e8043012610ca021c30b06820b0c049803580f219340d884db0816010c1438237006a518a00ec30b0682029c04d80790c9a06c426d801d00b60b0c205804300ee0a1a041c66d1a0a1d1202dc30b0682029c04d80790c9a06c426d801d0586016c3fc928d04e600b41368077806a08ea02dc64d00ee06c2029c41b083e006c00480a7013619340d884db0e5e0834012805300b61fe403bc79d2321016e1d68009083e100c1e592f50bbe27b4198405384e601041bd83210476071c0e94025841a102c0d18359046e0c8411d81c703f9007621981b3075a44bc9a04009883e19943338009004a18ec195801d05da0c2c283805b00f20b2443f910f0a02195c1ad88b90e2a0994a0e814300a60e9202dc03b05d900760128009083e193400e873f02ea0adc0d8401d8012107c012815f0c76185c20d822b042a00749e58fed00760bcc0b1837b04220d6200ec009083e00940af841b003619340d884db00b601dc00e840a80b709cc02d81b2803b107c00480250c2e18ec00d864d03620c040af822b042a18cc33380af00ee0e74408801d02d101de20f80090c9a06c426d80250c76057c1158215221e1b0400d86330cce0c7c03b833109a200740b14077883e19340d884db0036016e34b82a6803b0c2c412910f003a0cac39c841b143a1ac40bb813b0022069c03a814c80970bd411283fc804b002433386650c2e106c20f804b0c7218d402d80250c520ae4032c0a3041a38ea012c41f083600241948951003608bc31a86390cce199432681b1004a028c10680d72626389c3468007094613a44f283450e56418c0ff84a6804b24d4012405b8652193402d81b109b601e400d8065061606e4033405b829e18a400d80a3041a392c02d8065a2ea134c21987cd0661016e106814f0036035c17f81070f263d04052868b033a09fc22084f50e0a1d52025c0090836107c0258123013600ec00d80a3041a38ec8ba82b70002065a025c0090c2e106c20f84030c9a00b4021801b075a012c0d8808309b60c0411b80d7043e024c918931304ae17ac2f187930f321a4c08f8f4110a21fd41e3802f21161f6c3f2876b0eee0ab40c48132809700b402183ad045e00ec1b380a108a6006c18084db0e7e188c453802d0086058c1d684f101ae21744088799015e1fd404b846a8087098c10c8215050e14f41ac402d8496086410a826d0a7a0dea012cf8b0af60c5a00cc22504da4bd4143400b801e000a004c41f0235000e08d804300e2137400580190e7e13ec004849f004a4c24079916111ba000c4e280b300960b3483b820500ee119c0f7818b0b9637fa012c00900160064016849f008601c426e872f09f608c4116838100b613c41e7897f09b60094032835d013e024c70983ad043e1e4c3cc879d0f96177c3fa886f084625641f787d7099a0d5434694ac80cb136c24f84dd0e7e1cbc27d832f0806106404f80931c260eb43c987990f961e1c3fa842301860fbc7cf80a906aa256408b907b040240fa012c4db09e21cbc01289650806106404f80931c260eb43c987990f961e1c3fa842501860c241f780ad015617ac257908a80b713ec116889905dd00b627d8064803313ec0328043046208b40058009065e06e402d8c53003231040388bb305fe035c05880b52462041c61b808b083a00b41f440b598822ecc06b84fb065e1e643cb87870f1a041407f848701be045c054924d186e04e420480c28163177c3038c3700fb48c4031d12d0611016e00581b900120cbc39b915511a2149c189917b0416080412381cf0c12247c440816d1f7204447bf82350fda0aaa021c00b0012016c03184fb0086) (ReplayFast.packedGroup 6 0x1a9426682bd185e272430e9309058e3c120a7c3f5186d02c602e80b1273e0c4c25a414586221cdc154927a824f186430d81270a5208e433e41339222309c2f68ae0823b112c061842d285501ce02e8567029e1cf42e98438804701d40398022817b0eb4203405580ee4242023c11b187900be08e8eb700a6047475b81451d7a058475d80bd1bda0e441c28eb11d66153c2bc81631d3200bc0238ebf0e1605bc099818108b63ab475190971d81011e08e8eb7017a37b41c88eb102c63a6401781451d7a0e1475985790a9e058475d80471ce6426c3ee8ead106e01547f981330302115c22d8ea3088a3b0202ac0bd1bda051475e81611d76047475b83911d623ab484d87db0fce0e147598579091a1c241b88ec100aa425c7514047817a37b401981631d32047475b83851d660e4475881451d7a3ab40238ea300aa06120b1c0bd1bda058c75f876f1d59058e05e8ded023a3adc1c8868d0186058408e8eb7017a37b41c8868d00c2112c0c98eac817b058403580bc828b047475b839b0289058608e801d1d6d051608e8eb71bda0e5c05ec02b017202f40a2411d880601dc08e415f80ee03b2012c3a9004a0e7a0a2ce2b208e395a022c09f028a040a01fc053007e01120aec05d0999056e0bd805b000505660d082cc82a704d426d927d17de24cca20831f00d62d441d28363124d053e30788eb0c25052e5ae8c4118b60ecc61b414797e22fe444e8bee828b136427140c580ba0312076c05d01d9050e0498b6a8267109c405908a826301e4004811d80c2048a08ac6c1022903a602e80e88237017405841178262047420181170082046c0228c86823704c408e8403022e04cc64d805d00b6047c08d88cd192d04fe020804482771aec0688094826701dc04b411f80f2031208ec4090239045e098805b0236047c20493390f2a1f4410e8227045a00145b98b0b022e003c6074131882a047e152805b0235045e08f8409082a2a2a04cc05d022d020e2c38298808b020c031804480bf017c04c412b89ea450a094c06113d1048e02e8044823f027c2078a78823b103c04f411b8236027c2078c2e823710542048c3c8097020c0254119885203f2025c06105b500060258000822b125c000410d868e0002085c29100010426157800081fb41ec00040f98ebe000207bc167000103d6146800081db130400040e9932e000206dc159000103260648000819703a400040c7837a0002062c5450001030e065800081830a7c00040bf8e6a000205dc661000102d636f80008167113400040b191320002052c1eb000102760ee8000813707bc00040978f5a000204acf450001020e27b800080f312840004077893e0002031c4990001018626e800080bf13e4000405d89f6000202dc1190001014e20c8000808b147c000404189c2000201fc4df000100d64158000805b0e0c83a402b920e00ac98f8dec805703f407d8e72804b017484c401d8a3a000200dc0b10001006635a81f48003007400c807900560004920802d0082006c1ce802506f5006e000801d0056490400d802d09b6453c3cc804100f200fc3ce886f0f2e1eec3fa801900b6177c491868d006a08a4041812b085607d201ac01b09b6453c3ce886f0056046c02d85df12461a3400c8079038e093c54e8321008a128c01a4041803600b426d914f0f261cbc000801d0056490404d8019060e1014198819b046e173c3db402d8056193400081b0803b006403c811b005619341768001012e06c4173802d02be00941ce821500390066000811b00f2014c00c82c90a0e010200cc02b00b6046c015860700a6006202dc0091069014e029853d0235014e01581d5005619340d8873f023601e402092410456014c13980af081a0c0419c840b014e01dc30b82790fed014e03c811b003600ac32681b10e7e0104920822b063e0ce4887807709b61b0426887f68083046c03c802b0c9a06c4397830b0652006c04d82ff245e136c0cd84050f261edc1908237025e1f140d781ab00a500fe015864d000206c402083ff004b006c06b84db245e08dc7c082570f2600fc012811b0056106c01587bf1e821a3400d822f0b8619cc30b805b096e02d202dc767064213d43ae81630d82127439140258036136c141872f00b60834051893d004900fe015803f023614f400c403f803608dc06b8f810d1a00ac30383ec80731e9406e803f0072056a02dc0090841012e18991791f2a247c33f898e80870874234403b832204a201ac2c30189007620b80018002140408d803500563f7c01d801d02fa012a01ac09d0003046c01a8001065a058403193ca8003016c08d802b0096016c08d802b006a000403c8043267a00242e3835306be0afc05984c7076a21cc0d2864a806b00ac08d803b00f2046c021801b012e0bfc02f933d00c200d491787970f76096434b8281044a0cc202fc11b0036010c052820d0146017c112833122ea05aa000c11b0bbe000402d802b012a0c34272933d0e9a1a340524095806a025c1fa40618922006c8ba842f0731016e08d803b0055000608d82b7284e010c000801b05fe016c198820d005619348ba846c80b7000408d80430036025c083879d10de016c1988f6327a20e6202dcb850235000608d8091042a025c03c81c5008600ac02d811b0086018411e80010455018615b832d02c214ec25c405b856e)))) (q (q (ReplayFast.packedGroup 6 0xfc074807900b6271400c812901ee0d8c1c88379071e255403492ed022203c403f89fa8033036c04a868d003203449898bb3186e05e45fc401980f204641c883790a4a1c54052400980b60034004805d23f24d6417985df00fa014c04e40098076103c02d838109e201e40068009003230dc09c83ad021e136457a802517664d04118879914ea1fd42e483c711e21e8c05787b716ba003c0a34025986e136409c838100f21ad418780d5028e039c01281810e720cdc063813505e200bc93581bf048203340e5931d26c229d2012c731227621d43f987c7078e108c0b7401980b601e4006803b0012103c1dd835f0176014c62d80ad0c3a00945d986b50032043421587a91e463c3c29185590ee60d5a012c0bb18b6014c1af838100f2035ca508bf9065e056c53a85c902da0aec3de839f004a03fc03a847701622064142400982e62274934805b15d2002442e922f01a22ea435a882f0685002644e926915d21e4c3ce8f4110de1f5c34680291752035c0044029870203540a3824301ce0cdc88780c7026a00bc93581bf0546423c0e580288077016c1c084f1001a016c03c8109022e03ec1d684d90026061c0ab88eb26b2040c2ef914f225a074a009c4d901261cbc70987930f321e743e587f510de108c1e387d706aa1a34083400d8076042401d804f0116004c11980b9044e00340d3887f023e25cc0c584b1032102e6113818c802700ec027808b00b604cc1c0814124fa08cc07d8013042e065a009c0fb221e1b7493e8337014e045c02d88f9043a03ec26b82fb0e5e0eb430b84f10632076c0cc8811043e1e4c31e80b90bbe21443e5801307f211640224141846600ec04580fb028204bc10e81af001e08b40b4414181f6016c01d808b063a05044bb8103000607c40e88042828300ec027805b011604cc1c084f103f603ec1d981970332087c43280030bbe49c4081413390fe047c4b9823301f61504097c2170369047e43f89c5046603ec081811f025e06d418c8976825f2194081411f836213643d5408b91d6022a04fc07513f5022e06d8233044e0032027c03b00b6013c04f808b0e1e047c09781330fa2000c0ea82c1189d04ce002823302c504be027812f10ca246c0be8b9a825f1c3c0ea411f809e1c3c04f8233050607140a98865020608740b0408b8076027c18e82330115027e119809f24fa02ec0b180c1842e03ea027c2270466059201dc03b0466053a01dc233018206ac18e804f0076022e47c80fa809f016c069403b846603040d5804f034213d418e82f90c1a3d94189868d069e040c9f980d7124a086c01d808b025e07a2027c4f5033a016c432804f044e040c0d2818903a2000a060c23305f203040d0811f02661f4446c81a302e6059a099c233018206843ca933902e603ea08fc2270311030619b805b0182034a009cf3f0282004a08dc11b0265011608d80448097046c02541178236045a02ec05d023d000602e800083c3046c122410980ba0422043c05d010d022608d808883bb017444440cb80ba032a063c11b018d008608d80208077046c01d40d38236034a021c11b0085076e08d820283ab046c25941d382360dba0e7c11b0491072608d84b4838f017415e4121823604820dec05d23cd06ee08d87ec836f017434041b5823630a20d9c11b18a906c608d8cc6835f046c5c841ab823633120d4c11b12fd069e08d88da834b046c61241a382362e320d0c11b1985067608d8a048337046c309419982362d220cbc11b184d065608d8bf48327046c62841038236040a0c8c11b15c1063608d8b268317046c594418982362c920c3c11b18a506163d18ed682c305840b181f102c9059e08d8005045a309400781668303046c4f1417f826e1aec0a2416f86aa041a0a4c35f00a61cdc9f5816f071205220bec339000a013c3e884f3016a0e020b9c07702e505ee39b853282ef01744474059865e026202bc05700b20262032c2b300c900e6170803882eb01e47dd40b380ea02ca0b9c05306b9012e031804a815b01dc056413180820a72039c13100e505c603b89b482df018c1c6416d80a651920b5c06107710036098800c819f01dc067416982362aa20b3c11b1549059608d8b0a82c7046c607416182362dca0a9c11b1931053e08d8c9682870104454411980c60462083c061089503fe03c8726816701dc2084095812a026c031836506f240fc4aa406980ba01e42648069042502c6207861d1d15027e08d8c9a809b1834059401784de063a004c017009a02c40838c37001248bc61a8793026230bc7a0809f01fe050c7b68c3924fa21fc1e08bee8287037c360845f13560e02058c0b1020f08cc07dc11b013d02c602680fb005e01c42438c37001229a49179313186a1e4c34681310b9230bc7a08723013e1b041bb8f6d02a630e2026c017049a041403580771d220b74026401785fe1e2c3c687950fa621740838c37002e087446081432482100204ec6ad01610026381814f1872027406b8161008222a457481650f2e1dec3a4868d07ce0e0401a80090969053e61a81610082035c04e83bd11521a3457481650f2e1eec138814f17dd058606b891d186d053e03088a9031a12d204ec5df01ae053c05887470236058419b809c82c330e42ef80d7029e02c4346874723f230d42b2805d00821cdc17f824d013e00541c080630852) (ReplayFast.packedGroup 6 0x41c0848d02be006a010c05300a9004e00480210e1e001c010805306060be417f82f305a20b3c00f80010702002439b8005158e2bdc8b383b110ee28b43e093d515b205ec0098151217a4a8c4a44017801a005a010c00d000e0c0c17c82ff05e60b44167801f00020e0424680090e6e010408b801d00e200840558c39175229a48b3813710ee1f049ea8bef065e08fc1a481450876021a010c007001a00041c0848d022e007403882f905fe007c00180090126006405180110d3a01dc0108f2d0df63e9419783a502e20e9c01e899f05420262010c007001a0e04362813d176a05fc53b401f800e0024000815f070212341e6801b801e028c03b8e488007001c0068003071e0e5c02980010702123400481830e9e007c0a185f902020b3400d401f8146003c72440178df604f4793401380ca0942001c009008201dc0914001801a00fc00180010226044407880f301d60b1c165800906221cdc0c792d304be159417885d50336267c0ec809e8003018c00f802b003e000c01f800900260034031895506e61cdc02083830002005c16682c7012a10a44d58059052e0a6c13a815d010a120200fc06312aa0e1401a40038012000c0108063003d008601280038006009c01f8009022200840d689fb0047028c0ef8142804303ac07980f10222044c001803f00c6002439b8041000a01d401182330442008404093d68043001c39b802d06260f342628f5d03ce02245af8029005e073c0108b410d8e3c0a016c00f1c7500a639b83131eba0532013c003007e018c00485b5004e044c08880f101e603ac0148039005a028c4fd402d801a010418983cd02864e7c48f80e1005a06da01cc0c5001100a62da85c100c6002439b839b0716067c03a80290626267c26281e30bf200bc48f812d069500be26281f7029a4082014c03f014612e2013c063004a0e2c4aa402580c6264200fc13f070a2552009c13f0011003e0038093012202dc1f940098016001c0068009000a007c0128c5b004e037c0078c3709b2105403b8c410296044c088861d075a06e400980f317f20c84363812b12660dac5d980a51f520c3c9608f70804f009400f80270009003e01f8053000e003462d83810d8a3104207861d001d009e62d815f188230dc0a581170c3a13d41d6817701521fbc1678810804b0024013816b0852018403180a7221e00fc0de8155004a3f5408593b110cd009e0038381091a007c19b8009014e443c2c786c1018e00a45d980d7004e037c03b815f10ce3a4409c90471c9100a60068470803f001c0068005266a05cc00f8337001245d45d4830f004a031c02f402580ee10a4025816b0e720cdc1878061010e029c8879101037a243c085401f800e001499a817300ee30e4617861d09ea004c05a8875226e3db408a8bee8027001c0068381091a1b140f0400f9e4a06ec7934009800a002c007933502e60022007c005003e002e1198005800e001403b80130016040c8ba8025044e0634001804301da003a012c00b0206035c00982f9004a057c07d84d901264ce447c82270f321e5c16a822d0fea1eec129826902c900960058005065e01dc01280fb00a60d7c30689bd009a276c1db80fd01de037404c81c300f5009618983cd0e6e002c08180d7000a0cbc00984d9043a211c0d78003037223440e188f31176075c44180670072174410787eb0165002e3a78005002600940af80fb09b2024c10e8227024a06bc005818a804b001c0028fed0702123403b800305663bf2002c013000a057c07d84d901264ce409287950f3a1f444378025036a0cdc0e08197110a104c2ef811b033249c400140258026057c060400580ee03b40038013020645d407d93390f2a1f4404984d9024a089c097800503220f340cb401380ee057c07d8047022e136404983ad002600943c9879910a21fd41f783550232026c068868d0052065415381030e9e4c4c0c3402981e64c247f68955015206cc1b584f507f5004e003815f01f6011c1d6809309b2045c03b81a90702123427880130206011417f934107260124037807d0f261e640ca80df10a21fd402c83ef0152155484583fb0fb60db423188230f95004e023838109e203ec1d681170e9e004c0c340259c264d0473581870276040a00ec0f91c190066724801d1c8500363818006801303ec61b8ae900a24822003c05b001a001c0048c3500321e4c7a0805300ee05cc62b8097004a073200cc05b001a001c0048c35187e064c20780190956136c62b807700a6025c62c80a116b60096069833306be014c39b860d069e06e446889db0072033a00cc05b001a001c0048c352382453c5798bb1069e05cc62b400980b600241c0800d000e30fc0c984d9113a043c62b8af3079a316400c87930fe24d0418488a11761006630e8731075a13c47a088510f963db423080bc8013016c00680070012272c62b814902b629ca004c42900c2018c02d800d000e30fc0c9840f186a26e41d6889d021e315c57980c903ba316430e80a116b60ccc03084290e6e05741898143026218242cb81c71c9d001e006800900b6001c06581731881001e02d8019008e01e46179335188201040ab823114d61724012800711d61ab49ac812100e604740ba4025808e30bc99a8c4102ae2eac06b80931c4e23ac0514019808e00fc617933501b63102004c00d0012)) (q (ReplayFast.packedGroup 3 0x4e003808f011a024c001806b00020e042468009000a002c4b383cd284213cc36280131752035c15a84e3020a039407184a90f121e2c3ba8f41102a0bfc00a8699024d004e003800d00020e043628009079a002c03b8003091a006c01980d900261bec6e983bf17dd006e00380090d76002c03b800300020e0424680f50186108c216803700da2fbc009c32f047e015c4cf4003800a08cc00180210026024c00f4013800e002400d801300020e042468005003e1054918801d00321e6403887f500ee0c4c0e282550046177c76b87a30791007e03b8007001a00041c0801f18721b142468005185e18740f0401b800e) (q (ReplayFast.packedGroup 2 0x1dc00983cd001600541cd83950306003420a8019002e004434e9023242200c49bd88bb098a02042da819f01060ac2006c00d000e000c1ca807700020e04246800900821d3c61c8159023a1b147f18efa802b001c00480770026071400180010702123400280070082048c7248f290722008c2cf8185017d) (ReplayFast.packedGroup 1 0x5b02be001c0008381091a001400180a3001e002420a80188013000c00581c88007001c0048313000600041c0848d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33936 : (runProg 6 (evenMask 217) (s33936,get4 s33936 0) p33936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h24 h28 h64 h72 h76 h78 h79 h80 h100 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1192,Z4707,Z1192,Z1192⟩,⟨Z2003,Z5675,Z2003,Z2003⟩,⟨Z2773,(R Z6837 u28 28),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),Z3958,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1359,Z5387,Z1359,Z1359⟩,⟨Z2239,Z5815,Z2239,Z2239⟩,⟨(R u113 Z2927 113),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4406,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1507 29),Z5478,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6092,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3051,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z993,Z4538,Z993,Z993⟩,⟨(R u100 Z1849 100),Z5575,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2588 49),Z6572,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4728,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5700,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2797,Z6903,Z2797,Z2797⟩⟩,⟨⟨(R Z296 u72 72),Z4292,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1402,Z5410,Z1402,Z1402⟩,⟨(R u106 Z2280 106),(R Z5837 u103 103),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z2972 u42 42),Z7330,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4446,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5501,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z6179,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3098,(R (R Z7811 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z1035,Z4604,Z1035,Z1035⟩,⟨(R u100 Z1866 100),Z5594,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2649 u36 36),Z6644,(R Z2649 u36 36),(R Z2649 u36 36)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),Z5335,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2176 106),(R Z5730 u103 103),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2834 u103 103),(R (R Z7008 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4326,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1454,Z5429,Z1454,Z1454⟩,⟨(R u109 Z2318 109),Z5868,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,(R (R Z7397 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z927,Z4470,Z927,Z927⟩,⟨(R (R Z1654 u88 88) u128 128),Z5521,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2517 113),Z6380,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u93 Z1083 93),(R Z4635 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z5623,Z1940,Z1940⟩,⟨(R u100 Z2670 100),(R (R Z6708 u64 64) u128 128),(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,Z5358,Z1341,Z1341⟩,⟨Z2203,(R Z5792 u103 103),Z2203,Z2203⟩,⟨(R u24 Z2859 24),(R Z7126 u28 28),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z515 12),Z4358,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1485 93),Z5450,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z6016,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3032,(R (R Z7611 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z967,Z4510,Z967,Z967⟩,⟨(R u100 Z1750 100),(R Z5551 u103 103),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2551 113),(R Z6512 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z1142 u88 88),Z4686,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,Z5646,Z1969,Z1969⟩,⟨Z2736,Z6756,Z2736,Z2736⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1197 u88 88),Z4711,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u8 Z2034 8),Z5679,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2778,(R (R Z6855 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z244 u77 77),Z4260,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1382 u28 28),(R Z5392 u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2248,(R Z5825 u103 103),Z2248,Z2248⟩,⟨(R u113 Z2939 113),Z7265,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4414,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5483 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2457 u16 16),Z6108,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3060,(R (R (R Z7732 u28 28) u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u24 Z1001 24),Z4544,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u100 Z1853 100),Z5579,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2603 113),Z6592,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1216 24),Z5313,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5704,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2804,(R Z6921 u28 28),Z2804,Z2804⟩⟩,⟨⟨Z300,Z4300,Z300,Z300⟩,⟨Z1409,Z5414,Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z5856,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2982 106),(R Z7346 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5505,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2505 49),Z6220,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3103 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1039,Z4612,Z1039,Z1039⟩,⟨(R u100 Z1870 100),Z5599,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2653 u36 36),Z6656,(R Z2653 u36 36),(R Z2653 u36 36)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3835,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),Z5339,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2182 106),Z5741,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2838 u103 103),(R (R Z7021 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4336,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1463 u76 76),Z5434,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2323 109),Z5872,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3009,(R Z7515 u28 28),Z3009,Z3009⟩⟩,⟨⟨Z931,Z4480,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5528,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6412,Z2522,Z2522⟩,(R Z3205 u128 128)⟩,⟨⟨Z1102,(R Z4642 u103 103),Z1102,Z1102⟩,⟨Z1947,(R Z5628 u103 103),Z1947,Z1947⟩,⟨(R u100 Z2674 100),(R Z6720 u28 28),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1346,Z5364,Z1346,Z1346⟩,⟨Z2211,Z5803,Z2211,Z2211⟩,⟨Z2878,(R (R Z7169 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z550 79),Z4366,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1490 93),Z5455,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6032,Z2382,Z2382⟩,⟨Z3037,(R (R Z7629 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z971,Z4518,Z971,Z971⟩,⟨(R u106 Z1756 106),Z5556,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2555 113),(R Z6528 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3317⟩,⟨⟨Z1146,Z4691,Z1146,Z1146⟩,⟨Z1973,Z5650,Z1973,Z1973⟩,⟨Z2750,Z6771,Z2750,Z2750⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1202 24),Z4718,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2044,(R Z5685 u103 103),Z2044,Z2044⟩,⟨Z2782,(R (R Z6868 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4268,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1388,(R Z5396 u103 103),Z1388,Z1388⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5829 u103 103),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z2950,(R (R Z7277 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4427,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1533 93),(R Z5487 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6136,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7747 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1018,Z4551,Z1018,Z1018⟩,⟨(R u100 Z1857 100),Z5583,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2613 113),Z6612,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5321,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u109 Z2122 109),Z5719,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2809,(R Z6984 u28 28),Z2809,Z2809⟩⟩,⟨⟨(R u79 Z340 79),Z4310,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1440,Z5419,Z1440,Z1440⟩,⟨(R u45 Z2304 45),Z5860,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u106 Z2986 106),(R (R Z7361 u64 64) u128 128),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z894,Z4456,Z894,Z894⟩,⟨(R u93 Z1592 93),Z5512,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6268,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7848 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u29 Z1044 29),Z4619,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1885 45),Z5605,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2661,(R (R Z6672 u64 64) u128 128),Z2661,Z2661⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,Z5346,Z1327,Z1327⟩,⟨(R u106 Z2186 106),Z5747,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2843,(R (R Z7036 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z459,Z4346,Z459,Z459⟩,⟨(R u29 Z1469 29),Z5439,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z5968,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3017,(R (R Z7545 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨Z936,Z4496,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5533,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6436,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3209⟩,⟨⟨Z1114,(R Z4648 u103 103),Z1114,Z1114⟩,⟨Z1953,Z5638,Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z6734,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3880,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1350,Z5369,Z1350,Z1350⟩,⟨Z2225,Z5807,Z2225,Z2225⟩,⟨(R (R Z2890 u88 88) u128 128),Z7185,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4372,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5460,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2393 45),Z6052,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3043,(R Z7703 u28 28),Z3043,Z3043⟩⟩,⟨⟨Z983,(R Z4524 u103 103),Z983,Z983⟩,⟨(R Z1789 u36 36),(R Z5561 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2574,Z6544,Z2574,Z2574⟩,Z3325⟩,⟨⟨(R u24 Z1154 24),Z4696,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1983,(R Z5655 u103 103),Z1983,Z1983⟩,⟨Z2762,Z6799,Z2762,Z2762⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4723,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u100 Z2067 100),Z5696,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2789,(R (R Z6883 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z283,Z4278,Z283,Z283⟩,⟨Z1394,Z5406,Z1394,Z1394⟩,⟨(R u100 Z2273 100),(R Z5833 u103 103),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2961,(R (R Z7319 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4436,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1554 29),Z5497,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2474 80),Z6156,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3087,(R (R Z7781 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z1025,Z4597,Z1025,Z1025⟩,⟨(R u100 Z1862 100),Z5589,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2617 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1261 29),Z5326,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2171 106),Z5724,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2820,(R Z6990 u28 28),Z2820,Z2820⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4318,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1446,Z5425,Z1446,Z1446⟩,⟨(R u109 Z2313 109),Z5864,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,Z7381,Z2990,Z2990⟩⟩,⟨⟨Z921,Z4464,Z921,Z921⟩,⟨Z1606,Z5517,Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6288,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u93 Z1070 93),(R Z4627 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),Z5619,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u100 Z2666 100),Z6692,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1333 u28 28),Z5350,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2191,Z5751,Z2191,Z2191⟩,⟨(R u24 Z2850 24),Z7082,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u106 Z495 106),Z4352,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1477 29),Z5443,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5992,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3028,(R (R Z7556 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z958,Z4504,Z958,Z958⟩,⟨(R (R Z1734 u36 36) u42 42),Z5538,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2530 49),(R Z6496 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1131,Z4679,Z1131,Z1131⟩,⟨Z1962,Z5642,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1355,(R Z5382 u103 103),Z1355,Z1355⟩,⟨Z2235,Z5811,Z2235,Z2235⟩,⟨(R u49 Z2895 49),Z7218,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4392 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5473 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2411 109),Z6076,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3047,(R (R (R Z7711 u28 28) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z988,Z4534,Z988,Z988⟩,⟨(R u100 Z1845 100),(R Z5565 u103 103),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2578 49),Z6560,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3331⟩,⟨⟨Z1167,Z4702,Z1167,Z1167⟩,⟨Z1998,Z5661,Z1998,Z1998⟩,⟨Z2769,Z6812,Z2769,Z2769⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3704,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1193,Z4708,Z1193,Z1193⟩,⟨Z2030,Z5676,Z2030,Z2030⟩,⟨Z2774,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z3963,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z5388,Z1360,Z1360⟩,⟨Z2240,Z5816,Z2240,Z2240⟩,⟨(R u113 Z2928 113),Z7254,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4408,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5479,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2435,Z6096,Z2435,Z2435⟩,⟨Z3052,(R Z7728 u28 28),Z3052,Z3052⟩⟩,⟨⟨(R u24 Z995 24),Z4539,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u100 Z1850 100),Z5576,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2589 49),Z6576,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1212 24),Z4730,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨Z2801,(R Z6906 u28 28),Z2801,Z2801⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4294,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1406,Z5411,Z1406,Z1406⟩,⟨(R u106 (R u100 Z2282 100) 106),Z5853,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨(R u106 Z2975 106),(R (R Z7331 u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4449,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z5502,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),(R Z6192 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3099 u128 128),Z7812,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z1036 u88 88),Z4607,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1867 100),Z5595,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2650,Z6648,Z2650,Z2650⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),Z5336,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2178 106),(R Z5731 u103 103),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2835,(R (R Z7015 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4327,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1457,Z5430,Z1457,Z1457⟩,⟨(R u109 Z2319 109),Z5869,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3000,(R Z7490 u28 28),Z3000,Z3000⟩⟩,⟨⟨Z928,Z4472,Z928,Z928⟩,⟨Z1659,Z5523,Z1659,Z1659⟩,⟨(R u113 Z2518 113),Z6384,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1091,(R Z4636 u103 103),Z1091,Z1091⟩,⟨Z1943,Z5624,Z1943,Z1943⟩,⟨(R u100 Z2671 100),(R (R Z6712 u64 64) u128 128),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,Z5359,Z1343,Z1343⟩,⟨Z2204,(R Z5793 u103 103),Z2204,Z2204⟩,⟨Z2867,(R (R (R Z7127 u28 28) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z516 12),Z4360,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1486 93),Z5451,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6020,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3033,Z7612,Z3033,Z3033⟩⟩,⟨⟨Z968,Z4511,Z968,Z968⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5553,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u113 Z2552 113),(R Z6516 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z1143 u88 88),Z4687,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1970,Z5647,Z1970,Z1970⟩,⟨Z2742,Z6758,Z2742,Z2742⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),Z4712,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2038,(R Z5681 u103 103),Z2038,Z2038⟩,⟨Z2779,Z6856,Z2779,Z2779⟩⟩,⟨⟨Z247,Z4262,Z247,Z247⟩,⟨(R Z1383 u28 28),(R Z5393 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u12 Z2249 12),(R Z5826 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2942,Z7268,Z2942,Z2942⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4416,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5484 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6120,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3066,Z7735,Z3066,Z3066⟩⟩,⟨⟨(R u24 Z1002 24),Z4546,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u100 Z1854 100),Z5580,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2604 113),Z6596,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5314,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5705,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2805,(R (R Z6931 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u8 Z304 8),Z4302,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1410,Z5416,Z1410,Z1410⟩,⟨(R u45 Z2299 45),Z5857,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,(R Z7351 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4453,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5506,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3104 u128 128),(R (R Z7829 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z1040 u88 88),Z4614,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1871,(R Z5600 u103 103),Z1871,Z1871⟩,⟨(R Z2654 u36 36),Z6660,(R Z2654 u36 36),(R Z2654 u36 36)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,Z5341,Z1304,Z1304⟩,⟨(R u106 Z2183 106),Z5742,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2839 u103 103),(R (R Z7026 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4338 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1464 u76 76),(R Z5435 u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2325 109),Z5956,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,(R Z7516 u28 28),Z3011,Z3011⟩⟩,⟨⟨Z932,(R Z4484 u103 103),Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5529,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6424,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u24 Z1107 24),(R Z4643 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1948,(R Z5629 u103 103),Z1948,Z1948⟩,⟨Z2676,Z6723,Z2676,Z2676⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨Z1347,(R Z5365 u103 103),Z1347,Z1347⟩,⟨Z2212,Z5804,Z2212,Z2212⟩,⟨(R Z2887 u128 128),(R (R Z7172 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4367,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1492 93),(R Z5456 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6036,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3038,(R Z7695 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z979,Z4519,Z979,Z979⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3318⟩,⟨⟨(R Z1147 u88 88),Z4692,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,Z5651,Z1974,Z1974⟩,⟨Z2751,Z6772,Z2751,Z2751⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1203 24),Z4719,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u8 Z2045 8),(R Z5686 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2783,(R (R Z6873 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z4270,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1390,Z5403,Z1390,Z1390⟩,⟨(R u106 Z2269 106),(R Z5830 u103 103),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2953,Z7307,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4428,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1535 93),Z5494,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2468 80),Z6144,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3080,Z7748,Z3080,Z3080⟩⟩,⟨⟨Z1019,Z4552,Z1019,Z1019⟩,⟨(R u100 Z1859 100),Z5584,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2614 113),Z6616,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5322,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u109 Z2128 109),Z5721,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,(R Z6985 u28 28),Z2815,Z2815⟩⟩,⟨⟨(R u79 Z343 79),Z4312,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1441,Z5420,Z1441,Z1441⟩,⟨(R u45 Z2306 45),Z5861,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,(R (R Z7369 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z906,Z4458,Z906,Z906⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5513 u103 103),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2510 113),Z6276,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7851 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u29 Z1056 29),Z4620,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1894,Z5606,Z1894,Z1894⟩,⟨(R u100 Z2662 100),Z6676,(R u100 Z2662 100),(R u100 Z2662 100)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3855,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1328 u28 28),Z5347,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2187 106),Z5748,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u24 Z2844 24),(R Z7042 u28 28),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4349,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1472 29),Z5440,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2332 45),Z5976,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,Z7546,Z3018,Z3018⟩⟩,⟨⟨Z941,Z4498,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6440,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3211⟩,⟨⟨Z1120,Z4675,Z1120,Z1120⟩,⟨Z1956,Z5639,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z6735,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3881,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1352,Z5370,Z1352,Z1352⟩,⟨Z2229,Z5808,Z2229,Z2229⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7187 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4374,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,Z5461,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z6060 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3044,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z984,Z4530,Z984,Z984⟩,⟨(R u100 Z1799 100),(R Z5562 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2575,Z6548,Z2575,Z2575⟩,Z3326⟩,⟨⟨(R u24 Z1155 24),Z4699,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1984,Z5657,Z1984,Z1984⟩,⟨Z2763,(R (R Z6805 u64 64) u128 128),Z2763,Z2763⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1208 24),Z4724,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u100 Z2068 100),Z5697,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2792,(R Z6890 u28 28),Z2792,Z2792⟩⟩,⟨⟨Z292,Z4280,Z292,Z292⟩,⟨Z1395,Z5407,Z1395,Z1395⟩,⟨Z2274,(R Z5834 u103 103),Z2274,Z2274⟩,⟨(R Z2967 u42 42),Z7322,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4437 u103 103),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1555 29),Z5498,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2476 80),Z6160,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3088,Z7784,Z3088,Z3088⟩⟩,⟨⟨Z1029,Z4600,Z1029,Z1029⟩,⟨(R u100 Z1863 100),(R Z5590 u103 103),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2626,Z6632,Z2626,Z2626⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1266 29),Z5328,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 Z2172 106),(R Z5726 u103 103),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2822,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4320,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1448,Z5426,Z1448,Z1448⟩,⟨(R u109 Z2314 109),Z5865,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u106 Z2991 106),(R (R Z7382 u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z922,Z4466,Z922,Z922⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5518,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u93 Z1076 93),(R Z4628 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5620,Z1924,Z1924⟩,⟨Z2667,Z6696,Z2667,Z2667⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1335,Z5351,Z1335,Z1335⟩,⟨Z2197,Z5752,Z2197,Z2197⟩,⟨Z2852,(R (R Z7094 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u106 Z505 106),Z4353,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1479 29),Z5445,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6004,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3029,(R Z7582 u28 28),Z3029,Z3029⟩⟩,⟨⟨Z959,Z4506,Z959,Z959⟩,⟨(R Z1735 u36 36),Z5539,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2532 49),(R Z6500 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1138,Z4680,Z1138,Z1138⟩,⟨Z1963,Z5643,Z1963,Z1963⟩,⟨(R u113 Z2726 113),Z6750,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3632⟩⟩,⟨⟨⟨(R Z218 u13 13),Z3885,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1356,Z5384,Z1356,Z1356⟩,⟨Z2236,Z5812,Z2236,Z2236⟩,⟨(R u49 Z2907 49),Z7221,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z574 12),Z4402,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1504 29),Z5475,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6080,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3048,(R Z7716 u28 28),Z3048,Z3048⟩⟩,⟨⟨Z989,Z4535,Z989,Z989⟩,⟨(R u100 Z1846 100),Z5572,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2579 49),Z6564,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3333⟩,⟨⟨Z1174,Z4703,Z1174,Z1174⟩,⟨Z1999,Z5662,Z1999,Z1999⟩,⟨Z2770,(R (R Z6817 u64 64) u128 128),Z2770,Z2770⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1195 u88 88),Z4709,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2032,Z5677,Z2032,Z2032⟩,⟨Z2775,(R (R Z6847 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z4254,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1374,Z5389,Z1374,Z1374⟩,⟨Z2241,(R Z5823 u103 103),Z2241,Z2241⟩,⟨(R u113 Z2933 113),Z7259,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4410,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1509 29),Z5480,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2440,(R (R Z6099 u64 64) u128 128),Z2440,Z2440⟩,⟨Z3054,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u24 Z996 24),Z4542,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u100 Z1851 100),Z5577,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2591 49),Z6584,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3361⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4731,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u45 Z2096 45),Z5702,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2802,Z6910,Z2802,Z2802⟩⟩,⟨⟨(R Z298 u78 78),Z4296,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1407,Z5412,Z1407,Z1407⟩,⟨(R u100 Z2285 100),Z5854,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u106 Z2978 106),(R Z7344 u28 28),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4450,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5503,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),Z6212,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3100 u128 128),(R (R Z7814 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z1037 u88 88),Z4608,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u100 Z1868 100),Z5596,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2651 u36 36),(R (R Z6651 u64 64) u128 128),(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3496⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨(R u93 Z1292 93),Z5337,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2180 106),Z5739,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2836 u103 103),Z7016,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u1 Z415 1),Z4333,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1460 u76 76),Z5431,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2320 109),Z5870,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3005,Z7494,Z3005,Z3005⟩⟩,⟨⟨Z929,Z4478,Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5526,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3183⟩,⟨⟨Z1095,(R Z4639 u103 103),Z1095,Z1095⟩,⟨Z1945,(R Z5626 u103 103),Z1945,Z1945⟩,⟨Z2672,Z6713,Z2672,Z2672⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1344,Z5360,Z1344,Z1344⟩,⟨Z2209,(R Z5795 u103 103),Z2209,Z2209⟩,⟨Z2869,(R (R Z7151 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z521 12),Z4362,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1488 93),Z5452,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6024,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3034,(R (R Z7617 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z969,Z4512,Z969,Z969⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5554,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u113 Z2553 113),(R Z6520 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z1144 u88 88),Z4688,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1971,Z5648,Z1971,Z1971⟩,⟨Z2748,Z6761,Z2748,Z2748⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1199 u88 88),Z4714,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2039 8),(R Z5682 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2780,(R (R Z6862 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z4264,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R Z1384 u28 28),(R Z5394 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u12 Z2252 12),(R Z5827 u103 103),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2946,Z7269,Z2946,Z2946⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4422,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),(R Z5485 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6128 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7740 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u24 Z1008 24),Z4547,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u100 Z1855 100),Z5581,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2605 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5316,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5707,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2806,(R (R Z6958 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u8 Z307 8),Z4306,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1411,Z5417,Z1411,Z1411⟩,⟨(R u45 Z2300 45),Z5858,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2984 106),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4454,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5507,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6256,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3105,(R (R Z7832 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z1041 u88 88),Z4615,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1873 45),Z5602,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2659,Z6664,Z2659,Z2659⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,Z5343,Z1307,Z1307⟩,⟨(R u106 Z2184 106),Z5743,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2840,(R (R Z7030 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),(R Z4340 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1465 u76 76),Z5437,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5960,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3012,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z933,Z4490,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5530,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6428,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u24 Z1108 24),(R Z4644 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1949,(R Z5630 u103 103),Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6729,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3878,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1348,Z5367,Z1348,Z1348⟩,⟨Z2215,Z5805,Z2215,Z2215⟩,⟨(R (R Z2888 u88 88) u128 128),Z7180,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z554,Z4368,Z554,Z554⟩,⟨(R u93 Z1493 93),Z5458,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),Z6040,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3041,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z980,Z4520,Z980,Z980⟩,⟨Z1782,Z5558,Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z6536,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3319⟩,⟨⟨Z1148,Z4694,Z1148,Z1148⟩,⟨Z1975,Z5652,Z1975,Z1975⟩,⟨Z2754,(R (R Z6778 u64 64) u128 128),Z2754,Z2754⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4720,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u8 Z2046 8),Z5693,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2785,(R (R Z6877 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z263 8),Z4272,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1391,Z5404,Z1391,Z1391⟩,⟨(R u106 (R u100 Z2270 100) 106),(R Z5831 u103 103),(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨Z2957,(R Z7309 u28 28),Z2957,Z2957⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4434,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R Z1552 u78 78),Z5495,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2470 80),Z6148,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3082,(R (R Z7753 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z1023,(R Z4591 u103 103),Z1023,Z1023⟩,⟨(R u100 Z1860 100),Z5585,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2615 113),Z6620,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z5323,Z1254,Z1254⟩,⟨(R u106 Z2165 106),Z5722,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2817,(R Z6987 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4314,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1443,Z5422,Z1443,Z1443⟩,⟨(R u45 Z2309 45),Z5862,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u106 Z2988 106),Z7370,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z907,Z4462,Z907,Z907⟩,⟨(R u93 Z1594 93),Z5515,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6280,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u29 Z1057 29),(R Z4625 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),Z5607,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u100 Z2664 100),Z6680,(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1329 u28 28),Z5348,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2188 106),Z5749,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2846,Z7050,Z2846,Z2846⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4350,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1473 29),Z5441,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5980,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3023,Z7549,Z3023,Z3023⟩⟩,⟨⟨Z953,Z4500,Z953,Z953⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6444,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1127,Z4676,Z1127,Z1127⟩,⟨Z1957,Z5640,Z1957,Z1957⟩,⟨(R u113 Z2714 113),(R Z6737 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3882,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1353,Z5371,Z1353,Z1353⟩,⟨Z2230,Z5809,Z2230,Z2230⟩,⟨(R (R Z2892 u88 88) u128 128),Z7208,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4378,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),Z5462,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2396 45),Z6064,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3045,(R Z7705 u28 28),Z3045,Z3045⟩⟩,⟨⟨Z985,Z4531,Z985,Z985⟩,⟨(R u100 Z1800 100),(R Z5563 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2576 49),Z6552,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3327⟩,⟨⟨(R u24 Z1158 24),Z4700,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1987,Z5659,Z1987,Z1987⟩,⟨Z2764,(R Z6807 u28 28),Z2764,Z2764⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4726,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2070,Z5698,Z2070,Z2070⟩,⟨Z2795,Z6893,Z2795,Z2795⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4289,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1396,Z5408,Z1396,Z1396⟩,⟨(R u100 Z2276 100),(R Z5835 u103 103),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z2969 u42 42),Z7323,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z830,(R Z4439 u103 103),Z830,Z830⟩,⟨(R u29 Z1557 29),Z5499,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2479 80),Z6164,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3093,(R (R Z7802 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z1030,Z4602,Z1030,Z1030⟩,⟨(R u100 Z1864 100),Z5592,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2628,Z6636,Z2628,Z2628⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1267 29),Z5329,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2174 106),(R Z5728 u103 103),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2828,Z6994,Z2828,Z2828⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4322,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1450,Z5427,Z1450,Z1450⟩,⟨(R u109 Z2315 109),Z5866,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2992 106),(R (R Z7387 u64 64) u128 128),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z923,Z4467,Z923,Z923⟩,⟨(R u80 Z1638 80),Z5519,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2515 113),Z6364,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u93 Z1077 93),(R Z4631 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z5621,Z1936,Z1936⟩,⟨(R u100 Z2668 100),(R (R Z6700 u64 64) u128 128),(R u100 Z2668 100),(R u100 Z2668 100)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1336,Z5354,Z1336,Z1336⟩,⟨Z2198,(R Z5790 u103 103),Z2198,Z2198⟩,⟨(R u24 Z2853 24),(R (R Z7106 u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4354,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5448,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6008,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3030,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z960,Z4507,Z960,Z960⟩,⟨(R (R Z1736 u36 36) u42 42),Z5540,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2549 113),(R Z6504 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3237⟩,⟨⟨Z1139,Z4682,Z1139,Z1139⟩,⟨Z1966,Z5644,Z1966,Z1966⟩,⟨Z2731,Z6751,Z2731,Z2731⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1357,Z5385,Z1357,Z1357⟩,⟨Z2237,Z5813,Z2237,Z2237⟩,⟨Z2916,Z7224,Z2916,Z2916⟩⟩,⟨⟨(R u12 Z580 12),Z4403,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1505 29),Z5476,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6084,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3049,(R (R (R Z7717 u28 28) u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R u24 Z990 24),Z4536,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u100 Z1847 100),Z5573,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2586 49),(R (R Z6567 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3335⟩,⟨⟨Z1187,Z4704,Z1187,Z1187⟩,⟨Z2001,(R Z5672 u103 103),Z2001,Z2001⟩,⟨Z2771,(R Z6831 u28 28),Z2771,Z2771⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1196 u88 88),Z4710,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2033,Z5678,Z2033,Z2033⟩,⟨Z2776,Z6849,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z239 65),Z4256,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1380,(R Z5391 u103 103),Z1380,Z1380⟩,⟨Z2242,(R Z5824 u103 103),Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4412,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5482 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2456 u64 64),(R (R Z6100 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3055,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨Z999,Z4543,Z999,Z999⟩,⟨(R u100 Z1852 100),Z5578,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2602 113),Z6588,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4732,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z2107 u42 42),Z5703,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2803,(R (R Z6916 u64 64) u128 128),Z2803,Z2803⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4297,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1408,Z5413,Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z5855,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,(R Z7345 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4451,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5504,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2499 49),Z6216,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3102,(R (R Z7817 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z1038 u88 88),Z4611,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u100 Z1869 100),Z5597,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2652 u36 36),(R (R Z6652 u64 64) u128 128),(R Z2652 u36 36),(R Z2652 u36 36)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u93 Z1293 93),Z5338,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2181 106),Z5740,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2837 u103 103),Z7020,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4334,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1462 u76 76),Z5432,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2322 109),Z5871,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3006,(R (R Z7500 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z930,Z4479,Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5527,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6408 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3202⟩,⟨⟨(R u24 Z1096 24),(R Z4640 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1946,(R Z5627 u103 103),Z1946,Z1946⟩,⟨(R u100 Z2673 100),Z6715,(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,Z5362,Z1345,Z1345⟩,⟨Z2210,Z5802,Z2210,Z2210⟩,⟨Z2872,(R (R Z7157 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z522 12),Z4364,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1489 93),Z5453,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3035,(R (R Z7622 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨Z970,Z4517,Z970,Z970⟩,⟨(R u106 Z1755 106),Z5555,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2554 113),(R Z6524 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3263⟩,⟨⟨(R Z1145 u88 88),Z4690,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1972,Z5649,Z1972,Z1972⟩,⟨Z2749,(R (R Z6763 u64 64) u128 128),Z2749,Z2749⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1200,Z4716,Z1200,Z1200⟩,⟨(R u8 Z2040 8),(R Z5683 u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2781,Z6867,Z2781,Z2781⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z4266,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R Z1385 u28 28),(R Z5395 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2261 12),(R Z5828 u103 103),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2947,(R (R Z7271 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4426,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1531 93),(R Z5486 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6132,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3076 u28 28),Z7744,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z1017,Z4550,Z1017,Z1017⟩,⟨(R u100 Z1856 100),Z5582,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2612 113),Z6608,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1219 24),Z5318,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 Z2121 109),(R Z5717 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2807,(R (R Z6970 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u8 Z310 8),Z4308,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1412,Z5418,Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z5859,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2985,Z7356,Z2985,Z2985⟩⟩,⟨⟨Z883,Z4455,Z883,Z883⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5508,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2508 113),Z6260,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7839 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1042,Z4616,Z1042,Z1042⟩,⟨(R u45 Z1880 45),Z5604,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u100 Z2660 100),Z6668,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3848,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1316,(R Z5344 u103 103),Z1316,Z1316⟩,⟨(R u106 Z2185 106),Z5745,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2841,(R (R Z7033 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z455 u77 77),Z4345,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z5964,Z2329,Z2329⟩,⟨Z3016,Z7533,Z3016,Z3016⟩⟩,⟨⟨Z934,Z4492,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5531,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6432,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u24 Z1111 24),(R Z4647 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1950,(R Z5631 u103 103),Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3879,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1349,Z5368,Z1349,Z1349⟩,⟨Z2223,Z5806,Z2223,Z2223⟩,⟨(R Z2889 u88 88),Z7182,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),Z4370,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1497 93),Z5459,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6048,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3042,(R Z7698 u28 28),Z3042,Z3042⟩⟩,⟨⟨Z981,(R Z4523 u103 103),Z981,Z981⟩,⟨(R Z1788 u36 36),(R Z5560 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2558 113),Z6540,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3320⟩,⟨⟨(R u24 Z1149 24),Z4695,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1976,Z5654,Z1976,Z1976⟩,⟨Z2757,(R Z6795 u28 28),Z2757,Z2757⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1205 24),Z4722,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u8 Z2050 8),Z5694,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2787,(R (R Z6880 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z267 14),Z4277,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1393,Z5405,Z1393,Z1393⟩,⟨(R u106 Z2271 106),(R Z5832 u103 103),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2959,Z7318,Z2959,Z2959⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4435,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1553,Z5496,Z1553,Z1553⟩,⟨Z2472,Z6152,Z2472,Z2472⟩,⟨Z3086,(R (R Z7775 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z1024,(R Z4592 u103 103),Z1024,Z1024⟩,⟨(R u100 Z1861 100),Z5586,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2616 113),Z6624,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),Z5324,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2166 106),Z5723,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2818,(R Z6989 u28 28),Z2818,Z2818⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4316,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1444,(R Z5423 u103 103),Z1444,Z1444⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5863,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u106 Z2989 106),(R (R Z7376 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z920,Z4463,Z920,Z920⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5516,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2512 113),Z6284,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1065,(R Z4626 u103 103),Z1065,Z1065⟩,⟨(R u109 Z1906 109),(R Z5617 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2665,(R (R Z6688 u64 64) u128 128),Z2665,Z2665⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1330 u28 28),Z5349,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2189,Z5750,Z2189,Z2189⟩,⟨(R u24 Z2847 24),(R (R Z7067 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4351,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1476 29),Z5442,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2337 45),(R Z5988 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3026,(R (R Z7551 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z954,Z4502,Z954,Z954⟩,⟨(R (R Z1733 u36 36) u42 42),Z5537,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2529 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3233 u64 64)⟩,⟨⟨Z1128,Z4677,Z1128,Z1128⟩,⟨Z1960,Z5641,Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z6740,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3883,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1354,Z5372,Z1354,Z1354⟩,⟨Z2232,Z5810,Z2232,Z2232⟩,⟨Z2893,Z7212,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z567 12),Z4380,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1502 29),Z5463,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z6072,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3046,(R Z7710 u28 28),Z3046,Z3046⟩⟩,⟨⟨Z986,Z4532,Z986,Z986⟩,⟨(R Z1817 u103 103),(R Z5564 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z6556,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3328⟩,⟨⟨Z1161,Z4701,Z1161,Z1161⟩,⟨Z1996,Z5660,Z1996,Z1996⟩,⟨Z2768,Z6811,Z2768,Z2768⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1210 24),Z4727,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u100 Z2073 100),Z5699,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2796,(R (R Z6900 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4290,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1400,Z5409,Z1400,Z1400⟩,⟨(R u106 (R u100 Z2279 100) 106),(R Z5836 u103 103),(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨(R Z2970 u42 42),Z7326,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4440 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5500,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u128 128),(R (R Z6168 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3094,(R (R Z7807 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z1031,Z4603,Z1031,Z1031⟩,⟨(R u100 Z1865 100),Z5593,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2646,Z6640,Z2646,Z2646⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z5334,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2175 106),(R Z5729 u103 103),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2831,(R (R Z7000 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4325,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1452,Z5428,Z1452,Z1452⟩,⟨(R u109 Z2316 109),Z5867,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2994,(R (R Z7396 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z926,Z4468,Z926,Z926⟩,⟨(R u80 Z1644 80),Z5520,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2516 113),Z6368,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3158⟩,⟨⟨(R u93 Z1082 93),(R Z4632 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z5622,Z1937,Z1937⟩,⟨Z2669,Z6704,Z2669,Z2669⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1337,Z5357,Z1337,Z1337⟩,⟨Z2199,(R Z5791 u103 103),Z2199,Z2199⟩,⟨(R u24 Z2856 24),(R Z7120 u28 28),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z512,Z4356,Z512,Z512⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6012,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3031,Z7598,Z3031,Z3031⟩⟩,⟨⟨Z962,Z4508,Z962,Z962⟩,⟨(R u106 (R u100 Z1749 100) 106),Z5541,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u113 Z2550 113),(R Z6508 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1140,Z4684,Z1140,Z1140⟩,⟨Z1967,Z5645,Z1967,Z1967⟩,⟨Z2734,(R Z6753 u28 28),Z2734,Z2734⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3938,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1358,Z5386,Z1358,Z1358⟩,⟨Z2238,Z5814,Z2238,Z2238⟩,⟨(R u113 Z2921 113),(R Z7240 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4404,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5477,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6088,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3050,(R Z7721 u28 28),Z3050,Z3050⟩⟩,⟨⟨Z992,Z4537,Z992,Z992⟩,⟨(R u100 Z1848 100),Z5574,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2587 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3337⟩,⟨⟨Z1190,Z4706,Z1190,Z1190⟩,⟨Z2002,Z5674,Z2002,Z2002⟩,⟨Z2772,(R Z6833 u28 28),Z2772,Z2772⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33936 ok33936)
