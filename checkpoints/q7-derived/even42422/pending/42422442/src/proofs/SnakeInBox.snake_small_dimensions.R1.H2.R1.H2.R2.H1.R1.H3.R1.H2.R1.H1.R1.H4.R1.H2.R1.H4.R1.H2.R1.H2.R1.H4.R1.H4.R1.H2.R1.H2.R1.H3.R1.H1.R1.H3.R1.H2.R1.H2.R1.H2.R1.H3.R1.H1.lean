import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s44035 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522835) (lf 16510484598) (lf 286725)) (node (lf 3154485291) (lf 109964249595968) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769480) (lf 8855247898978539700270) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 972885277557686299) (lf 15906726059) (lf 15906726059))) (node (node (lf 4899086345) (lf 3391821) (lf 4899086345) (lf 4899086345)) (node (lf 132503030849705) (lf 1135024766928781398) (lf 132503030849705) (lf 132503030849705)) (node (lf 118761350267028) (lf 1144013269855109172) (lf 118761350267028) (lf 118761350267028)) (node (lf 9372026984762366017710) (lf 882806691161735176) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12147925139) (lf 3375481) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 1135006070465789968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 9371864833728054919240) (lf 2056395) (lf 2056395)) (node (lf 16980549813) (lf 135249460641806) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517413499013) (lf 963864889196724268) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 8855337967672552390696) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1130494775330652172) (lf 7449944167) (lf 7449944167)) (node (lf 9187586568371679461560) (lf 1507504) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597587) (lf 3260711) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 136350381572160) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601103884) (lf 1135002771931004974) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792233005) (lf 1703963) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 3539287) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 139648916504672) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215052822) (lf 900819987475267638) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507191877809) (lf 972891877848842248) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282159239) (lf 3359103) (lf 12282159239) (lf 12282159239)) (node (lf 499739) (lf 109957605818384) (lf 499739) (lf 499739)) (node (lf 1585320401457348696) (lf 9150548943038434689100) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 69826975162423) (lf 101166882144278) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88859811120685952352403462) (lf 963865983540813870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9298275998224501112872) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 138000521658388) (lf 16040911015) (lf 16040911015)) (node (lf 14020088513050138345532) (lf 1062968271127281752) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 109964249792584) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449665551) (lf 1144009971320225838) (lf 7449665551) (lf 7449665551)) (node (lf 139104127590605) (lf 16846323828) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758734477) (lf 3195235) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025317) (lf 1144052856904466556) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 9298239977124063477814) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 114361021595660) (lf 16577896691) (lf 16577896691))) (node (node (lf 1212556) (lf 4496818192) (lf 1212556) (lf 1212556)) (node (lf 4362575925) (lf 136347495694352) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 9298239994716249522262) (lf 1990887) (lf 1990887)) (node (lf 135805995245751) (lf 792724804888477732) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 22542605918217) (lf 963869282075697204) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 9150395803058917769260) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 138002669289510) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 1148555359906676926) (lf 135253890367606) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 4765048839) (lf 4765048839)) (node (lf 97318524477583) (lf 1135019267223158860) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 1135006070465888308) (lf 1761491) (lf 1761491)) (node (lf 7584210991) (lf 7305649318299359805448) (lf 7584210991) (lf 7584210991))) (node (node (lf 149534722326536) (lf 3162479) (lf 149534722326536) (lf 149534722326536)) (node (lf 11437512784544503480342) (lf 1135001672419213328) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354006221000) (lf 117654187327552) (lf 136354006221000) (lf 136354006221000)) (node (lf 112434676557187077582389300) (lf 101166882078734) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1466531) (lf 107213658521640) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 810740298346299432) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 1130485978969063432) (lf 7315693605) (lf 7315693605)) (node (lf 1693419988264583272) (lf 114361558679590) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101716705222821) (lf 100066497396790) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912455614601) (lf 900814489917128748) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 138004548419692) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178761) (lf 118760409858116) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 135254426697816) (lf 1138821)) (node (lf 7181033515) (lf 112163272884288) (lf 7181033515) (lf 7181033515)) (node (lf 876619) (lf 7527091332868290822190) (lf 876619) (lf 876619)) (node (lf 9224444023324234301610) (lf 1130538759554515012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261111941) (lf 3539277) (lf 110512261111941) (lf 110512261111941)) (node (lf 131953275027628) (lf 131948912312355) (lf 131953275027628) (lf 131953275027628)) (node (lf 1761367) (lf 9298276004821570879540) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983726) (lf 1044936277747367944) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 101717107974313) (lf 100062001020944) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369933) (lf 9298122893429356281928) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511283) (lf 891809493175287828) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 8412526040113757855906) (lf 107213927219244) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953832472922519257092) (lf 918826689403387944) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986864231) (lf 1130512367516958732) (lf 7986864231) (lf 7986864231)) (node (lf 1040507) (lf 114362498285638) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 138549404860480) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871749) (lf 9298059828740921819182) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 1130534362850115672) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 1117024657037197379) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441649815) (lf 918834385984782390) (lf 119311441649815) (lf 119311441649815)) (node (lf 132506789224625) (lf 13959757832) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675913) (lf 3473791) (lf 1543675913) (lf 1543675913)) (node (lf 516123) (lf 963882476215304208) (lf 516123) (lf 516123)) (node (lf 193520556802136) (lf 1117004865827766348) (lf 193520556802136) (lf 193520556802136)) (node (lf 113039213249465437307715638) (lf 1107982275423682582) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 100616656707719) (lf 107214061436974) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821732469624815622) (lf 6715398563727063498796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 1130511268676403222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 139105000128748) (lf 15570698344) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 1135017065582231619) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1504262754990080014) (lf 9372062977818008420398) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 9298240007368016167116) (lf 828740405888663560) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1140973579) (lf 3342691) (lf 1140973579) (lf 1140973579)) (node (lf 1098979476296319140) (lf 92365419511824) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882121) (lf 963880277192015936) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880243) (lf 114361558466572) (lf 16577880243) (lf 16577880243))) (node (node (lf 1564815) (lf 10939531280) (lf 1564815) (lf 1564815)) (node (lf 8389107765) (lf 1144046255204073488) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 1117024657037197408) (lf 1925315) (lf 1925315)) (node (lf 135805189939383) (lf 972874287541846052) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1333088032240467976) (lf 98962489499700) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 57729259986953) (lf 7379517379178834346028) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205353373736) (lf 1130534359494672422) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195139) (lf 14497022040) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971431) (lf 1144026468625399884) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 8855337974269622157364) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 792724803009429512) (lf 8523735143) (lf 8523735143))) (node (node (lf 82814444134824463330082835) (lf 3457393) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015777091751) (lf 95661806960656) (lf 105015777091751) (lf 105015777091751)) (node (lf 761883) (lf 1144031961552699456) (lf 761883) (lf 761883)) (node (lf 136905641320629) (lf 11812323342) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29140078338053) (lf 92365419733032) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028284) (lf 7896026211044618059816) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 138001058430984) (lf 15906709733) (lf 15906709733)) (node (lf 136905775554793) (lf 118758396592166) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 128105521160357) (lf 918834390481076278) (lf 128105521160357) (lf 128105521160357)) (node (lf 119311039013061) (lf 9298077842039919706156) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835670185) (lf 2056368) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522827) (lf 972891882009591878) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 134156257230956) (lf 1138823)) (node (lf 11745452171) (lf 117660831105088) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 9297978763947629002798) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478765) (lf 1130531063107223622) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900812293645844612) (lf 3457359) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3691421747) (lf 136350381572192) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 918834384642506806) (lf 65426915254295) (lf 65426915254295)) (node (lf 202317723713644) (lf 7305793433487435923464) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 3691175955) (lf 3219847) (lf 3691175955) (lf 3691175955)) (node (lf 101717040857256) (lf 109955995140112) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523620447) (lf 1135017065582428232) (lf 8523620447) (lf 8523620447)) (node (lf 69827109511255) (lf 891813891221798932) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1368103) (lf 1144008874291871788) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 9298122875837170237480) (lf 13758963909) (lf 13758963909)) (node (lf 7986798631) (lf 16845471756) (lf 7986798631) (lf 7986798631)) (node (lf 2089211) (lf 1107994371796418630) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630618117) (lf 3506477) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 139648916504640) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 9298077843139431333934) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 1071984262045827099) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42332338626565) (lf 3375457) (lf 42332338626565) (lf 42332338626565)) (node (lf 11363716799950764785684) (lf 1144046259834699888) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804653068487) (lf 963870382258569270) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367919390896) (lf 130851011411976) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 153933104447496) (lf 131954482479139) (lf 153933104447496) (lf 153933104447496)) (node (lf 94905178124558540946620442) (lf 1135019264605519888) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942147) (lf 9298276018015710412876) (lf 942147) (lf 942147)) (node (lf 140204444672231) (lf 12349259798) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 127005338427527) (lf 1135002771931029550) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023044231) (lf 9150368781461153497132) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129454227529) (lf 1130537656955863062) (lf 62129454227529) (lf 62129454227529)) (node (lf 14093884496544902398014) (lf 16376004724) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594852390) (lf 963882476215304259) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131955422757064) (lf 819754094670823476) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298226494919463764140) (lf 81372987424776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222795) (lf 3260777) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 783720896249823248) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1135017065582231616) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867123) (lf 13959790604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1335331) (lf 136350381572112) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 774711499179786280) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 1144050653250650208) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9150697582724241866934) (lf 13959987236) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 92919941079177) (lf 1116999922052169780) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 900814488306450476) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915977) (lf 12349472795) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326211) (lf 16376070260) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (node (lf 7010555477762724118670) (lf 117660831187030) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16443400389) (lf 8855355988668131672116) (lf 16443400389) (lf 16443400389)) (node (lf 140203907735787) (lf 101166882029576) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 3178869) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1144009971319816208) (lf 135802102669479) (lf 135802102669479)) (node (lf 679963) (lf 139646433230912) (lf 679963) (lf 679963)) (node (lf 139104933028069) (lf 12349194254) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88255274378863047984037892) (lf 1144006672785104936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 21475369020) (lf 963862685005905960) (lf 21475369020) (lf 21475369020)) (node (lf 16443613413) (lf 1130522262853320712) (lf 16443613413) (lf 16443613413)) (node (lf 136905775325369) (lf 108864000622662) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 128105521160329) (lf 107214598307894) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 1080958476085887020) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150634525732254580904) (lf 138003206307928) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326221) (lf 127556637229126) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 13087014976) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153092) (lf 963865983540789294) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722466349) (lf 138003206504536) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 80396297311661228071944203) (lf 3359063) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12148170899) (lf 138549404860512) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 1116992771199598646) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107217) (lf 7969885227341442498568) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10256777044238822162438) (lf 3441021) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136351858458792) (lf 131948912050192) (lf 136351858458792) (lf 136351858458792)) (node (lf 17114587351) (lf 9372026963314640552008) (lf 17114587351) (lf 17114587351)) (node (lf 66528440148023) (lf 13959856148) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 56628540203047) (lf 95668450885678) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495621) (lf 1144006672785342504) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 1130533258372415502) (lf 15638257863) (lf 15638257863)) (node (lf 68727329366109) (lf 129756332163180) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 963880277192015939) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 9371909855430677545006) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507057823917) (lf 1130537662861443182) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758472331) (lf 3490145) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025331) (lf 1144050653250650179) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571222) (lf 1116992771199860790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913395) (lf 792724803277864972) (lf 7986913395) (lf 7986913395))) (node (node (lf 153937533632520) (lf 98966985670672) (lf 153937533632520) (lf 153937533632520)) (node (lf 1466539) (lf 1117010363385823248) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 1117010363385905238) (lf 1990885) (lf 1990885)) (node (lf 136905775440055) (lf 118757322850326) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8486285992611741450374) (lf 107214463828020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 810742495222071340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 138000521805862) (lf 66528037642281) (lf 66528037642281)) (node (lf 140204310388927) (lf 972886383511928902) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 97318524510375) (lf 112163273048140) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 963869282075672628) (lf 1728595) (lf 1728595)) (node (lf 69826572574823) (lf 9076473698983914684424) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1224988445433233416) (lf 3178861) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11437260579116744491030) (lf 963864884028997648) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564384969) (lf 1080976068271767616) (lf 14564384969) (lf 14564384969)) (node (lf 68727597867061) (lf 792724803412082702) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 417827) (lf 774711505823563816) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 783718698434543656) (lf 8523341871) (lf 8523341871)) (node (lf 7047258181) (lf 2056219) (lf 7047258181) (lf 7047258181)) (node (lf 66528440393833) (lf 130852890460196) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 128104984289447) (lf 1144013272338382900) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 1080958476085624876) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 138001998282822) (lf 132506789388489) (lf 132506789388489)) (node (lf 3482023) (lf 108864805060676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 1117010363385823299) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564237461) (lf 9298122882434240004148) (lf 14564237461) (lf 14564237461)) (node (lf 140203907735727) (lf 972874285662797832) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 3162487) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 918833285130780688) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827019) (lf 1135043453861691456) (lf 1827019) (lf 1827019)) (node (lf 136905641205941) (lf 13959806990) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 95119098552453) (lf 94568939257900) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 1134999473396121640) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1130534357481406472) (lf 16443547813) (lf 16443547813)) (node (lf 136904835801273) (lf 129754721550444) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8560118005452542083208) (lf 1144014371850010678) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 9372062976718496792620) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 1507355) (lf 7449976939) (lf 7449976939)) (node (lf 3457297) (lf 15570960488) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 548871) (lf 3178773) (lf 127557845188696) (lf 548871)) (node (lf 3020251147) (lf 112155286831139) (lf 3020251147) (lf 3020251147)) (node (lf 8560262142083443753096) (lf 9297969756748374245422) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 1130522266879852612) (lf 16040943819) (lf 16040943819))) (node (node (lf 4899282953) (lf 3440973) (lf 4899282953) (lf 4899282953)) (node (lf 132503030833321) (lf 1144031964036055126) (lf 132503030833321) (lf 132503030833321)) (node (lf 134154915823764) (lf 9150666023434607001652) (lf 134154915823764) (lf 134154915823764)) (node (lf 1080995317913796782) (lf 891813890416492552) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220755) (lf 3408249) (lf 1220755) (lf 1220755)) (node (lf 9076626847213796245654) (lf 1144013269854748688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 137453853360330) (lf 963880277863219272) (lf 137453853360330) (lf 137453853360330)) (node (lf 16443547829) (lf 792716007721582612) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229502117) (lf 94564442800163) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9150485872852442087464) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 101164465217548) (lf 7986815079) (lf 7986815079)) (node (lf 1121531562716496056) (lf 891820490170613828) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068316684945203691532) (lf 136347495456832) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724082885) (lf 1144009971319963694) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630988) (lf 2056400) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624270987) (lf 3211609) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 139646433230915) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 8855337975369133785142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856721) (lf 1044949471886901256) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429642887) (lf 3383707) (lf 14429642887) (lf 14429642887)) (node (lf 1007677) (lf 1117002666804314128) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348696) (lf 9298122895628379537484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 69826975031351) (lf 891809493309505558) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100617059377319) (lf 95663954444323) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839069255) (lf 9372062974519473537064) (lf 5839069255) (lf 5839069255)) (node (lf 16577781959) (lf 1130512368053829652) (lf 16577781959) (lf 16577781959)) (node (lf 114852565098911132447113276) (lf 1108004267401068632) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 1080973874818842696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1504262754990112838) (lf 9150666020136072118318) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 139104127590573) (lf 16846340214) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 3228003) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 783718697226534928) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 9298276005921082507318) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662547) (lf 972874285931233292) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237135) (lf 13086752784) (lf 1237135) (lf 1237135)) (node (lf 4362575917) (lf 138546787385360) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 9298276023513268551766) (lf 1892547) (lf 1892547)) (node (lf 140204310323415) (lf 828753601907441700) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 57727112241189) (lf 963877534721294388) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 9297969755648862617644) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 1130522264866586662) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9408965512754617893054) (lf 1704120) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221927) (lf 1135019264605519939) (lf 131403519221927) (lf 131403519221927)) (node (lf 1990867) (lf 1144013269854847028) (lf 1990867) (lf 1990867)) (node (lf 8523735147) (lf 7969732104954111623176) (lf 8523735147) (lf 8523735147))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1144008871808172048) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 1080981565829988416) (lf 778333) (lf 778333)) (node (lf 13724918087124272316468) (lf 114361021612046) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1351717) (lf 900812295390167080) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 9297969753449839362088) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1130494775062216712) (lf 7852564549) (lf 7852564549)) (node (lf 1693419988264583256) (lf 12349390886) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 97318121808009) (lf 100060054945846) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668906183) (lf 9371846803936382615596) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 138005085290612) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211529) (lf 127556503011396) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 129757942218856) (lf 1204357)) (node (lf 11745468587) (lf 117653516058659) (lf 11745468587) (lf 11745468587)) (node (lf 614411) (lf 7896026214343152943150) (lf 614411) (lf 614411)) (node (lf 1941613) (lf 16845930564) (lf 1941613) (lf 1941613))) (node (node (lf 92368171745412) (lf 3359055) (lf 92368171745412) (lf 92368171745412)) (node (lf 131953275027624) (lf 131952334995552) (lf 131953275027624) (lf 131953275027624)) (node (lf 65426915254355) (lf 9372062981116543303732) (lf 65426915254355) (lf 65426915254355)) (node (lf 1974385) (lf 1071957875511640072) (lf 1974385) (lf 1974385))) (node (node (lf 1482901) (lf 3506553) (lf 1482901) (lf 1482901)) (node (lf 136901614297269) (lf 1116992771199516688) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 9371909869724328706120) (lf 1826911) (lf 1826911)) (node (lf 66528440377431) (lf 114361021661204) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 8412490009117514285188) (lf 1080958479508570156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 9298077839840896450600) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1130531059214909452) (lf 7449927751) (lf 7449927751)) (node (lf 1007731) (lf 972886382975057990) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856010252) (lf 138546787147840) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 112713566560397) (lf 9371846805035894243374) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 1130537661385048152) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 24740152582155) (lf 3440987) (lf 24740152582155) (lf 24740152582155)) (node (lf 64324987297813) (lf 1117024662070427760) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 9150503894947532996662) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587536) (lf 118756383326216) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5972877333) (lf 3506559) (lf 5972877333) (lf 5972877333)) (node (lf 1007679) (lf 112156629106704) (lf 1007679) (lf 1007679)) (node (lf 843877) (lf 1135019264605683788) (lf 843877) (lf 843877)) (node (lf 140204444672243) (lf 11812388886) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 127005875314855) (lf 1080959579020197934) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 783720897457799212) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1130522263792844822) (lf 1908841) (lf 1908841)) (node (lf 2089087) (lf 15839133804) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1135017070347386952) (lf 1433647) (lf 1433647)) (node (lf 12322920488879004368910) (lf 9372080992216517935150) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 9298240007368016167084) (lf 8781289765007005958152) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 25839664226311) (lf 3178857) (lf 25839664226311) (lf 25839664226311)) (node (lf 1098979476296319124) (lf 1116985074618007568) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973401673) (lf 109957605818432) (lf 5973401673) (lf 5973401673)) (node (lf 16309182643) (lf 12349177868) (lf 16309182643) (lf 16309182643))) (node (node (lf 1826959) (lf 6442999824) (lf 1826959) (lf 1826959)) (node (lf 8389107757) (lf 1135043453861691408) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 1135039055815114848) (lf 1925283) (lf 1925283)) (node (lf 9372063017957968363734) (lf 1044931881579905060) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1333122667058085896) (lf 107214464090164) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 57730333745221) (lf 819749696624312364) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803303) (lf 1130537658029604902) (lf 136905372803303) (lf 136905372803303)) (node (lf 3219847) (lf 15570763880) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971407) (lf 117654187327523) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564352197) (lf 9298059832039456702516) (lf 14564352197) (lf 14564352197)) (node (lf 7449927727) (lf 828753600028393480) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 95663954444304) (lf 105015777091735) (lf 105015777091735)) (node (lf 778315) (lf 131948912312384) (lf 778315) (lf 778315)) (node (lf 16980549875) (lf 114361558482958) (lf 16980549875) (lf 16980549875))) (node (node (lf 55528894341157) (lf 107213658783784) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028284) (lf 819747497601056808) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 1130511267736879112) (lf 16443580645) (lf 16443580645)) (node (lf 136905775554745) (lf 127554489745446) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101716705222793) (lf 963870381587324982) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035269) (lf 9371864818334892130348) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 138001864130628) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195149) (lf 1044949476047650886) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 135255768875116) (lf 1204359)) (node (lf 15772016811) (lf 6442975267) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 9371765740242601426990) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 59930564993069) (lf 1130537660177088582) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 109962438189190) (lf 3490127) (lf 109962438189190) (lf 109962438189190)) (node (lf 3557187603) (lf 136347495694403) (lf 3557187603) (lf 3557187603)) (node (lf 65426781003847) (lf 963870381587300406) (lf 65426781003847) (lf 65426781003847)) (node (lf 202317723713640) (lf 936856483759947784) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 5838659603) (lf 3375485) (lf 5838659603) (lf 5838659603)) (node (lf 136351858475188) (lf 112155286831120) (lf 136351858475188) (lf 136351858475188)) (node (lf 778327) (lf 1144024264971386952) (lf 778327) (lf 778327)) (node (lf 69827109511223) (lf 114361558532116) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30239724216359) (lf 810743601377476654) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 1080956277062631464) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 96766552924174) (lf 6912794663) (lf 6912794663)) (node (lf 2056435) (lf 13288996934) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483200005) (lf 3522861) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 139646432993344) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 9371864819434403758126) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 16846225512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217707533) (lf 3408225) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950764670996) (lf 1135043456478969976) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804116066455) (lf 9150548930943806783542) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367650955440) (lf 134149546344456) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1261056275651919880) (lf 92369915805712) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564851) (lf 1144026463994478608) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 9372062994310682837068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204444672215) (lf 7305793441184017317910) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 127005875298439) (lf 1144009973803499566) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575462789314) (lf 9297942734051098345516) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500738633) (lf 16845553686) (lf 66527500738633) (lf 66527500738633)) (node (lf 14093884496544365527102) (lf 16510222454) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 2617319431) (lf 2617319431)) (node (lf 11142328842320922066958) (lf 112156629106723) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16107839692) (lf 9297978767246163886132) (lf 16107839692) (lf 16107839692)) (node (lf 9298240007367613317292) (lf 792716006916276232) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745222791) (lf 3309929) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 810742494416699408) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967257) (lf 1144024264971190336) (lf 8120967257) (lf 8120967257)) (node (lf 66528306159669) (lf 127552744914956) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 303139) (lf 138549404860432) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 774711501327269928) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 1144052852273938528) (lf 1876069) (lf 1876069)) (node (lf 9372063017957162926262) (lf 118758262374436) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 128104447402149) (lf 1135006073083625524) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101460469257547055112) (lf 918828887084367916) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136904835915945) (lf 12349472891) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 16510287990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715651750) (lf 1080981569252753494) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14161584277) (lf 9150503893848021368884) (lf 14161584277) (lf 14161584277)) (node (lf 132507192090799) (lf 882802293115224072) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 3195253) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 819754091852234768) (lf 135802102669463) (lf 135802102669463)) (node (lf 614427) (lf 1117024657037197376) (lf 614427) (lf 614427)) (node (lf 16980582645) (lf 7305793436785970806798) (lf 16980582645) (lf 16980582645))) (node (node (lf 88255274414891845003001860) (lf 783720904101576748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 92365419708456) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1130531058946473992) (lf 15906676933) (lf 15906676933)) (node (lf 136905641238745) (lf 13960151216) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6789194545579406164104) (lf 1080963977066709046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668971721) (lf 1116987273641721900) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579047833768) (lf 130854232637467) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375377) (lf 1044953874765250648) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 131952334995520) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052438445024641036) (lf 95663954591790) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792429645) (lf 138004548681836) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9597722763) (lf 3424599) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 138546787385411) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151174) (lf 1135007169977516086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107185) (lf 8560181037701221892104) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 3473789) (lf 12282159251) (lf 12282159251)) (node (lf 516157) (lf 136347495432208) (lf 516157) (lf 516157)) (node (lf 1827031) (lf 9372062992111659581512) (lf 1827031) (lf 1827031)) (node (lf 69826975260759) (lf 90170020102166) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88859811120685952419553314) (lf 95662008434734) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15369609413) (lf 9150666016837537234984) (lf 15369609413) (lf 15369609413)) (node (lf 15638257831) (lf 1130537656418992142) (lf 15638257831) (lf 15638257831)) (node (lf 14020088513050675347548) (lf 130855843790958) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 963880284506996808) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697804) (lf 1080959575597514798) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104396091597) (lf 1130538762373087342) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988677) (lf 3514795) (lf 11610988677) (lf 11610988677)) (node (lf 99517816152213) (lf 1144050657881211000) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 1135007169977778230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986896979) (lf 828753600296828940) (lf 7986896979) (lf 7986896979))) (node (node (lf 221203) (lf 98960543219728) (lf 221203) (lf 221203)) (node (lf 2056371) (lf 1135024762163740688) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 1135024762163822678) (lf 1876163) (lf 1876163)) (node (lf 136905775308983) (lf 127553416003606) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8486322021408760414342) (lf 900818886352986164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 7379508371979579588652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129453998121) (lf 138001058676774) (lf 62129453998121) (lf 62129453998121)) (node (lf 1148555360443678942) (lf 13289062470) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 97318524510351) (lf 1080976071694614604) (lf 97318524510351) (lf 97318524510351)) (node (lf 7718232147) (lf 98962489475124) (lf 7718232147) (lf 7718232147)) (node (lf 7584211047) (lf 82472499068936) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224988445433233416) (lf 3195245) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11437512784544503578662) (lf 94564442800144) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885015) (lf 1117004865827602496) (lf 16711885015) (lf 16711885015)) (node (lf 66528306044981) (lf 828753600431046670) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1351843) (lf 92363272028195) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 783718700582027304) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1130480481410842632) (lf 7047258149) (lf 7047258149)) (node (lf 66528440393817) (lf 101166882275366) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 101716168335497) (lf 1144013269854871604) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 1116987273641459756) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 16846028976) (lf 132506789388457) (lf 132506789388457)) (node (lf 3514795) (lf 972891881875374148) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1140924423) (lf 3342663) (lf 1140924423) (lf 1140924423)) (node (lf 8781505959233624260750) (lf 1117010368419266646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449493) (lf 1080962874132398132) (lf 16443449493) (lf 16443449493)) (node (lf 140203773485231) (lf 1044931879700856840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3556941843) (lf 3211639) (lf 3556941843) (lf 3556941843)) (node (lf 135801968320663) (lf 98962489376784) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 1144050653250650176) (lf 2056415) (lf 2056415)) (node (lf 16712114357) (lf 9076770939857856561166) (lf 16712114357) (lf 16712114357))) (node (node (lf 125905692598437) (lf 94562496806956) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 1144006672785080360) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1130537656016338952) (lf 15369543845) (lf 15369543845)) (node (lf 1121531563521933528) (lf 130854233178222) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8560118009301034123400) (lf 1144014369366499382) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 810743594733699118) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 109412288176133265261412394) (lf 1507451) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490065) (lf 15839395948) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 130856380121176) (lf 77978150488493595035746308)) (node (lf 7181017131) (lf 112161125400640) (lf 7181017131) (lf 7181017131)) (node (lf 1663051) (lf 9371756733043346669614) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1130531062973005892) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760605864921497911300) (lf 3457357) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318457409704) (lf 1144031961552699459) (lf 97318457409704) (lf 97318457409704)) (node (lf 134154513055892) (lf 9298239976024551850036) (lf 134154513055892) (lf 134154513055892)) (node (lf 1144046262788374702) (lf 114361558433800) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12147925139) (lf 3424633) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 100059853537296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 8855401035659521736776) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618513076) (lf 90169885884436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125906229436549) (lf 94568939520044) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 9298059825442386935848) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 101164466003980) (lf 7047274567) (lf 7047274567)) (node (lf 1121530463204868280) (lf 1044942877501489220) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856059428) (lf 136352529055808) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306155323595) (lf 900815589428756526) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824881924623630630956) (lf 1130531064315183192) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624500363) (lf 3277145) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 139651063988320) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 9298059833138968330294) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507057856689) (lf 1062963870396416008) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429905047) (lf 3408255) (lf 14429905047) (lf 14429905047)) (node (lf 516147) (lf 1135017065582231568) (lf 516147) (lf 516147)) (node (lf 193520556818524) (lf 9371909871923351961676) (lf 193520556818524) (lf 193520556818524)) (node (lf 113039213253971786519593014) (lf 114361021677590) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 96218610196615) (lf 95668451147822) (lf 96218610196615) (lf 96218610196615)) (node (lf 6912925767) (lf 9372080988917983051816) (lf 6912925767) (lf 6912925767)) (node (lf 16577781927) (lf 16845537300) (lf 16577781927) (lf 16577781927)) (node (lf 16980590836) (lf 14496956504) (lf 16980590836) (lf 16980590836)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 1117002666804314179) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1504253957554880526) (lf 9372026949020989390894) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 130307497500845) (lf 76974940848136) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 3260771) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 810740295393411088) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769431) (lf 9372080996614564446262) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443662515) (lf 1044931879969292300) (lf 16443662515) (lf 16443662515))) (node (node (lf 1564823) (lf 112161125400592) (lf 1564823) (lf 1564823)) (node (lf 8389140541) (lf 139646433230864) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 9372062999808240975958) (lf 1892515) (lf 1892515)) (node (lf 140204310323383) (lf 91270471270436) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 57727112241161) (lf 98962489376803) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 9371756731943835041836) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751456828358694338600) (lf 1130531060959739942) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162371) (lf 1071975470918910040) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 1135019269370642508) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728659) (lf 7896107282434980642868) (lf 1728659) (lf 1728659)) (node (lf 69826438324271) (lf 8560027915313891016712) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 3375473) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 810743593928343568) (lf 101717107957911) (lf 101717107957911)) (node (lf 761939) (lf 1117010363385823296) (lf 761939) (lf 761939)) (node (lf 139104933028083) (lf 972874286065451022) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29140078370853) (lf 918826693899681832) (lf 29140078370853) (lf 29140078370853)) (node (lf 2089151) (lf 819747495453573160) (lf 2089151) (lf 2089151)) (node (lf 7852564517) (lf 96766150270984) (lf 7852564517) (lf 7852564517)) (node (lf 1693419988264484952) (lf 107763280150566) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 128104984289445) (lf 107214598045750) (lf 128104984289445) (lf 128104984289445)) (node (lf 119310502125705) (lf 918828888426643500) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803241) (lf 1441819) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293449) (lf 129755526299716) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3473689) (lf 134155988795496) (lf 1335429)) (node (lf 11611234443) (lf 117658683621440) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 819750796135940142) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 138002669551686) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 109960357789828) (lf 3408207) (lf 109960357789828) (lf 109960357789828)) (node (lf 131953275011240) (lf 131948912312387) (lf 131953275011240) (lf 131953275011240)) (node (lf 65426915254343) (lf 9372080995515052818484) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946281) (lf 1098979473275912200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925125) (lf 3539321) (lf 12147925125) (lf 12147925125)) (node (lf 136901614297257) (lf 1135007169977434128) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510338135) (lf 1080973869248675912) (lf 6510338135) (lf 6510338135)) (node (lf 66528440377399) (lf 972874286468104212) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 8412526037914533249156) (lf 1135001675037114412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 963862685677174824) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 1130537656284774412) (lf 7449927719) (lf 7449927719)) (node (lf 1007723) (lf 1044943977013116998) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630585349) (lf 3440941) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 138551552344128) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 918829987938271278) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 16846094424) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42332338626571) (lf 3473755) (lf 42332338626571) (lf 42332338626571)) (node (lf 11363464594523139899412) (lf 1135039058432458864) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804116164807) (lf 9298077847537477845046) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367919587504) (lf 127552476479496) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972877321) (lf 3539327) (lf 5972877321) (lf 5972877321)) (node (lf 417835) (lf 1080976068271767568) (lf 417835) (lf 417835)) (node (lf 876647) (lf 1144026463994642508) (lf 876647) (lf 876647)) (node (lf 136905775538391) (lf 891813891356016662) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100617059360903) (lf 1116988376039227438) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 783720899605282860) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642343) (lf 1130533258909286422) (lf 66528037642343) (lf 66528037642343)) (node (lf 14093884496544902529118) (lf 1108016362028974190) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7231862348606289805445) (lf 3473719) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 1144024269602144328) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178579145) (lf 819754092523339828) (lf 132505178579145) (lf 132505178579145)) (node (lf 8855504637150434525356) (lf 78074452492296) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140973575) (lf 3211625) (lf 1140973575) (lf 1140973575)) (node (lf 1098977826827436180) (lf 1134999473395925008) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901719) (lf 1080973869248479296) (lf 8120901719) (lf 8120901719)) (node (lf 9224480056519836713138) (lf 7305793435686459179020) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966513807) (lf 13087014928) (lf 14966513807) (lf 14966513807)) (node (lf 1564735) (lf 1144050653250650128) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1144046255204073568) (lf 1990851) (lf 1990851)) (node (lf 9372063017957968363702) (lf 11812503588) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1333122667058069512) (lf 1080962874132160564) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 48933166948361) (lf 9297978762848117375020) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404873) (lf 1130538757541249062) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293443) (lf 15839199340) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 105015105872015) (lf 117658683703382) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443449555) (lf 9371846808334429126708) (lf 16443449555) (lf 16443449555)) (node (lf 8523735087) (lf 7969741112153366380552) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 3506545) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 1080959575597105168) (lf 135802505339063) (lf 135802505339063)) (node (lf 778267) (lf 136347495694400) (lf 778267) (lf 778267)) (node (lf 139104664576181) (lf 972878684111962126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88253503491431971867082756) (lf 1134999476013858856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028284) (lf 900812289283194920) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 1130512367248523272) (lf 15638241477) (lf 15638241477)) (node (lf 136905775456473) (lf 129753513033766) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128105521225897) (lf 100066497658934) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455598217) (lf 963864884700430380) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063144) (lf 138001998348358) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244301) (lf 13960265798) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 135256305746036) (lf 1335431)) (node (lf 15771984011) (lf 10939531328) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 900815587818078254) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1130538759688732742) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 109962438189188) (lf 3539279) (lf 109962438189188) (lf 109962438189188)) (node (lf 7717953587) (lf 136352529055840) (lf 7717953587) (lf 7717953587)) (node (lf 47834326425623) (lf 100062001102902) (lf 47834326425623) (lf 47834326425623)) (node (lf 202317723697256) (lf 107761266884616) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 5838659591) (lf 3391869) (lf 5838659591) (lf 5838659591)) (node (lf 1116994424628740264) (lf 117653516058640) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8523604055) (lf 9150666034429723279432) (lf 8523604055) (lf 8523604055)) (node (lf 66528440279127) (lf 12349243412) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 56628540153895) (lf 819750800632234030) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713432342661) (lf 1116985074618466344) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 101164599435278) (lf 16040927463) (lf 16040927463)) (node (lf 2056427) (lf 118761215885400) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 139651063988288) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 963865984212058158) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 1130537662727225452) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797121270128132100) (lf 3440993) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740197) (lf 1135043453861691459) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 9298122883533751631926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085497268139327664) (lf 135249057988616) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 153937533648916) (lf 94568939094032) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564843) (lf 117654187327504) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 9372081008709192351820) (lf 1892581) (lf 1892581)) (node (lf 140204444672183) (lf 1044949472826425366) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6715398561535624495238) (lf 98966985769012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963880284776317062) (lf 9371729710346070769708) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731139051561) (lf 1071946878649925659) (lf 57731139051561) (lf 57731139051561)) (node (lf 115457101795695841518534718) (lf 891820490707484740) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 112161125564492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16107839688) (lf 900818886352961588) (lf 16107839688) (lf 16107839688)) (node (lf 1957999) (lf 828744803935240200) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 3342697) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424633258007) (lf 94562295316496) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 963882476215304256) (lf 8120901705) (lf 8120901705)) (node (lf 68727329415221) (lf 7305586271203111387150) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 319523) (lf 138546787147792) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 9150359772062875484200) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 9372081028500401651824) (lf 7315726437) (lf 7315726437)) (node (lf 9372058511608756486326) (lf 127554355527716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101716705222823) (lf 1135006070465912884) (lf 101716705222823) (lf 101716705222823)) (node (lf 12101532535098123534344) (lf 963864884029161516) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 128108608430249) (lf 16845832368) (lf 128108608430249) (lf 128108608430249)) (node (lf 3416479) (lf 936857587298123844) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 8781442908838841073806) (lf 1080981565829988419) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443400341) (lf 9298077846437966217268) (lf 16443400341) (lf 16443400341)) (node (lf 140203907735783) (lf 891809492369981448) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161436819) (lf 3277173) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 98960341893136) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 1135039055815114816) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028021) (lf 972891878251495438) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88255274414894044026257412) (lf 819749701120606252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 1080956277062369320) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1130533257969762312) (lf 15906676901) (lf 15906676901)) (node (lf 136905641238713) (lf 118759605272664) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8560118009301034123428) (lf 1135007172595253302) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119311039013001) (lf 1135001672419639340) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150666052578913616040) (lf 138004682702958) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408145) (lf 1108004269548552280) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 131948912074816) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124496039062568972) (lf 1080959575597252654) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68726792429613) (lf 138004682899566) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11476770955) (lf 3473751) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 138551552344160) (lf 12282388627) (lf 12282388627)) (node (lf 103366625961301253300994070) (lf 1144014369366474806) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192074449) (lf 9076689871766028861448) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642899) (lf 3506557) (lf 14429642899) (lf 14429642899)) (node (lf 499763) (lf 138546787123216) (lf 499763) (lf 499763)) (node (lf 2089183) (lf 9372081006510169096264) (lf 2089183) (lf 2089183)) (node (lf 69826975260727) (lf 9076545764274534137878) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88859811084653856798556166) (lf 107214061174830) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931077) (lf 9298239969427482083368) (lf 13758931077) (lf 13758931077)) (node (lf 16577847527) (lf 16845488142) (lf 16577847527) (lf 16577847527)) (node (lf 14020088513050675347516) (lf 1704112) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074084997) (lf 3522863) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 109962102308936) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 1116988373153349678) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091565) (lf 16846274670) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472325) (lf 3539297) (lf 13758472325) (lf 13758472325)) (node (lf 134702322573461) (lf 1144052854756982908) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061472918) (lf 1144014369366736950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896947) (lf 91268860657676) (lf 7986896947) (lf 7986896947))) (node (node (lf 221195) (lf 100066497314832) (lf 221195) (lf 221195)) (node (lf 2056363) (lf 1144031961552699408) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1144031961552781398) (lf 1876131) (lf 1876131)) (node (lf 140204310421719) (lf 130851950936086) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8486322024707295297670) (lf 900827139937992756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 7527082324569524437036) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1130511269750145062) (lf 66527500509225) (lf 66527500509225)) (node (lf 1148555360443678910) (lf 118761215950936) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221931) (lf 1117004865827602499) (lf 131403519221931) (lf 131403519221931)) (node (lf 5839151123) (lf 1080962874132135988) (lf 5839151123) (lf 5839151123)) (node (lf 8523751535) (lf 792723703497785352) (lf 8523751535) (lf 8523751535))) (node (node (lf 149534722342924) (lf 3244397) (lf 149534722342924) (lf 149534722342924)) (node (lf 11437512784544503578646) (lf 1080958476085461008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762043081) (lf 1135019264605519936) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329300533) (lf 936839991487938574) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1368227) (lf 92369916002344) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 9297942731852075089960) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1130481580922486792) (lf 7852630117) (lf 7852630117)) (node (lf 66528440295513) (lf 1044931881714122790) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 128105521160359) (lf 1144021519816441908) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311039013063) (lf 1135001672419377196) (lf 119311039013063) (lf 119311039013063)) (node (lf 136904835899593) (lf 138003206242392) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 1044949475913433156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1140924421) (lf 3457353) (lf 1140924421) (lf 1140924421)) (node (lf 97318524526761) (lf 1135024764781297750) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443285653) (lf 1116991671688233012) (lf 16443285653) (lf 16443285653)) (node (lf 140203773452463) (lf 1062946278210371592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3556941829) (lf 3252619) (lf 3556941829) (lf 3556941829)) (node (lf 7010591510958326464662) (lf 1080962874132037648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 1144052852273938496) (lf 1728715) (lf 1728715)) (node (lf 16980549861) (lf 118756785979406) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517145063557) (lf 107213926957100) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 7896107275837910876200) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 1130538755527983112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1121531563521933496) (lf 134152768061556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8560118009301034107016) (lf 1144021519950659638) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560226109437932765320) (lf 7527082325669036064814) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 2056376) (lf 16040960235) (lf 16040960235)) (node (lf 3522833) (lf 15973613678) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1106053) (lf 3277079) (lf 134154915053656) (lf 1106053)) (node (lf 3154468875) (lf 112155286855744) (lf 3154468875) (lf 3154468875)) (node (lf 630859) (lf 819750793988456494) (lf 630859) (lf 630859)) (node (lf 15772246187) (lf 1130537660042870852) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261111943) (lf 3490125) (lf 110512261111943) (lf 110512261111943)) (node (lf 1080961229026328744) (lf 1144031966183538774) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 134154915709076) (lf 9372026952319524274228) (lf 134154915709076) (lf 134154915709076)) (node (lf 1144046262788341934) (lf 972878683709308936) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12147925125) (lf 3449251) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 900819985864507408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 9150548940839411433544) (lf 8389402717) (lf 8389402717)) (node (lf 2023543) (lf 101166882127892) (lf 2023543) (lf 2023543))) (node (node (lf 6641602578041397330052) (lf 94564442988588) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940561512800755778) (lf 9371846801737359360040) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274535) (lf 138001058463756) (lf 7047274535) (lf 7047274535)) (node (lf 1024123) (lf 13154779204) (lf 1024123) (lf 1024123)))) (node (node (node (lf 872488965) (lf 3457321) (lf 872488965) (lf 872488965)) (node (lf 11068532857727317475340) (lf 138546787123235) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082829) (lf 8855337970971087274030) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016382146554406048989228) (lf 1130533263338471512) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 909820592747806859) (lf 3359067) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64324987412517) (lf 1117024657037197347) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 9371846809433940754486) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057660081) (lf 1107999866670202888) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870385950048390) (lf 3441023) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 1144024264971190288) (lf 516139) (lf 516139)) (node (lf 193520556818520) (lf 1080976068271931468) (lf 193520556818520) (lf 193520556818520)) (node (lf 113038991888536552793096246) (lf 972874286602321942) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 127005338443943) (lf 95663954616366) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839052807) (lf 6641611587432091074604) (lf 5839052807) (lf 5839052807)) (node (lf 15503777959) (lf 96767089795094) (lf 15503777959) (lf 15503777959)) (node (lf 16980590828) (lf 1062977067220303976) (lf 16980590828) (lf 16980590828)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 1117002671837872200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1504262754990112782) (lf 9298276001523035996206) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 139104127393965) (lf 792711608869699592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25839664226315) (lf 3309923) (lf 25839664226315) (lf 25839664226315)) (node (lf 828761849185206420) (lf 92363272028176) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510288983) (lf 918844280247222336) (lf 6510288983) (lf 6510288983)) (node (lf 16577880275) (lf 11812306956) (lf 16577880275) (lf 16577880275))) (node (node (lf 1826967) (lf 6442737680) (lf 1826967) (lf 1826967)) (node (lf 4094074925) (lf 1135039055815114768) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 9372081014206750490710) (lf 1990891) (lf 1990891)) (node (lf 140204310192311) (lf 101166882258980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57727112224777) (lf 98966986031156) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964745) (lf 819749694476828716) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487591464) (lf 1130533259983028262) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3187075) (lf 1108004267937939544) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 1144026466477916236) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 900818887963639860) (lf 16309215443) (lf 16309215443)) (node (lf 7449960495) (lf 90169080578056) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422724115) (lf 3408241) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669491) (lf 819750793317302288) (lf 135802102669491) (lf 135802102669491)) (node (lf 761931) (lf 1135024762163740736) (lf 761931) (lf 761931)) (node (lf 16712114419) (lf 1044931880103510030) (lf 16712114419) (lf 16712114419))) (node (node (lf 29139809902597) (lf 92369916264488) (lf 29139809902597) (lf 29139809902597)) (node (lf 175926223028284) (lf 7379517376979811090472) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 138000521560072) (lf 6778560549) (lf 6778560549)) (node (lf 1693419988130267224) (lf 13960003622) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 101716168319113) (lf 900827140072210486) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 9150503889449974857772) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 1441915) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326217) (lf 134153572876356) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 135255500439656) (lf 1597573)) (node (lf 15772000427) (lf 117653516083264) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 9150404811357684154414) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 1130522267014070342) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 900812293645844612) (lf 3440975) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 131954482479200) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 900819985864589366) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792662171752) (lf 12349145096) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 136901614280873) (lf 1144014369366392848) (lf 136901614280873) (lf 136901614280873)) (node (lf 794719) (lf 1117002666804510792) (lf 794719) (lf 794719)) (node (lf 69827109511271) (lf 11812372500) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 8412526040113556504708) (lf 1135001672419401772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940561512599404548) (lf 9150548923247225389096) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798663) (lf 9395462156) (lf 7986798663) (lf 7986798663)) (node (lf 2072827) (lf 1062958375522631750) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 139646432968739) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 9150503890549486485550) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1130533264412213352) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 24740152582149) (lf 3318163) (lf 24740152582149) (lf 24740152582149)) (node (lf 11363716799950764785700) (lf 1144046257687216240) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116164759) (lf 9371864823832450269238) (lf 135804116164759) (lf 135804116164759)) (node (lf 8892402629997261095088) (lf 129751499767816) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972860937) (lf 112161125400643) (lf 5972860937) (lf 5972860937)) (node (lf 417819) (lf 1117004865827602448) (lf 417819) (lf 417819)) (node (lf 942183) (lf 9298239989218691383372) (lf 942183) (lf 942183)) (node (lf 136905775538359) (lf 114361558548502) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 127005875364007) (lf 1135002774548742190) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 8855220876281263800364) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642341) (lf 1130534358420930582) (lf 66528037642341) (lf 66528037642341)) (node (lf 14093884496544902529086) (lf 15973351534) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (node (lf 11142112669538808283150) (lf 963882481382768716) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027423944) (lf 7527091336166825705524) (lf 14027423944) (lf 14027423944)) (node (lf 9298240007368015970476) (lf 792714907404632072) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3154255887) (lf 3228009) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296204436) (lf 1144006672784883728) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769417) (lf 1117002666804314176) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007157) (lf 972891878117277708) (lf 2007157) (lf 2007157))) (node (node (lf 122058542596238) (lf 131952334995472) (lf 122058542596238) (lf 122058542596238)) (node (lf 4362592311) (lf 1144052852273938448) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1135043453861691488) (lf 1990819) (lf 1990819)) (node (lf 9372063017957968232630) (lf 12349374500) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 101716168335525) (lf 1116991671687995444) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 9371765739143089799212) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 16845684774) (lf 132506789404841) (lf 132506789404841)) (node (lf 3318163) (lf 15973417070) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 117654187327555) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352149) (lf 918833286473154612) (lf 14564352149) (lf 14564352149)) (node (lf 110621361578709332567834670) (lf 91268592222216) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161191059) (lf 3359091) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1135002771930857488) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 138546787385408) (lf 680011) (lf 680011)) (node (lf 16443662517) (lf 1098979473678565390) (lf 16443662517) (lf 16443662517))) (node (node (lf 88255274414894044227608610) (lf 1144006675268616232) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 21475369022) (lf 918826688061112360) (lf 21475369022) (lf 21475369022)) (node (lf 15638241445) (lf 138002669043720) (lf 15638241445) (lf 15638241445)) (node (lf 136905775456441) (lf 130853024677926) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128104984289417) (lf 100062001127478) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906181) (lf 9298122878036193493036) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855486620552901755048) (lf 13960151067) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293453) (lf 118760544075846) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 6442999872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 918829986595995694) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 16845946950) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739467) (lf 3195219) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 138546787385379) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003799) (lf 1080963973643763766) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192107241) (lf 936857583271591944) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 3416479) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475176) (lf 6442975248) (lf 136351858475176) (lf 136351858475176)) (node (lf 1040479) (lf 9298239987019668127816) (lf 1040479) (lf 1040479)) (node (lf 66528440279095) (lf 107762072190996) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 30239724199943) (lf 95661806960675) (lf 30239724199943) (lf 30239724199943)) (node (lf 15369576645) (lf 1134999473396383784) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 1130511268139532302) (lf 16577798375) (lf 16577798375)) (node (lf 2072701) (lf 127557308907624) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 963880277192015907) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 9298122879135705120814) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057823949) (lf 16846258284) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11610988683) (lf 3473761) (lf 11610988683) (lf 11610988683)) (node (lf 101716973740181) (lf 1144050655733727352) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 1080963973644025910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1990771) (lf 828744804203675660) (lf 1990771) (lf 1990771))) (node (node (lf 153937533648904) (lf 95668450738192) (lf 153937533648904) (lf 153937533648904)) (node (lf 2056383) (lf 1080981565829988368) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 1080981565830070358) (lf 1925349) (lf 1925349)) (node (lf 136905775440087) (lf 13959872534) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8486322024707362447522) (lf 98960543318068) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035937878814244998) (lf 6715425585324827770924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642313) (lf 16845668388) (lf 66528037642313) (lf 66528037642313)) (node (lf 140204310388959) (lf 13154844740) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567594819598) (lf 112156629106755) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131955422757064) (lf 918833285130879028) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584211051) (lf 936831194992132104) (lf 7584211051) (lf 7584211051))) (node (node (lf 9346855575561) (lf 3391851) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 918828887084204048) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449987498056) (lf 112156629106752) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727597867109) (lf 828752500919402510) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 352291) (lf 139648916504592) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 9297933724652820332584) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 9372081032898448162936) (lf 7852597349) (lf 7852597349)) (node (lf 2039929) (lf 129753378816036) (lf 2039929) (lf 2039929))) (node (node (lf 97318121824393) (lf 1135014320561684532) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 94564442964012) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803301) (lf 138001864065092) (lf 136905372803301) (lf 136905372803301)) (node (lf 3449251) (lf 9076689904751377694788) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959783715651726) (lf 1080981571400237142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443449541) (lf 963869282746941492) (lf 16443449541) (lf 16443449541)) (node (lf 132507192058031) (lf 114361021562888) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 945853788350218387) (lf 3309941) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968418967) (lf 900818886352863248) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 1144046255204073536) (lf 1827027) (lf 1827027)) (node (lf 16712114405) (lf 1071971070053826574) (lf 16712114405) (lf 16712114405))) (node (node (lf 99517413531813) (lf 94562295316515) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 1116985074618204200) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1071931485487063048) (lf 16443547845) (lf 16443547845)) (node (lf 136905641107641) (lf 127555698294888) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8560081976655523119240) (lf 1135007169977540662) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 1144008871808598060) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 138005085356148) (lf 1925227) (lf 1925227)) (node (lf 3440913) (lf 14497218648) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 131954482479168) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124504285601153036) (lf 1116988373153087534) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 59930162339885) (lf 138005085552756) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13624254603) (lf 3490135) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 139646433230883) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 7896107283534492270646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 108860778528776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 139646432968720) (lf 499755) (lf 499755)) (node (lf 1585320401457348696) (lf 963882476886474828) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 69826975162455) (lf 91269531746326) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88859811120682653817520134) (lf 918829992434565166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 9372026945722454507560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 1130494775867523092) (lf 16040911047) (lf 16040911047)) (node (lf 14020088513050675216444) (lf 1044953872617767000) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 109957605818435) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 1135002771931267118) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057627309) (lf 1130538762775740532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835717) (lf 3162467) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973625493) (lf 1144052852273938499) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 9150666024534118629430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395719213236274) (lf 101166882062348) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1220749) (lf 10939269136) (lf 1220749) (lf 1220749)) (node (lf 137451705614506) (lf 131948912312336) (lf 137451705614506) (lf 137451705614506)) (node (lf 1925351) (lf 9150666042126304673878) (lf 1925351) (lf 1925351)) (node (lf 140204310421687) (lf 135249997512726) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1384489) (lf 918833285130903604) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 810742497369554988) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487820872) (lf 1130512369261789222) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 1148555360443547838) (lf 127557308973160) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 105015240155303) (lf 1117004870861127756) (lf 105015240155303) (lf 105015240155303)) (node (lf 12470512451469747699730) (lf 1116991671687970868) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 69826572574767) (lf 828752500516749320) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 149534722342920) (lf 3260781) (lf 149534722342920) (lf 149534722342920)) (node (lf 11437512780695877238806) (lf 1116987273641295888) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 1144026463994478656) (lf 16711885001) (lf 16711885001)) (node (lf 13724936103172250681444) (lf 91268994875406) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1400995) (lf 92363473551400) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 810740296198815784) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 1130484879457419272) (lf 7315693637) (lf 7315693637)) (node (lf 66528306077785) (lf 11812519974) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 128104447402121) (lf 100059853537315) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 1144008871808335916) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 138004279984232) (lf 136904835899561) (lf 136904835899561)) (node (lf 3383707) (lf 13960249412) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2751602697) (lf 3375437) (lf 2751602697) (lf 2751602697)) (node (lf 132503030849709) (lf 1135024762163740739) (lf 132503030849709) (lf 132503030849709)) (node (lf 134154915823812) (lf 1135006070466150452) (lf 134154915823812) (lf 134154915823812)) (node (lf 1144046262788374758) (lf 11812274184) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1243022085866012676) (lf 3277175) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076653869361651925158) (lf 1116991671687872528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 918844281589432392) (lf 2056403) (lf 2056403)) (node (lf 139104664461493) (lf 130851414065166) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229469349) (lf 918828892922937388) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 900812290893873192) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 16845438984) (lf 1892455) (lf 1892455)) (node (lf 1121531563521802424) (lf 135252279689334) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1400875) (lf 109955995164736) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 810743596881182766) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 1130512371275055172) (lf 15906726091) (lf 15906726091)) (node (lf 3391763) (lf 16376266868) (lf 3391763) (lf 3391763)))))))
set_option maxRecDepth 524288 in
private def p44035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0a8c8c6970b2a1a0a8c7c489231b0b44093518b84260cfa8c4c02d22e5461e0aa8593033d43662cd90d8a30b0ddc0aa8593033e0ea416884890ea1460e1bb858f091a0ea28c0c1eb012545fe117833ea2fb22bc411517b89f210da8bcc5470d0145de2e29175a22a232a8b9c3750ac60e3225ec74d0cf6154225dc4bb09ee12f2819c075206545c623084b8a2df1b042bb8550a2cb0b5c8b2516d8b1e12641d447e5915e1f92182c06501210c0e1818333060945ae01c8752a2d315ac3ba85f0a2cb05548b251678f7e1a22254c4a9077145962c3805d033d458e360876b0ea10ece1bf83b2900f238c403516183e20fe404943b780de0eda086c17d021a0b3a848c0752121457e8ae8c6106962ee28aec34506820d0c5e1515b8072022c00880c2a2b31cd4869465382b6010c0c3464f8ca614dc32751578f0e142405990f30c4208a48aac91b105f23ac417483390ce20ca8a9c5850b8945461008254a29f15ec0c7447388e6140a8a6c6c10e09452e36091498aee1c128a3c11b01e20b34189514585da0b9c19f514386b60bf277bc0cf0cc23bda81ac2550f1240d20b8c153005e08840b8514182160b2a3a9c09b01851d3e3a785410ea544fe0ae81bd8b4a06f289ec0d5041a026c123513b8c2a3fea42bc33110ce215a89cc51b096944de16e9135924e212e483884aa2671d343a582fb096d44c623186cca25f21dc479c91111e544b60af820d004544ae00a8550a2530ddc03083a8a24f205c47ac8e311e944960ae85a10aa1204e042881312221f8a891c687119540ae3c3902aa24315443c986c70a05447e198885b1246214288ec153210e05d248ac35106d11f5648a87d51166148a482c9190ec61f5e3eb8904a2370d143ce511986ea0e2a88bc811222b243c43a511382a605c23cec7870f394446032808ca21f07d40fe81a5011944363c383490f391b0e3c986c2a217412434146c38d86140a884c55907961712883c7010f49441620385050835440e28e83650f8144068768522a1ff0e4421c50fd8f2214643a387bea1f7178c22686b4a1f30d4486350f78dfa1bac2a850f58f121c443d650f3869618843d050f1868a141c28690ef8a4a43b61b68421917222ec431441d883a139c21050eb8f1e1bcc3d450e98a12185481550e78cba3ff23d3c78f0f4a1e9c36085710aa102560ad803d0af20b040f3818c8127025400380928f97019404947c9800a1f2c3e450e58c06104a1ddc0730775438e3c8872b0f7e13dc36650e18a4a1ecc86fd0271161437645a880b920e202a1ddc37f0966168c1dd50db86c61f0a86cc15d05de07740dd50d78ab605c286ac15d21a9206e1bf881aa1ab075417781baa1a70d7c3de50d18d0617f412350cf88e2140a866c29f067d432e37d8780a1930a5c17f50c7868a0db2862c90f1195430e0758126a1830d0c80f47c38f221f0a1dac37f076942fe230850291c3243c47047cf8f9e23da85ed0b7119942ee2bd804b073d42e64578870a0771aa481d50b79222204a1dac4a907ba0ed285ac599215d206e25483dd07711f4e3e9881a84bf097c12c833e91a32344452c8e311493eb62c085831f5942ce1bf83b4a15f0dfc1db503386fe42ba3cdc7870f3522468198890a1631e440de85a10b4a1f0a857c5a7076d42b62d281baa15705740de50a9841609f413b488b9116248c45850a78212040c01150a58a8e1c12851c20b04ed42861bf83baa13f423c292509d86fe169c1dd509b82ba169c0de50998caa1a4284bc60b0d2123f6230848490db02d443687ed91fa1fb284ac92311152016471880491bb23f446e4845908a352c31f8bf4908b18ec3238bf08fbb1f7442250938f1e1e9a435c91110d542462d381ba9133248c44c47d98fb22242415c9171055423e81488b2a11b4224251489f9176227a845c7d71135422644f88bb109d421e43888af10314086299902110d11ef63c887bca10b21ac48888cca10714cc81088d8a1031b641a4879ea0ff17f43255073a0e61a42490c843120e246241fc921124620fa83ec20b04e517d6105864502f6090a2f9c5f30a6a17d283dc5410a8e19fa83cc5350a6e19fa83bc59d0e9941d632e906f0d2641ce490892311c941c634888e98fb223a2837c7890a2e19743d6506d863a0b72835c30720d30ce413d506782be058419f506584160912831c0c504f5407e3c4865d203d41862078502a0bf1e3c32387a88fbf1f7c42382dca0bb0d3c81e505ba0860da23fdc86301ba1f6e3ed87faa0b305dc120505790ba210648b8840a0ab0e041c18502a0a70ad482450518d9e120a827c37f0b3e01cc1db504d8c2e08a2825c2972093082c19f504781f204d2822c7870db20da43ce9043a0522172812c7870696185c34888e511ce1f7c3ea888b122a1e842719024a083091c122903f82ee0a2a81ec29105b940ee0f6828aa0732044343c90f10391a16342853f0d0d40de1b488658fba219241ec7dd107922fe3c485170f651f1e3e388bf0a6540d681787b2a06723ac494503184aa40be494883991d620e241ac923106940b62308482a0571a443d088e72053245c48a502792462482812c4e7088d408e29988cb2043243c45f501f86a6145c3d9901d86da406e490892310b50dc6287852486df0dc418d836ea03319843494529881a10da293c52909c6149a80bc34f06dd) (q (ReplayFast.packedGroup 6 0x235a919c1d3246549362b6924c83d307a42b7925f857e063292ec0732169496e2b39118a4b31aa41f585eea4af10343045255852e0c02929c6a9051949463bc83f30be5493e0389232a49b0f641cf524b8b4e06e2924c22d067d491e8f1808ca48b122427052438af20632920c037078205cc85e9152a47f14d4857523d807a024291dc56f031548e643987d302e548de2b39113210e476291ad175075148ce2cd856f037606e40c6904b031548c62bd818ca45f0fd4049522d8d5217ba915c57b031548a611c818aa44f00f40c3522584ca0352911c03723b1467e2c381c503394636343919f230e00648c6519f8b260184343919f033909be13785a1215542061379080a4430d7418048ab80be22aa90fc6e50aa1484e11b86012425487629187ff1165486e09f82ce9673131c59c5219853e44c290bc2130aa148563029213813a085a86bc59d21ad48462ca85690d2e17b2143c24b04320a1a907c35f067d48368258316a41715cc32452098b3e42828f9c55923e5481e08280f6a40b00fc034808ca40700d48b945c98b2e1da48df45c7890213f421c452b8b9214ac2e351fd919616fa8eec0692165248e0348922a3a31d443a5835d234b14740a75185881e029a835c35b20d545f619c8306a2df1f34411516d8ee612128a3d1470ab200d48abc8cd10d647628a3c5590b8544ce3ac85c0a20f45f48c350f58f0a1b043c150f38ae60e7a874c39f0909435e83d874aa163098c840c5a1037141362d383b8924716641dc491780c24612488c0eb228d12f62ce84bc921f169489949078b3a477247fc78721d10e2e1ba838a91df0d2c8ab48eb82ba42c2471c34b2099235e1be91fc9193018c8f448c7878a4742462c37d22dd230e03091a491770ddc8b648b982a6435a457c78721e522b63c791069153145487a47a38f0e1e8a0b7c15302dd05d60a9817482db054c0b6417382a605ca1c3c375070d0e261ba8388871f0dd41c741a182aa06821d4c377075106760aa819c833705540cd47af8f121eba3dac7890f691ec63c487b08f5b1e243d645f584fa17d2433c78721011e7e3c3879e8f431e1c3d047b38f121eca074c86701d1026643380988ffb219c3fe4893917622e2443c8bb1125216645d8886901f22ec40747d190b21f423f8c8590fe11f9e42c87e68f9b22bc3e64879915e21e23f7c8af0fdd2216475888490fb23ac43e482791d6209a3fcc8eb0ff1210e48388428bf7245c2fd47ff922e1ffa3f4c9170fd11f1648b87c49103245c44046bf92461afa400c9231001211e4918846914f238c47f445f9222117a3f5c9110fd5001648780048d7f23bc35f45fb91ae17ea299c8c90a65225e463853290ab23142994853918614ca27ac8ad09e9200645384f48fff22a427a445f912e117a198c85506611fa6429833081d3200407447c58ffe03a204cc7e9013100163e280048f9b1f3400247d18fa20012900c59f076547fe03291aea30f01848c343b786fe0eda8a7c15b229d44c63c9913082e315840b850e5870243921dac0730769435603890d4903701cc40d46cd8f261b3210bc15f042d1eee3c887ba8f7f1e443df47c18f221f020dcc15d037106de0ae81b688270e04209418f82b6063a0c6c15b031906260ad81888317056c0c541b582ba06d2304c7950c111e963c787a487730dfc1dc42a382c20a8a0c3c15b030d1ea63c787a8873f0df41cf42fb80e20bea259c5a30965436603890d8a1fb0d7c87e51038f22440a84dc075213542ee1be90baa3fb10c41cf51fb86720cd417f438d87960e323e5c1eb0f9542b60ed9090833f161c0aa90ad033d47e61ed90aea3ef01a485751f58b3e42ba8f9c583215a45928f5c5fd0c91431603391ea903b161440e90c522a5468e2b991a2a3e30a2c824828ca31f0194045504b86b6412a43ac06703b6465a412c859104920760aa8377103a21d40cf918f075147be207843aa3db0b8c19f438b806202cc1c551eb83ae022a8f4c1eb0115479e031808ca3cb022c8f1c00901a9448e89185c2a3c3049c005808aa3bf146486d51dd86fa1b048b7867b0ea90e3601a9109210a0e32856d1230b890bee0ae82fb2159476e0ae82f10b4a06da8cbc15d232d0e361ba8559071922ae1bb88aaa3b30dd41c651d782aa067a8eac59d2325474e06b8084837b01c40ae82fb037947462ab875f22a542460ae90909157123c1d4489b893613d444d8907115542461779090a32f16948cb51cf8bfe140a84ec075213912c628d84be895b12c425651cd904a14cc42c88c887c701cc1f1446f88de140a259c37f00e612cc1dc50e18a22438246dc91111b5472e2b186e2a3930ef404651c7807602428e2c21104e1470e01f808c90a3248c4288330a383097419f51bf8d821d2a8dec5690bfa1a5c32651bb8a8e1a0a8dcc15d212146de01d808aa36b165c2f651b389fa13e425a51b1867209c28d7c039011546b601c808ca3370fc48cd51ab85e6049a8d1c37d008a468a8d4c2f3062d469e18c831706ba0adc19f44a98bf2189a1f1c59906fe0f8c25451a586ee0b5c8b6918722fb45f443c51a3886a0e7a8d0c42b0a0512b62568502a33f092c06a519d8e561542460c3d90bdd21c648888c10a6506ee0ae81ba8f9f1f3c43848f9921e23e28cdc56d0be1466604d80d4a32f0bc40dd519586ea00b41c651938bfa) (ReplayFast.packedGroup 6 0x440a81fc297209640fc1635413898e149aa08c52321bf437c3d8529186b64a42942c51d2509503e27284e306a61c4498087b0a81b1084292540b8dea1ea2a04c33902ee090a966c27304ee026c9665407866a0a0c31f8244a80b191c849540386c619e43de540189261ffa8cec73123394ffe1b2851d22061efc33a919ca7fb0b1c9fdc101225946961b291a4a7f300f40f1933ea7ef010c11f818ea7eb10a428151578ae24efa170c02d22ad0b7e170832505bd19be2fc866ea7e703b493c519f80a6467a047c3e1011d4fc6435927ca187019486153ef89aa134c2668d02a7db160c3ac85c4a7d70aac0b953e989ba1e0a891d12303394f9e2178648a7cb0f2c8a350878ace421a9f1c567006e4f8a843c037210d4f8e8b982ab247144ae00b912aa10f44648439112a7c3192405f864aa17b42f445c53df8ab244629ecc3d727b14f7684f87a0a7b7423c3d053d9885e42ea9eac04327a94f5e025933ea39723d437147cf8f9e472a9eac575047e062a9e9c597233546d63b791b4a7a31a942b4864ca79f1674341533f84764cfa933c57924cd4f362b786a903ca17ba928c6a903da4942047c039011d204e2b380371026444a9e5c555038a170a9e4c77709c1492e03a924aa78f20bc43053b58ae600fc1f693b4a32317f48c846cd8dca1b329e2c6e50f494296852864aa7870c2c16542c5808e0b129e0c05507514efe2fe9124a77b0df41bf83fea777160c3ae85c4a773060412053b78ae60fa49dac42f073d4ece3e9853287df0fbc3bc85f0a23b447488c53b1a15e4ebe1ed83d903ed4eb633b90aea75718ac31b8550a75315cc2b8847ea74f141c9775387889a4e1a9d2c51b0e76049425c53a38f4a424c372938ca743178c39b83ab0cee069c2d4539f869e0b649cec36b1096217a9cdc7950c06140a9ccc11d0246008a9cbc44d0c76118426c839126fa11fc29490f6a72b118425f539388c213642405391835607da162c2c526d54e3e282931aa71b18d431485508ddb1bb437f8550a71714449529389a1be148a811c07f01c1187e30f861320454e1e23084d9072210fc09f8480a06b08040679034a70b14342888ce8a7071f6444e503586b219b481a52a586ae4a929c0c52701ba4dfe3fe88bca6fb17341d583faa6f702f40a0422b89fa13e425c422784560c7c113537385024dca9bcc455087d4dde7ee8ea307863faa9bac6f30f494dce0d18274a047408c2e15371a4e2140a9b7c509252e4c929b6c343264d248649082b2a6d715e40c7536986c609e639985190f7d09d613c833504e922be28287d5115d4d9e31d8436a6cb068c181535d8cf24d729b1c0230a96104a9b0d1fb04e54d7e30b9312a6bb0d8c3e0535b8cda09529acc6d90696185c3ce89191236210c4179330a6af0da49aad01b0f614d4e13b81d504f540c633690310f694d460b18222a69f16940db534d8a0e219a9a5c20111dd4d2623480f6a68f01b40da53458a020cfa9a1c5b91f511f763ee8766a6830d1c0b282b2a67f15d40c5483d84aa20f422351798a8245e299ec5090f414cee3649286a6731d8c95887b0a66f3d347d581898aea062299ac7350f7d4cce4938919254e138c3d0533182ca0894997c32d055d4cb632f87aea65720d412a53298af215d43d452a58a224a92993c20104514c9631085090f454c8e81392dca643142445753199056210498c531f8cf2456298ec32505614c6e203841ea63308a498bc32d05614c5637a87a4a6270d4c988c65d0a2e4b1a987c707060d1f763ee890ca61b1c6416e530b835a450a984c7cd112d4c1e39f8745260b18e43168550a5b7145496d530386a61ec277fc66d1dfd4b7628b92dca6034a7c24f52c5a58e1a4427592c511cd4bfe449890aa5fb058c3058246a5f70e8425a52f98cbe1eca97bc29705954bd627c843aa5e7416c3cf52f183520bf2977c36925db410c3d05089a1120b72975c859083144d616e91350f614aee1a492bb0f3d4ba62d081b6a5cf19e41b1827300da09da972d0270f654b8e14e846501ed4b860e08f5ca5bf219448652dd8cba1eca96dc7110f614b668d18480a5af16e434a52d582ee0b22969c461096d4b460c982daa59f101c22352cd80da008a965c65f258d4b26449851ea58f41cc3d952c59102107a961c4c50a4d4b062d183b29123224422152bf8a2e101c95b52bd8cda1eca95dc92105614ae6492902910cd4ade3d98891088d4ad628b92a6a5671d8c958c7d7124d4abe2368502a55b0e8c25052ab8e461ec2954c11705b94a9e1ab92a58e261ec2951c29110a120f641e8894a5431f5c48c529f913e24aa94ec5a323ed216642c891ca53715e40c452998826140a94bc91b110a107a94ac5710e0a151c3245293808e061a948c1a304e14a3e2b78188a51b06240c38535000e06e2945c0732165248e1f38922918315b446052898b260672943c0ed054509be036826e8663095441c8330a50b0d943df528380de47d2840c06d21014a064288829045146ee2a091baa4ff010c0c541e9808e07a293ec567244549ee003818ca4f31b1415152778372412c0dd527580e20bbc0dd5273808e15e4162818ca4e3027c872526f90ba0daa936c217067d49ae3028216a3a7009c02891d2a4d31a2c2295091839e4242933c1e105820632932c24d233d498e1eb88d6a4c315b41f588d7808a))) (q (ReplayFast.packedGroup 6 0x4a1432a87070e6631dc08b82dd065a517aa42cc5b06de52041a2885d205251cc637831104fa520e0609064a9031cd4942547b98b64e1ca3d8367177e216c41a941517fe51fe100943fa87e440aa3dcc5b270e0d9c42d8835108e4a14399873528f631daa3ec655220551eea0b8bff18a24a143838311022e0a0c16e86ad065a50fe32a945ea82f19e413f86aca70f0d44a0a8bfe8a5314a4640530d868a4c84477891f064e40da808c35d067d2306141817728120b1a294cd5319e223046a885290c1640446a6930d264f21741b7530d8c1633c41a28aa5154220ac814879d0f421b3c2848d2d0c7e0e44085814117ee121405480b9017a1194231822926da008c9d581ff1882034c33b81b106c209ea808ccf1068a40441b7885d105640a4a39879d1a5a1b3c085947702820b3c5fb80a9289540466788345154a2a841b7885b10ba211c4159029282e51cc6968391021651dc0a09393090a2fdc05480b9017a34f427b8465044e238c993802302c60c9c1968c4101a60b341b08297029e32f4087930c8a5333c41a29011270e0dbc42e902902160504a1f85d90bce17347c086a90a520b3c914c043245114a65528aa10d9e1bbc3cf85510a1214a4696543f9aa20dbc42e9029021650fc16582971f963f443ac875f1fa63f2426c874ea87f1b3c1a2879f0a121c0c3778d2d287e1134a3b8c410d562fdc1a8820121f2195442d883528bf033c12a5387a02233c41a28aa515420dbc42e88612052209c9c385ab0bb2179c2e6945f0d9e1bbc3cf85510a1234b42268529872214a2a2fc10b17320c5c03f8297039a058c166538799e20d146a8901106de2174814810b10be1f5ca2f8bf7264234b4226938707221ad421b8d3d09fa120424284c10d9e1c0c3778763287e1c6414283091979517e678834506de217481488610ff251dc0858d2d028214243cf86cf28be51e60bb828328120b32a2fc0a920462e62808d01128f2517c6a654799a9a3f3430a94771a5940466a68cf1068a0dbc42e9029282e51cc69683912022042c243848507e651ae27e8436a02333c46a8834506de21748148d4d28e634b41c8941728d60c24a3b8bf70c2e402c80887590216404c9c9874ea8ef042ca3ac0c1028151ce30a933ca8d735446a68b990b7238cc7d4828d241a0a2aa0bc6cf05861e7c3ce85090c2e050469680c117ed23066a988c1282e51aaa38c4df02165102a37c211252151b606280d101a6036401180a9020e0502a35c6fb0bc6519aa34c65504a151661c9857ca8830e44243541799e20c2c65e834f2882505a460cd531182516437d94651f020a342f4946789be1e12a32cf810476518e08582cea8c31544a2481af05fd51666a686fb28b2517e5fb945d8c2e3f32a2dc17f0aa151666a68dfd1f9a3e0430a8d2d01820504a2b828b25aa05dc19c8246a8af0d8410590490576091aa2ac91f28a721941b754398c2e3eaa460ccf1061e0c2c5cc8cbd00fe0dbc37d885f1016216c423834f09be514469e8117026e04c4a1c80f90e0e1234243877b11820fc474f545188c2507aa27c249048e082c145544d80fe04daa25c163044d512639787390aa1511e0598228a88704fc1635221852e4882a1fcaa515424f2ca2154178bc633c41a28aa515420c3c1858b99197a01fc1a7836710c2217c3fc880b026e045c69e84dd282e1bec3bd872d0e6e50faa0bc4dd19e20d141858cbd069e0d9c43087f910b6211c41a830f0bc61bec3bd87070e5a1cdca0b544582ee07f2a21c6ad0d5609fc2268bf71a5a02cc310840726dd510626085e319e20d145528aa10df61e143bd830f06160d9c3838b99197a216c430885f00fe20d442387f9101650e469e872d0e6e505ca1fd3ab1a5a510431c943ea8832a9455093ab1a5a1544316943f97ee02cc07054179732505c620819305b60cb4067824ea82f178c5528aa1282e1544a1f943d17ed50fe5cc85e32882510c355844d287d510e5cc86a1287e0e4c1fd843f08060eb48d75441a1f650fe9f68d2ca87b09fc0c1943b8416090aa1ccb990982045c16e82df02620a3c0c980f90906310424384ff06c20e641cb904903160b32a0bc67304261ab492b828104fe34b45cc8bf727db02cc81153cb8ce619dc2a850e18f1243829d3c58727954d8e1a293a6a49f0e049b152418ace49020e9c1d3249d4f0e37d93c2a5f30d6497c53eb84fe505a932c55727d949662b293eaa06b145c81a43ef8ada0fba91bc56d24b11e3602992648f1700dc91b40e9827603a235fc78b0d7d117e1bd845e8bf71e342fd47c582761f1204cc13d013150ce13e9432a5570d5c955408f80d2023a92dc03724b54a260309288918316644605437879a4622992c34b264922ee02f88baa08b0d1482253f7a0b644329f9c57527ed0af615e93f2a457012c915504d80ea41328a7c04b229d50d62ce8750a8670d8c33e81a720f950c62828524a65f4cbc111542fa176468c120542d8352018c0fb542b821205029e1c29702164f0a8a1c1a322854aae28a92aaa8531cbc39c93aaa84f14541a9871126aa0dbaa12c34306cd187e30c861ea8473e540968f24a8431444291541f82161bec241541d8416090412180bb016e008c0d281f503e61a5c0318274a837505c2a8879305364122a0cc20b0f220d8c33c9049259b0a649665417834e19dc83e54158cf2) (q (ReplayFast.packedGroup 6 0xe4408593930ea2458c2318484a98352c4a5cd4a30f220c5c14b835f0a3a4a14881833f235218140a794b58142085aa51c3630f220c5c14b851d250a440c19f91a9294552c61a283bd06de216c42e8847205252c4a5a830902ee1584a5c94bb297f0304123820f297b4a149e79102a9770d14a39879114aa2964654834f0a3a0d9494291030b3a52de383810b028252dc8bf54b9868a30ec1a8851d250a440c2ce94b928ee349aa5cc707196e2a3c54585090f3e1b3c0858141059a52de05b80bb051e0a6c14c82dd0ea2008c08783ad09b24b4a2b0c177037e0864a048fab0492090c7a6813f02be083c2b0928522060b340b7859d0d9e231440c879f1f0e42e42848386a9671674a5954b58f220c5c14b835f250a440c19f87452967083c34154b18f220d8c105904b295e09f418b54af848639f615a833e8fe31fc473e54ad8326527284cc51d0f7539f61a2830f051a0dbc42e902921320c3ca548e7ca95703e40878130a9534a143b594709cfb51cc5f28b890c2e01fc73e94a7a2b652960858140a1330c3c1b7885f101621843fc830b213232daa51c26b029d42665c9807f2132050407c928502621ccca50c1171a6d426684c8b92a92f349c22986211f311fc6187830b068a0dbc42e886120521fe43f8828b292e527e0608141057e0922a4ecf5f23b64a12a4bc36f10c2209c3fc9497171232a4616807f032607240b18249293702a4070549786de2184413885d20520d1428494730f3e2e4c65b8c3b0d9e01fc0c981c902c609241218339027e0b323f8c79106c6525c36887f0a93319f42a847f184160d8c1878791171201fc3f85497a8e60c3c5c9807f0f220d8ca4a46d184160304368549584161fc607080a90da3412415a824685db14a463f8c5b0f0e0d1417687f10c161b44a4a8bbf261a31bc226941517fe0d4487c820110b6217442f8835105640a4405936d0f421e7405484e90d9e43fc1c8885109fa0a3c23f84850982136407c80cf18ee04d4127810f022e06441b282fd18a1525630583450c7e31bc2849493a8aa1e82368c60b0da1522e39f85508fe314a4176948b0fe1523606780dea9173e0488186a11f85426605490228fe331fc3f88c7d18f642645df86170da1426662d8c7b068a42645ff90f910ba40a4a398c6f0722522c63d8fcd1f961a347e780c1250a167421e840d0d05426663d9099291716ac62d947f86de218447491030caa1a4a84ccfcb1f0216e413e8b60a043114c89d47f198fe316c1a287f121322ffca3f902118f551fe3058c5b21f22184474948ea133505484c538781664c6a84cc60b18fe0d1463d909918de4a1438387330e6a31dc628834f06da216c42e885f113240a440587a10f3a138c27286cf09be0e4424380f9022e128c09883a100f201fc1ff85e916c11fc662d8345270e1fc2a23c621288d4e1ea0a902197fe316c9c38367250a216c38387330e6a20d44238c7718a2045c16e832d287d406605980dc8fe3316c1a28c7b20422ffc87c885d205251cc637948b18b631ec81087f117fd235610792568fe30d1487c885d205251cc43088e90ff2216c41a875704320d441de8661019e4064348825501ba037c12b8555040e01fc03e8587016a17143f888d4a043316c63d8345213231bca3f8bbf0c2e4084a45cc7b177e185c62d83450f3a1b3c26f8391090e11fc27e9489827e10f2a3fd09928fe31baa20c4df288151fe10583630f22521c060827d067e091c0a08047031a49cc07685390ade0a8c26f87350f0142661a2861528e6408648d891f11d221941b6834f18a2147439a948c85db31fc62d83450a524264176860b0da240845ff835121f2216c42e883520521e842848c6f0c7e51fc5df50218c16316c1a289c7139619e41b1836f10ba20ac81487a10a1231bc31f8bbf06320c4c2f3828103464dcc13981ff042208a411280a902c60504a1690a69fcb0d3c82d46d198b631ec1b7886111d2196ea3e869085db31fc1768c7b0cb61b445df828928711b4632d8bff18b60d141768c7b06de2174814947318de216c41a8c5b06a20c6488186552915196e62d834518fa0bb463d836f10ba40a4a398c6f0722218447489c9138a0ef4a448bbf0c2e1a4434a879d1fca195c32d85af0da240841c354898416522418c42ed98b60d141768bbf261a0dbc637885b10ba2184226883510561fe41c8843f01520c6418981bf05a2524c5ff835104024db406782230c3a093c12a80d90b1a01f403d81732072475aa49c6792923179c14086ae85db0bb4637947b889a0e44060843e85db316c1a2947b17fe43e442e9029138e272c3c885090f3e1b3c18c8313250a179c3a2873f05ce0bb419f820f0aa205ec1cb857ca8f719e413f820b06c609cc973947b232e521628e90daa8f7082c13f81cf0485426662d8345138e272c84c85e3270e51ec1b592850c162174395873120524eac3d0850918dd426662d834518f60dbc42e8861205223a4a398c6f290a182c3ce86cf09be0e4423f84f721322ffca47c6610d2142661b190990f81523684c90daa9170304067825503fe521c0f08246a91309f4a43c0c10489521662d834518f60dbc42e902928e631bc4e389cb290a2efc30b879d1f561b3c146828903da0784a2c84df0ef6440c33d919ca90b31eca428bff18b60dbc42d948118a20d3c42388352206) (ReplayFast.packedGroup 6 0x1e415a829b03ee530c8924d659aca440a87dc043247540e603f948c9acb527432a8317068a53341b3885d1056216c423909521f64a1438387332072359406291a5021e534c16e82df065a064c5d694471859534e0678c0ca99b0d44a694d659aca0d9aa4ec30b297148361a28bcb17ca0d3c284840706d6216c42e8899110240a420d879f070a1b3c9c98485090e2fb422c84c10a26045c24f51978a520bb4a0a86d0a0a701b48cb500b80da06ea76ec36f1acb21843fc891180fe037a462cb53261a2e222b0d22b059912562b0849529aa440c50a8a190c7218b49ff88c4892b158424a91030d4219d434f90531836033c1418b730f220d9490692851eae0c2c3b891db192a434c0c98edc892b15848818a15143212548d2879106ca52bc10686750ce24a1448882f3235205dc124813f017651e49cc9162892b1e441b294af041a414c06a806d18364a1424a86b50bb2179c80594cd16e5125650c8a150ce2414c1b289110f2252bc10680d500da018c3c3844d0d3a335c284849509eb05dc0fb449599ae101c5b992850f220d94a57820d01aa01bc0318143062e01fc87e949d1aca39d47298ce10ff2144c24a84f492234a143c88365295e0ce49ff876b03060b3409f82488ac3158448894d58d36440aa69c34f181924464889102a93f007406a500b8e8a527a488d00b118b19d433c86990d2e1e441b2928520ce534c8d282f323520eec0de817703ee021c46283fb0956458c4888126918b0bcc316837d118a4c14488873d024d534e1b292850cea19e434b8639293e09bc18b817703ee021c06a80a101364162a51c29b067d402e33a86990d2e1e441b2928520ce1cac3b8930506fa0dfc1fd4561a016528c2b054c3872e1c0c2be54bd8a7214d43a854ad8b46419c19f824705360a6405d80b70ea20eb401154a3a2060a0c829869f0cea1a84906c7910a3a0d949428f572352053c89e8f6d00de0c5c1fe8397293d1586829900b0ac248342ec85e70b9a528aa54c33f20ce083c2a854a38a3a0d943e191a9029e0c5ca4fc791052e1cfc19f820d041e44ac06a520da0a61abc226949f061205dc1218249066a02a490690f910c21fe406e80e1018a01e48d281f70a3a01c4475549fa0a60dbc43087f90a3a0d943e18317293b0d9428e8791052e0bcc39f8745067e053c106820f018a035406e912b0152060c1245249819e26a2908c07f172946d682a912c8ac3414c33a86710f2214741b292850ac217642f394af235208340a780d522561cfc18b4561877a1ad4226834520a619548da8309241a43e48218560a41b0d146068c2d069e14241b5885d20521e7c367810b28f146d694283650a3a527418b836f1f5243f4179885b10c2053c84a87f9018a40e40e280dea0a71e441b1827f0416414c121500b877a178c1b788610ff2402c88185e3282e0c3c3c886a106ca4a147ab877121a646941dd840107f600fc8c750d3a27a3db40378400a0732d6c5c48b8d080e033c2898446a017505c18787570d161e443568fab293a3ea433885870aaa0d942df9067119a42dc80581c5038639fc06f8f4d018a06048c791a4a01708644b5816f27fe060c7a64f6d80c644f27abc2b524911fc600c81268da31fc467586d117ae185c7ab864f29523db4144900b0612440c2fe864b0ae24832805cced19d62dcc869856926853db6a54879106c63db418494c31f3a10cca524f6d99da33ac5b9828d268615a490891b50f793d5e675949f19da3eac146828903d607540f681e1037e092c7578f6d20163d5c03e919f0b5e40e40b9549f861e0a347d546d18fe21b44a4f94a3295a18cca5e54cf8d8e1542869cc1b19da33ac5b9828b0b723ea490885ed236a166c86994cd9ebe064c64a54ada946306c67584530cc23ff42fe93cf2509528e50a8a190f220d8c824829b294618cc32285510cfa440aa51c4531f3a09f4a51549f861e0c2c5b98c95299a306c14594ac8da31fc436894cf293e05dca5f549f8516527aa68c1931ebd1b463c883630da2533e675902119ad533650a8a190f220d8c824829b06c61e44a6684530866532aa66d28522061cc4399876f0ee217f42a88573298b100c1fd8069214150d603381b49d4b082c1b18ceb0f221b448248cd708a60ad430a8ea5048e00e48c7808b23ab018c8d247f1868a1fc430594c523aa193c1b7885d20521e7436794b9061248361c8810b272612142319285286a440a8eac60b068a0dbc42e90290f3a1e84367850923aa0c240bb947714aa296408582cd250a440c14d859d0bfa1d442a8857327254756906928523aa440a9fdc10727f548363c8920ca9931e441b194c92997050415b9048a99302a4060902317115316305834506de2174814879d0d9e5314a38864ea98b182c1a2830f06de217481487a10a121e44a62828b293a14741b2928522064154833876f0bfa3ea48ce85750c8a3d340e18b88a98b1e441b1820b20920ad415b94c1047a0502a60c241018252c62298f9ca937526c0a054978182349a3f8c3450fe252c41b7885d2052530418494c50512525aa63c391086d5316a60830929620dbc42e9029068a1e441b19497298707ac0f6851d250a440c12e8265029e12f61dd859d20ce0cfc14d875109560ffc9de8401097a0e4c22954979f564a14881859d292e51cc30b94c317c9525e5f894972987)))) (q (q (ReplayFast.packedGroup 6 0x3db414b879106be0cfc1078a1514324a1498395269edb4b9c7b683650a3a179c14195209edb325460d80cf06ca14745b9819300fe440c1378edb1eb639ac34d8f6d00c60604045533d82c60b1a869d2d1065a093a3dcc60b267912be05d8022892b14a41768393092a1ee4a9490d3095e440aa81c5090906530e367879ea93f042ca21c391272512be1b2851d0f2219c4a21833f042e004400c80a1014a053c0938503095e4a12a21c29b06ca147433a86710f224a14a2185d924363e0434d94c2a887419ca8386c70aa24c3452c521b82fe0a147c050d3a436434c881867506ca1e4419f820f20ce147494294430d821c0ca815443859208b47c052498466510a869d1030cea19c414d833906ca1e4483392850ea2434ca97912b0aa2007492480d51de1434e19c86750ce20a6c1b2879120ce147405d80b726e241549cc84a50aa24c148d285d90306090c35090d2a4370d943c890670a3a438c88186710cea486ca9186f927fe0084a4f521b86ca438c3c8906706720a64a4f86f90306486ca97549fa50a1ccc88186750ce20d9428e912b293e049c0a7552f8c72060c123549fa20619d433893ff2256527a9b8c0c126e154b603881b8aa57113487f5529a20654a428e86750ce20d7c14b879120ce0cfc90a8217003a0284052814f024a54ac942948b0bb23e0414286a102fe53142bb9504aa5711bc0a055298a3a19d4338835f052e0d143c89067250a1cfca9186cf28aa0d7c3c890670a3a19c43ce860b20aa549ea4585d90306530aa36c101020e008a8cbc29928da465aa92c6cf0ec54b9e13f8679213214741b187910416412483e906725ce0a6c2d2927728124154982550f8046041c0c282c6a97f0e4421f54bba456121a9c3c60b0f391ee624a94150a511ede2848621270d12561c982ed0a521254a879103250a5494a8d8f810f221ee43db859d2a4e0a2c0bb94bb0d9e518aa5dc28b02ee0d14a66836d10ba40a43ce860b297e0d14a66836d10ba40a442d88472975549e1a294cd06da216c4238a8b151e32dc7c094b70511549694287b90f22546c14b94b3067d548e16481832a0523ae0de88eb00da4692a90c17703ea07f404388eaaa1f0bb41c984952a1d09be13788eb00e2053aa8fc117026954760678446aa370a247c0551984aa545e41c951590c25092a87d50f0bd2544e1458f80aa23064c7ad550f8df6519a24ac495220614a2a86c3392419541619c82c8a9ff034401154f5880210bc1ff506181a6069413d44958a520bb41c9849506c619f4a7f94f5250a1edca8285390a7614f4a87950d0ea254442ba85691f020a34132826303f202243c89060aa233e04146817f0bc25162a86c29706c61e44a86550f8a7a14ec29c87b70cfa0d8c3c885790ad63e04146826504c609740fc80892a1e1d44830c14f273212bc830550f8f220a5c19f55058cf619f41b187912a0a0a6ca86d1c11f0153d629482ed072653d23e7c7cf2405542e16482cb008e062aa84c34f06d9541e4c289890aa153d633d84952a0e192c2b885750ad21e1416794f509ba1cd47c0828d04ca098c0fc90c32349541e1b190e329fe19ec33e84952a0a177437c945902fe0a347c055058f2214748339503a0aa1542a80ca8b151e1542a7fc655092a193c229834529f623fc7fd94fd8c2e2f92a7dcd27261a2fc2871c29b0dd2438aa7cc43d07d210eaa7bc0c501bd125624a9102a3bf1ccc8ef4d658532008a24ac49506c61e44483864504160304824824705760502483c67b0cfa0d8c3c8851d20aa53ca24ac67b06c6359413e8265092a192411d85710ae615a41678453020e1474942814f0776463c1fe44958caa1254105890729ee060c2b5921b048d53de33d867d06c61e44a7949079aca099413e8453120d53d637c877ca9e74124833829b0aa112561a28494920f0d8c28e9285029e0d8c3c8904905320a6c1dd9067209619ec33e820b29e614ec0c18247027e47fc05d80b7059e0ff49cc8906a9e744ac2a8812706fa12ac1fd4d658cf619f432a820b06c61e446b286490ae2060c16794f1827e09026b2c20b068a090c0ad818320920a6c2a88495951e23fc52c439385da14a436884951aca50541c9546b872251ac23f4393a206306c5eb83650cea19c49a58cd7089a28643c894ed0c6e17641c9843f242a0ae2a76c79129d953be06280d8a9d722043fa4d658a520bb436884951aca5054a7591030c6e18ac3c8867529db14741b292850d8f419c82a855105361b1c19f94db0a0553aea0a860b068a0dbc42e882b20521e842848c2d17ca042c9b694e981520502a73d3d5059953964058136a9171d14a4554e38422008aa70c1a501a609d2a6fc459093d53763ed8862a93b09cc80582769acb14a417686d1092a3594a0a949ca9b710342078216a9b30e441fe42b9a0ce0ae419f549d850a179c28e836522061e443388675293948ee108827aa42f0114201520da0ce485c19f5197851e0ce416d819104f535961a2852905da1b4424a91971aca0c242f394cd06ce21843fc923b0d5e113428e836502161f0c0a0870701520374906930d019e30b2a6bc33f29a7485410b80a508750ae615c82b5053651642a8549da0ce042c0a09055242a0cfc15a829b2986154291dc671068a0c24a66836710c21fe42f387910a3a0d94085814120aa02a490a80e1067e) (q (ReplayFast.packedGroup 6 0x359e13f820b0482090c05480c10c1618e408580d90f420b340628509053609c413b8a59277d0ad61b0820b02c60afc15a81c9209206446b382710282034c8d748bf96d64aac5c688bf06c256a4040959916fd56be05d8240917f195445f55a984fe082c7bed4f704ed1b860e5827f282a0a9424a95730c4b024c73f452f84fe14b62968de9209514b618b8f8083971a2c10c82a503962a74ad795a9037e05dc141830f0bca534c0fe80670eae3d1c7bb855b02de205440b90b711ba23d446685c10a5a14bc2bf85830b02189437090ab1efe3dec7bc8f7d0e5e455aadbc10f029d56163369584ab6b1cecad9c125060156be0e58d4f187e0d443458219054a0dbc42d8861204e1fe4ad481bf02ee0a0cada8f81061232ec38987af2b6e0204ad981dd2b5d56de73f81db1ebe093406f55b58506354cada83091f0156d6141817706ca147413795b12b6701e404081f70bce3442ad8d48d187d56a60e58b9700fe30fcac0c36f219721843fc948c839756041a981cb050605dc0df83450d16086415295a921960dac1de85e710b6409cad7cf4d1f52156c0b790b7119a170c2c185810f5d56b682c95ab86720b1aac0c1cb2b0256a61848177052e569e08582c6aac70304ab15581854a1254865c1cb299a0d141b5885d205221843fc94770216529405490cb0a1233fca81c08101c145fe9f78136a1971e843cf860b0d9e51e20e5d0cb2786072cac090cb052e540c049835d00fe45faa81c34506a60db442e90292b4a30f4a138c3528ee042c23084d92a0630b28bfcd7f1cfe45fca5255a5868a568e1a9959eab430a5c7478dfd1f020d7419f822d058e041c862918f05f9072eac090cb054a125404981cb0616560a0e5c36f054a1254ac090cb052e218442f882710161f5cad08c41184a30f403f835f0b7a13540e58765026e0644383810f060d568643087f920725606865834516b60d44ac0959f86da561e42d9027257956064b3896b052e0a9424a8b9916fe1e441af833f041e560418591592a4e19d48718550ab0302041a28b9506ce1354430885f28a31fe440581370216043c0a091a5015253ba865c345299a0d9c42d886110be409c3fc880b2b02432c18b958700fe4af460692ab186a5144acec1392b3703e4a4d545189825142accc4dd28a1564e38e872123fb1f1c8fe5587a99a0d9c42d90272b0d563600381b4a1975604a66834506ce216c813958d00fe564c865959781263a3a865c5e3257a30349558c3509ba432cacac7072ac1564ea66834506ce2174814885b204e3a3c04992bd181a30f495592a7186a138c3cf810b20a3118426c9050ab1b53341a2836710b6409cac09587a57a2d6aac0c2a5092a024ca66834506ce21843fc95812b220c5cac3807f2b1a01fc1b2851d0f821efc33a876f0ee21ccc73d8e79076640e473a83c5184956460498e712b1f01fc0408b7eab030a9424a8093299a0d141b388610ff25604ac3807f2b165636a468c40ab171e441b2955122063d5c737869f2b13399c0e18eacab0f2d6c5bf8081291956160678256ab030a9424a80932b02560e03f8e8eab032dfc0408e8eaad70a5ca93904b0f2655aaabfc35b041605dc18481a3048641f434b81f4aafb045c39182deaaf700ec1635579aaea049a893d1270dc555de28e836504dd55d614c80eb058d551eaa38cbaaae714a40408d12aae30d143cf556f8e8e1f0aab6cec701ae3ba2996c713265955ae14b904b06b61e54a3052578c56495aab4c1a704e54cf699e8222aacf16743aa556581ae3a3aab1c17705060922ab0c5170f61436e33e90daaabf19f433d94f2aabb18646955549906a440c32a9548aab71be40bf82cea7ff18fc124536da20619c49ff526fa6da0d0c415926eaab34f1c1115557867e058c0ff8222aaab02cc06280dcaaa741543d3547f9aa6353c6a58b970b7251fa0bec17d058d23ae1b1867d04e6169484c426f91d609bc84c555186ca147497488eb2131553e3c8878f1aa5553631d9092aa972fd4a8b9549987e2fd4100945eaa8f2e5c0c98c3eaa8b19543839098aa87407c65b52bd8a2e4af2aa0c4e30f6154fe2f48784aa7b21841b352cd86660ce4966553b89fa10f2a9cc1611ac954de13f953584160d8c33c9403293a169483e538784fa4e1aa99cb9328e62e22a98d01f172554bea7b814eaa531e54107833eaa4f060c37c82c8aa47537406f552185064e1e0bb9386a9ff1c1c94254ed83061be416754d787461112a04c6ad0d6618fc2275387858e0b3ca0486cf270d434e42388350326434aa69c5e5050605dc0fa54598b561a4a9bdc29920913db632284529b2b034ca7f42ed892a0e4c17685291eda3654a0a8bd718364d2c66b844d06be0a5c3c8937b0ce219d419f94d30c6e53b29bdcbd718364d2c66b844d06be0a5c50a8a190f2242643a2873f27560cfca6d94c69b2b125429482ed07263db4a0a8d94a5cf4c8442c87b6a437041c9bd4d9597ae306c9a58cd7089a32541aa820106ca0d2c3c38791019e486c88186550ce2095441b8d951dc21fa434d828f29ad486e5eb8c1b06ca147464a8143019e4b9c1aa820106961e1c881865504de095441b921b1ba23c847ad82d30fd1486e33a86710bce306c5eb934b19ae113434d94ed243651642bb81f9087e021c8cc52e7983632545b9828503263b849a38f5a9edb) (ReplayFast.packedGroup 6 0x9bc0bb92f1041609f4a6052f181ce4b340408d1100f2072c137852d061e440c32a92850b3a14741b287911a960dbc43088e910b6211c1848cbb069e05dc54e8a992aee52dca2c81f6a59b0dbc43087f901c2443e05494a4a0b7130437d87849acf54a42a8944903560bfa296c26f0396039c54e8f811bfa14b414b903f06ba0cfc0838101225a1fb609092f08a5b072c3f68dfd01ce352c7c08d4f06de216c42390270a5a30fc1a88a9d153232ec9968d5322060d9428e92850b3a359c04094b71a21359e1b788610ff2039c29695b08fdb072c0738d4b06de216c41a852d187e0d441378177153a2a646b3829725aa549c16386e9020e04043f68079010234442f481f9032206a40d5912d0046154405b84110f2a029c19f80c506be095c32f8d529acf072c0738d4b06de216c813852d187e0d4413781770fda01e40408d110bd207e4abb88bfa5ba354a3f6c75703960dbc43087f904de05dc0df8219054a3e047478f4f03de075c7e58f630ab6161c0b78815216e1fb446685c5077a038406f8fc3012e00bc22b8415016914b613781770396082c13e82410182114c7b9426f8396039c296826f05162e5c03f8d4b117e353c73f85b901263ea451ec3f71f3922fe1458b9700fe0c2caa38a3c84df14b40738b9700fe072c6a5826f1a9e0c5c2dc904b1c6635fc2f983f71c4509be07381cb1a960dbc42d90270a5a0c2c65d834f25ba039c5cb836f10be202c43087f900fe2a7454c954f1aa60d8c9bd826f29351b8616e8847101114b60e580e71a962e5c03f836f10b6409c29695a1197651fc1a792dc8a5b039c5cb81cb1a960dbc42d90272a262a7454c956b19760d3c96e80e7153a2a64ab58cbb069e217c40588610ff2216c423807f2a9e354c1b1904926f60a3c13794ed01be03148d2810f05ba1c1c84c82b786c6557a137c0f9020e04c46ca826e81cf039c1058345117e0d4c82d836b10b621748139029056e05dc13e830f0612090c15a860b1acd0ade45f834520b6072c073852d0616407c1a9834506d621843fc885d2052216c8138b93196e01fc9558d370a360d8415b910f1bd10ade1b082b68a5b072c45f8353068a416c1b5885d2052039c18b852d06b6412c27d86e100fe443e6bf94a5017647fc464814ea0b722fc1a980e7068a443c82d810b270d443e8878345117e0d4c0e5836d10b6409c0738dfd2096407c5c98cb700fe4aac7478d37232f5664049510f868a22fc0e580e71bfa412c1b0904920ce407c88746e1868a1b82887c361068a0d4c1b688610ff2216c4239027151e2e4c6a48cb700fe1c4c3d78655232d22fe073820b054a125488792cd02ee09f41878243056a50bc45f52cda21e0a9424a80e7068a072c049836f10ba218481487f9259a51cc370807f281234b46bf80c106c2532aa04d47329914b361b788610ff2217481483451726353403f879106c60ade82482b728ea349c28487a10c165252887c2a5092a039c10581cb281205dc13e824320b2030405d910f0ad219242a4854b0a7e17f42f592cd0df64b52a04d45503960a9424a8093068a560c370524980fe54ca879c07f032628f673f94351ebd039e07381cb068a407cad28c3a902f041c89640e7a81205dc07382970612569a137c10f2349039ea66834506ce2174a048177037e0a9424a8787043209bc7c0830f1bca3d34a3b810b294a3c3c05d803302da205c40280ff01ce1fa40ff88bf21e6090a137d4cd03960d141b3885d20525024152849504de0c3c0f681eb2a42072c1a2836710ba40a443087f910b60a9424a95b91d5a35fca9a95bb287909bea6681cb068a0d9c42f880b10ba40a4a048177054a125492495bb2afe01e4ab980810f22343451e8a4128e614741b28cff04de0cfc06081f9053641042ef85d30c661542abfc1772afd56ee11794a4aaff1bec74782cf03de03e4abf8784ab7332dca399477195156a607c957f898204e2924d4cd03960d141b3885d20520a9424a92492a430204686947328ee33fa924c1cb299a0d141b394091bfa21843fc885b054a125474781ef1f965484a9a943d06724924a5255359a9a35442db8d12a87b211c94283650e0e0cfc147943caa4332dc65085b7197150f616e810f29ee4692a0cc0811cfd50260e5836f10ba40a4152849501260a2c1a286e100fe39fa370d4772a650ad6a3a80c1057e09020e5c1cb041609fc15a8a99153a3df43708177048618b41b0941a9efb18e4a1e46e1856a2e5c3708353039609fc105836f10b6218481387f900fe0d8428b87b30caa3df2370c2b5153a2a640e5827f0416354c370905901765062370c1cb056a553c825827f2a6a354a15ac1cb04fe082c1528345056a05dc82c80bb0dc20c3c2f2910f092a0d4c82d810b2a411b860e5820b04fe0ad40bb82430c164164060957f068a1b841a9836b10b6217481390291acf1e8427185090f6232a43898d288dc3072c13f82b52afe082c82c80bb018205dc12182a5092a50bc6b3834f068a416c3704d6784fe27c44f6941919791b86121860b0dc122fe121860b068a0dbc42e90290dc31e7408586cf090a121c23084e08a5f1374a0442b5839609fc29782b520960c2c6ea42b5839614bc1a2836f10b62174430902720521fe441386e106a622fc03f86fb04fe082c1b08d6702c6060415a81c91ce2064404580d304e1))) (q (ReplayFast.packedGroup 6 0x39c0b6827f19d6440c67895bd8cba3f3aaddc7950bfa52ba296c20b02ee14b412155b999721c4465855a1a0961e4c3ca8550a7c301fc742527782523c4a8edc20b0f2223ac8259277201601c48d24f018a7e14d49f04efd87823a5a76ac29705f905b6073816d1daa3bf460d91db061e0c246768c952aee33c438995a12b7201b40a7851b019e3c02adcd13f1f6556860de8fb2a833020426a81369dfb039c60d816d1dfa06fc03f8e7f2832557e067956ca83346bca524efd81ce306c76a816d28fe0a945b9830f06123254ad08efd072633c466591d528313bf667681772abe33acadc8ced00ca018c043814f1996146c26a80cf09c23bf2ad0c0e71daa306c0b6947f054a56841c98ccb0102566473f55a196e60c2464a830f19da05dcaaf8ceb2b4256e60fb85e72832332aad0cb73061232540bb81f12b4156c695e8925124e40a43eb879b0ec6182c26084cd0d6a33841f695ad88c21202ad0c219054a3d7c7d48f4d0332156c0b790b7119a170c1de9599811a00e4a5251d580ca4752257c339053212baab6ce7f00c63ba28f1c07f0326478c0318ed9819e3b62978ce7f1e1e04a479551e3832639a2820c12d0256394278dd56d1cfd3b560b680e7143228548f192f102ee3b5414b81a9058e041c8204ed581ce306c64a835502da478c9788177032255dc76a8cf103fa166c855806d00e2053c28d8ce10e463c6a780c74f1e014bc6acc829718360644978806d00e246941808cf10e0e0d6478d52f1852e285450c81b90b4a4bc4180559998364d1c9fe51e381ce478c64a93fb852e0bf450a8a1927f5478e0738c1b02da56640bb81f31dab478c0738a1514324104031808700d201940a78ccb0a36338406783a3022e3b52820c177208156660738c1b02da54445b953fd819e3b82820d04120b20ce49fe551380ce544aac5c07f1ce156262cb87c2ab0b0b3c16581811ac9544e8db91af0116060416394f3867209028f1c177007600e4ad6416d81ce05b48f181d523b7476c60d94f3250a33c2a79c1912a25478e0b680e729e60c2460d828b16e601fc8f195850d3e440c678866d1d615616abc80e706122dcc03f957fab1239ba8f1d4f302da039c184828b28fe0a9404982ed23c655ae14b83072a6747fca5251e398360d6414b870705e6478c0a784fb0a16033c19f81ff206153ceab5953301ce05b4abf807f183632540c9828b2b1653cc678557faad654cc073807f183632540c98355051651fc152809305da5614abdc83b0fb65232abcc239057e05028f1c06323c62322ab5c16d28fe039c152828303da07ac1878c1b192a33ac676955f0726332c04085b71d59557e1aa865f265a249449490291072554418f945eaaa351cca3b8cd6aa67039c5b9480d8ff22032a90c33f0a02029aa89c359117d53ce1aa88bea997165c3a654c986b24b6aa5bc07f1afd52ce15d833ea92b464c89e502f9d1e3cc40408117025a2dfc5c684dd1f913c6e3368f1a917f561481792bc82db039c0b68b731836285450c807f117e525414b9529295a52cc18085a5037201b48d28cf10d12392e33680cf1c9552ce14b93faa95b43140c0957aa92b306c9749551286a3a2c3368cf0917f039c50a8a19117e0a5c17e93fb82424bc608d903f225a008c19f80b70a02050c053503f8302041c16348bf81ce05b460d8b7300fe325445f903f23cb018c8f2503f96e63b6e64a8193019e3b6a45fc1931cd505b60b681d703b2039c1418ceb183628640bb81bf117e33c432f903f052e06a40d582c72a521a0471e93fb067d40fe6758c1b19e2197c50b8a1304320a9464a909b122e40fc3c192f10102332c26e8ce10e46045c79f80712af14bc67568eb11cce3a7c75a855b0b421a042c2871d02de17dc9d9503f98360d640c887071e371ebc49488392b09245e64a8ceb183633c432f8ced0e263f3c7e985a1122d22fe50a8a1905061e44abb8297117e40fc96a8ced21fa338423d84cd1f91205e14b873505fd05b60738a15143205dc0b68297117e0bf496a87ed058e33b408d812519c211ec2668e2d102e0cfa0b6c28302da1eac0738ceb1836197c3428fce82db05b478d52258b3e12ea820c0bb25e13c6e0738cf1183633b4942873319c232540bb81171e3607e482085e922f302046654f1b82ee06fc10c82a503de3c6c78fd5751e753c6e78f81991e353cee03281269e37440c8d28f3b1e36018c2ad816f216e23342e283bd011a0024912504183f217a43b68ccb09963aaa0b6c0e7183632541418ceb0eae05b43d587130cbe3f4c7e7859d122f45e43a6416d8506039c6789285220652cc82080e719e21e44942910329660cfc14d817700f207e42ce8757142a28640df8219054a020403e8ccb1ec63d3c0b685e11022154434391150bfa245ca568fbaa083039c6789103250a16741418ceb142a28640bb8e8f03de3f2c2db8ccb010e02249789193208151fe0738ceea8b300e412053b9a772022a858c07121614f860c0824327c209028f0c06523c150f60058126a85f06bc139541b84ee09c42d0940980ce06ea9dcd1af27714e1e7be86730cee4f2c3c994f2a5e304fc05b8d65058d12be82c80b7095d22fe14b92d52a4e1ba46b3452d9efa18b4a0d426f8f2615420e5c1fd03ea019c89f40e78a5a072c0738d4b04de0dbc42d9027061232ec1a788bf0396) (q (ReplayFast.packedGroup 6 0xd44073947f2ae652343fc9514ab670d64067866d0a2e101c41e553f81ce40bc81a947ea67b5294054813f267951fe5eb8bf52b4a2fda817cc3f188251fc81747ed86ba1fb2817cc1b01ce2eb41a1955110b6409ca9f88610ff24c348178c2caa7f30f495a8c0d052e4502817d10f1d9604fcad982cb018a050c14b80d9181a01e403f8081255640bc6128c3509ba54fa808c297202156ce4d489a5027e02f405c82cb06660a5c60692ab186a146c9cc814ea8ff31040738bad18360d0c61f955110ba40a442d902706a61b3c3cf86fb09c630f49538c0d052e0d74a3f55b185920cfc0b181ff0449516e0859141059e0a6ca2d52c582fe556c2ef80f92589569e085902cab431954359558b859215d4a8555898a2e40c2ac2c0b30c42089aabec07f172d55e631d87a8aacf15d483f5257a4ae1e82aa9c61711ca1a42aa8c35306d9544ea668366a9db06640cb9308a95f01fc09c54ad86b24af2816c4db20595276031808aa8ff4b6c3d88c350e0e56caa2cc51b029d515e03f8130a7fb1cd418053fb851e0a5c428835519294ee6289909511324e1e22384ef093d4d6e3c487871aa54cb634f8784a64b0d64067935aa5d30a5cad952e1819e198481252c583f201e4099525789c61eca925c34b264a4554a2351f18a3604940a751db8b461d328dad0290f3946a633a87bca0eb19c492b507189fe1202829c7f901c13b6676c836ea093147482a50418b2a56227b7c63d21253d2e105827d04853d061ac865f25891f3e35c87ce91d723ac7a592e11cf523ae47581c5038e3d027b6c1470242046c8da4f59901604e27abc517256d233e46e88ce9e7b146c5384f1d836209ea77bc06300ce09c276dc78f250a440c28e859d2aa53b6683888609d4b035c7384e4b86aa4cb2724c4531ded245e73f8f5f03823d32475ce5d038639a20c0c1812b5d22fe2a185490cfd12be0c09458856f033c06e40e7915a039a15ac5a10d0105b600881b481cf05b41b0816d06ca05b419a833328fe039c67882b7032212bc1748c95117e05dc0ea830f03b633b438982430c16090415a813f19ae0b3428486cf0f36244c48c88470fae1d8416f48bf99e2306c5b992e9268e50d403f8e4a8a5b33c467687131f6512be15b80e702da0cd419984af02ee0b1c296835d027e245c14190588a5b0ccc0bb82c725aa33c460d8a19066a549c374813f20b2091c14193bf19d6197c7e744af856e039c0b684af24962dcc19994ad00fe0d740a492e91d1639242208e82895f039c15b8b732a26562a15bc2b701ce33c460d816d069a0ccca3f84af06ba32542968177050607ac1878ceb19da1c4c9968925124e40a442587d72aa20c7416e8761101f042c16647618d9e0b0c82087628a5b039c0b6835d192a306c1a68b73032614b2297c723022e55f478e884f0ed6203c16680f9026114b645f8cf0895f12bc0bb816d0666569a257c0e7183605b45b9835d02923b6a15bc0e719e2306c0b6834d066a0ccca3f835d0292325415b84af02ee0c3c82c824319da04fc15a860b0e260b3466b86cf0a121e6c4898919204e1f5c99687630ec233ac26a85ab199656c40fb44af98362dcc0c98ed8856f039c0b6814927fa306a0b6c0e702da0adc475852d143228543c891db20920694257452d9e7a23ac15b80e702da082c2968309035a4ee45b994b7209514b679e88eb056e039c50a8a1902da082c29685a12b764e1c33f452d81ce33c4073816d11d6082c13b82b700da32541ab8f3d142a28647528ceb0a5a46e4a4e90530b360c5c50a8a190a5a2dcc1058277277201fc0a18e5919c214bc25d4e598e46045c72c4f3d91d63e02752c16d01ce19748f848eb856e05b4131910302da23ac15b82611d4a0bbc8258f0189f6053a752c16d04fe039c67888eb19d632541ab865d1ead23ae15b816d04c2098c13e88eb234a0bec84c48eb81ce05b415b827f19e233ac13195bc856f05b41058ea504e241f47b680e7142a2864a3f82a501a64e1cadd8ceb1e021e4447586d1056e4deca5790af199611540c185690ae63654120803903ee4ddc2dd8b729e03286450a907d270e082c138865519e219fc8f8859d1e020d5c6ca8c950532046c1834ea581ce05b413f8ceb04fa2dcc7b68a1928fe0a9479e87910da201fc66585bb2206099415b91a508aa1f2c75185691d493cf6073816d04fa2dcc7b68cf11e7a19541328f5706ae3254185904b09f601fc0a78d7f235255aa7abc0e702da09fc675827d16e6082c28b92dd258e24a430587f900fe03840549579048d3cf613f8ceb04fa2dcc105827b0cba3dbc71e81431eae412c79e8f59192a0b5c0e190749edb05b41058f6d04e241f40738a151432034c06893fb0f220adc9bd81831b2a090c12080410ae256129fdc0e7143228540b68f6d20fa4e1c10582710caa33c483c91f106ae325414b82ff0b3a56828f8c517018a285450c92b7080e335ca3a8107020236527b6c0e72b7e4fec0b6826501ce09fc675827d16e628648f88791056e469403f8f6d19da16e47478fc327c33f2c1fb80929edb09fc3c8827d16e609e4a76813f2186515c7b693e0a3e3039c64a816d04fa09fc678956719da1c4c6fe8fd323e2167414d874caacf039c0b6827f04fa2dcc64a8cf106ae1954675907b25ba24a447486fb0d2616ac2dd87850efa332c26e9566ab7f) (ReplayFast.packedGroup 6 0x55cc296834506de0d4c42d885d204e40a4a988081261a5684af39257203e57a628b8cb7254e3522af3cd0f256a328292bc5e7089a1ad4359860b0caa495aad0cd29256a32a2296cc9522f214b43a784d902163e940978f0ea8ff51fc9668ceea8ff56843d58f81054a0e4ca3f55a18c4a568465d8cef1a9e465c6a955358a5254d2ad0c6251cfe1b1c1b08de920ce4b3407395310d8e286464a8cf11db64b9ca528cd70072555605c9399268554c65eb8bcb17ee2fcc1a2945786a6145c1b5901b254d47fe0628d9501b20404a74462581ce3e0418782a50c4a5144abe94e50696536c1a9942510b64c3481391ff00fe54c28ffd58f00fe178c5c48517089a56843d9462581ce18945fa8cbb19de0d3ca12886110be1fe440594ab1f02039c3128bf5197633bc1a7942510be202c43087f910ba20ac42d88470686354c1878b9723fe043cacd9456a3ff0c3c5cb80e717ea1ee469d81170e46515c79482dd01f21dac196828f1d720b323dcc0e717ea2a7454c86c706c2146c9a1814f2aaa34aa312cf81061e0a943dc87ab072618923dcc0e71f020c3c36387b9192a2f2c4f689f1197a0d141a9955110b639fc986902723fe32a4795921b2686022c658851700d21ec424c8f928f733e0418780e70d8e0d841528de91cfe419c049839323fe3cac08b87b92baa0d2ca75901f151e34dc9a194faabab2f5c5f88345203d1ee604985e30f7147fe187806523fe46dc0a047b986ae024c07386c71e56045c3dc94eb261a405c42d90270a2e1ec43d9870705ae19547af86b323720fd422684bb1a3d1ee6795811713122f5caea8bed068a405c32a934310ba1ab45f290290f7153ae36383611432338428d814f018a4d0c66b87b729d640629a1c3610a36053c06980d12436576c0118101269128f651e9342abcb03e40a055e38a8e14fc3a855e187221202aefc0231b2a0844a90530b82424c2aaeec5710c95576e14c833b02c2486caecd0551b2906160838185059d575e9738cd6abab2f5c5e58bf7069e0d1428b95d3a03a1ecaae8c15f02ba09caae7d2e717113de67bc8f4704423afaae6d4a5266b042c99a55cb810e07eaae4c2c72872062aae3c5750c9554068c582c902fe5402ae2c1a704e9570639187b48dd30a5c37c86e928c1462e3ca918aab77118426c839108fd5526090811b0045551e0dd807104e1528e3c994a2837709dc13885a103755396abe83932b1d49ae050926aa9b701fc5b9545180fe2d4a879c07f16d539a68338e688dc31b8409b4ec19cee3b8c06b8ec09db73384adf92ab022e53944934e69a1263b6c2fe91028d8f22b436380e71cd20c248798bf5187e33bc5cb8351068601fcadd50f381ce1b1c7348309061652e407386c71cd20c24142835d06160a5c1528de9067e45541b7885b204e43cca2894db1cfe40d4ab954db86120a94049903507255146ac38bf6a1e72eb46208c3d261a0d4c96d8c2d186a536c28d90be9cd343cc73480e717ea33bc1a194cd06ce552442d4eb982c60afca7482229cd31b1c73490f30f56039c15283931d725144100834b2a8e53341b3885b106a50faaddc36710c21fe4a5280a9019e0362accc0390281551e07390f31cd21eac36382a507263ae4a28820122f223bc66b921b2a26551c14491030d423aa2aa3d0f30f561b1c152839322f251faa89d1d5011951fe73f91e3a3aa566275ccbad18360d2ca894e69a1e655dc07386c7061e0a14a3f8c3f172e551c65d807f23c639a48db91af29d23ae2a3fc0e70d8e0c3c14290f30f560a941c980932b1e39fa879d0f32b820a94add90f328fe40d4ae0547fab82039ca3f55c19882306c61e8c0d232f0dbc42d9027256943ce8cb80e70d8e0c3cae090f3206a2e62879d19701ce1b1c18795c121e640d465e55c3a36e46bc0a050f381ce1b1c1879197050a43caae0c285179643cc5a951979882306c606836f10b6409c9558c350d8e039c1878b5b00fe0a148cb8e7eab7f33b42668ce0a5531c6495455b588c2121424184d923454a7e94f849a82fb041c0be51418e024502a34c19128d1569e14b8735102e0cfc3e185a10c0a459aac8c5e9011951460738bf317ae2f8487c886110be020426a9450aa970d74ada551b94aa29640115517822e4c029fdc91f27f62194aa88c94a8bf1bec8a053fb9226247c813886525565544670533d8df6569a99ad43924fe0b1a8aacc1b17ae40d4678502fa6424554ac246c7a05e1e44363909306ca440c83385fd1db51b1e07386c72a351fd61af93348d8f1fd481787910f56039c152851d06ca440c94286550ce219d499e945f2aee545c24a93fb0d8e552c2ed817f03f2475490d808caa970a14ac85513984a544c040886110be1fe440594ab81be038406280a9234a52ac0a05517a99a552a9fdc49527f5517e881879106ca0a5c19f9215294950e6163857905954fee9fd820106a21954a8b945ea7f730b461287b70166020444487fd01c14cf607382a517ea2eb41a2849506a22f84040953e8feb40bc07387f522064a142ce828917ae464c677943919d51fd667780e717ae0d2c60d82010f0e40bc3d582a505da033c88191790caa52343f987f5106a20ac12a832927f64cf2817c8ad205d561e1a9958706dd56f6ad98cd6ab77354c678957306a20d14a9fd0cb06cd54560398126a05f54fc152902f19e2))))) (q (q (q (ReplayFast.packedGroup 6 0x18647e642b999de039c5fa834319760d3c1b3885f101621843fc885b204e0ae4a5584bd9a9633bc1c9d01f1aa50ae665d8a9d15321b1c14094150572354c90d92ab23fe34ec29793990f710ae65cb80e717ea4fb4695416f84ce1b1c15282b902de27c425e834506de216c42e902720520e4c72895730da2550a728d21b06c21e4428e92852206419c82a82d504ba19f48d2852f29464e643a846d184ce0ae40b784bd13e20dbc42d9027054a55cc1a2901f256a35221c9c34501ce0a9432794fb28e62f946548d290c2e02043d08fcd19fe138c9538392897b039c4f880790d8e0d841528bd7143228548bc8ceb0c2e4b9c66b8e510f22147494291030da20b5412e867b0cfa3f348d294a30aa215a425e4e5181ce2f5c1a58ced22f2325415295730e264ccc085839121164e4cadf93fb19c21e8408b85151a1b139424f49f18d8e0a9414090f32422536c1b7885b204e4ad4176958e82df1b1c15c836104ce0a94686828102de1eac3c892852206419c132825d0cfa4694a51875121c61b1c0738a191cb2486c72b416f8d8e099c68682810572039c76d816f179627b44f88cb9197a4c34a138ca91962486c79a416f84ce1b1c15c8d0d05023b6c1b7885d205206fc12580e7054a3a7475788c903aa07b40f581e11c9a39bc7568e6700b2161c2ad819d103e42dc0b78173015e00cc722813f1ca13abe07382670d8e0ae468682811db60dbc42e90291d3a0d3c42d902706c20a947478dfd03ae07bc0f190671ec63f2c75790532a693abe90d8143028e3aba829cf3105ae5582757c52f00ca55d482a80229d3b0d143278e9d29f607aca3994fd1d5d3b6e36380e71432285464a8e5919e2486c76d8f35aaaa5292686c26705720c5c073828d1d1e024c9f480e7294d0ae613386c701ce0a9415c828120a6343464a80811942431424a4d0d84ce0ae418786c70502414c79a86fb06c20a9468695730f221474942910320ce4154398867b28b534361a2834f06da2174415902901ce1bec8f1921b10b6409c3638361255602046fe90672baa34340a181470a5e41549cc935f1a6d3436798812d203e3f2469b84dd1a19478e1a280e729f651cca52810b17ca02a416786172895414e13382b920a6325407386c705020a948628cbd21c712548f184551d51431665b8bcb0c2e0d1418783532aa2216c42e902720521bec3d084e30f621c1c085877d03ca0b3a829c26720a60ae216ac36104b60b52829cf35068a0d3c1b6885f10161bec1878e8f03de078c3c295a9059d3cd618786c706c2286450a8f3519e21e448718279250a440c398826304ca097433d91a5067e154414c85df02fe3cec0fc4f358d8e0a0467580e717ae185c753c35726213a763278e59068a53ec1a7836d10ba40a4a39945d17c939665eb8ceb19ae0d2c059947320a6246a16ad5db067d0ae636380e704ce0a34a0a82a50572514487994db2ae60d2caa8834f10b62174813902905aa145c3d986551cb2563a462c3ab08010b5603f88c485730ae49668c948573099c16a92cd0571232690d836104b6052caed88c91afe0cfa72cc5e3089a1aac305879d0d9e51c272bc52f27310ae60738bd7142a2dcca4f86c701ce0a34a0a8a1919e2335c90d82b90286463c297939919c21c8c72b8ccb2516132c1d18e990ee23a7272bc5e3089a3a9c1dd8771080114be10880b923090ae6a4f8cd724361b1c073828d282a33c450c836129d64d0c08b852f0572096c0a588c92bb6358419f42b986c2053c27d82b88a5f024c6658e5909960e8c96087711d310ae608b85e3089a0ae472b8117218a14bc79a42b98d3609743398677057114be355827b27f20ce47a881c30a5d527e05987b711121ff48114e558996338216ac6c701ce099c1469415054a395416a8c9517964c347478ca901264fa62268fc285ab1b1ca0a80e727d20b545b9896712d6573c1b7921b1d1e216c8c7902726864aac5c64e558a52565a16ac0e70d8e50549f483611d1e37f404990670bc639541b7885b10ba218481488272a66409c6fc835706961e1c79885170f621c1c16b82d50efa072442886cf28ff08743ce4e55a5ce335c90d918f1ca94fa65eb8bf7069e0dbc747851710b6024c81385e325561ec45f6870727d14c3e05495e49cab039ca7581171caa024c987844d1e5d4c3e66b915b01663ada51ec7f92045189603f8b928a5b10cc327426781ce0a947c0852d06120c2c133957d29ca4844a6d835306de216c81392db2b1e01fc462949f1719099e0738f810a5a0c2418594b91f0214b4073830906161b1c1ad8297054a37a473f833f012607fc29482670c4a23be6778d4f06de509c4308d3b0ff204943dc46258612039c73f809306161b1c4778eb916e633b43128a3d19d53ae6184835b052e0d4c1b7885b204e145c3d88707294e486c8c7808b035a0c1a312ce7f0126335c2268f9c84cf0d6c5eb8bf306a60dbca13851710b62fb481391f1024a1ec4133930e8a5b3e0436380e70c4a0c5ca3f80790a5a2fd465d8cef069e0d0c04094251a222174430882b11d254c43c88a9d06c250548818d4b0caa19ec33e8f9d0d221a4c229860b0b560ae40ff82691d7207daa98c0e717ea33bc1a7942510b6409c6a782a52ae61c4cab0452d8d8e3e04152852d0f5650541c9925788aa3e72296d47f1f02189418b80e7054a) (q (ReplayFast.packedGroup 6 0x5e46ca55d98d9611a415155d58c164c6aae9c0f90559573e14882ae84db082c13681a705424c12ae0c27d03460d6c83e557386a6574a89bc3572ae61c8c08b9136ab7f0a449cf55b986c215142a5867f2ba15646ac881f284df0d848c5826f067d0a863c982a1067d563e186958eab5315142a5867eab430c34011829d1acd563ea24954926c920fe41f82acab170d04aa8557588ae3dcaab9c5152b8155beadf8ce12ad71c443b14ecf85223b3aab4c34928e555962f490b4919f233c313556182b605740fa40bf82f202fc12455578cda197461d530b822e4c2a065c32d0526095412880cb0f921a4c40f858723ad555626d9170aa8714d46b3553586ee45baa99cd4d255634daa98c34f06a632f23fdc7fb06dd543e360874d20ee55a2a85d3f508fd541e83d827aa6bf07d49af81faaa03195413d54eb98b6407c63d54e58d821d32a71c65d0d2152fe32094b98de21ea2a55c35f2add487e84987a50c5e190490f54a78b321542a4fc661088d526600380d4a8c30d748f8545d86a20d64678516f80c245bc944544ba8964a42a28c21d055d512e19c9142a87b120c9fdc46508c60a8a9fcc34f28494fa6135926aa73b1b0438285db0af207d29afc03d26d54d0e0d191fb26ca050c948533383220b62985c3570e4644dc95552fd8caa1c1c3d650a58ae24292966c42d0a050bd617a8270a58b15bc0c652b58dce44c212cc25923f54a8676386531e9948ee30b9336a4633a3c8db8f1484af058c157425384ae0c9c12952118e0e1e0a8ffc44d297d478eaf084fd21fd47061cd857ca2ff4e7482e50f38dee1b9c3dc50e382c60922862c6f70f09416e1a4879d25fa0aba829c291124a249c420884b0fae0ac416e812b0ec53cd629a87049e030d5c96e4edb8e0e4c0a76ac04b24613b3e1b39057055d3afe054843e9d73002c009808a9d6b1bdc2a84eaf848a090c753c04324853a961c1837d08fd3a760218041058d396e96e8bf09cb33964adc8cbc9cb339646a887191a79396638987231a71395e64a8cf11d4e33aa728cec91d0a035c77549f186a64b72477c3430449232675f8ea51dc11ee633d94988dd30b54a1e80c28da30d0c11446c782864bc22e4d58b0f51158677a8ecf01ae3a8225ec2cb008e0b22176c14b2bb10b5600880070185099e3a78fd284bf3b2cab28ef081cf22b407341858102037a0b7c43d09fa1212073c6c701ce099c0b7829706b6061412f8309051a0b54aa784bd1aa50b560c2816f04be0c2c477425f8d8e05bc14b835b030a462c54e8a9904ce4c2c16a879104be0cfc76a82ff0422046ca87948a85ab1b1c0b7829726160d6c0c2918b153a2a6416a81a3228605f417f8143024a046caef87b9027e1ba416541858d8e05bc1ad829704ce039c4f88309051a0bb40c28791097b147433c833f2132096c179814e85db0d6c17784bc830b06140b789f106121b1c1ad829704ce039c17685c9068a0dbc42e882b1192049436894a50216158405482cd09fe555a464c6c706b60a5c07388c9029e096c19f84ff0ac1232627b85608b930c24363835b0b920bcc0928e508b93039c5eb830916e6536c363835b052e527c66b88c90ac214a627b814e85db06140b789f106121b1c1ad85c905e6049472882ed15422a44a138a6c85db039c0c2816f13e2172409286d106961b3c363835b06120bcc728836f10ba40a43cf84e3261a217c405885b204e046c0a38143021e0bb41528e5729ca3544294917e9caf0d4c3d9865504f60cf410890550046486c69494271a3d3946a6d8ced19e23384ab587618e223ad22e4c9f105860b0436782ed030a05bc18486c706b60a5c15283070e0e17241a2836f10b6217442f902720521f5c3cf84e302824c0c8d794e51aa21d8472d45c981ce2f5c50a94db16e653ac24494a50b9246bcabf42ed82de27c418486c706b60a5c07380d30242053c27b82ed0ac3042c2b0848485db039c133818502de27c4363835b01a647c436882970242053c27d833f04ba0d2c1838707000e0044184828d054a1b3c16185c90d8205043a580c30b4601dc04982ed089a3ae435595bf19da182c3b192a10f3927c6363816f052e4c2c0c2835b04ce0b540d1914302fa0bfc0a1812502360e4c3dcc7b90a9e15143a547b98e721d2c2a694e329451ce62a1859d2476008a368cbd717e62fdca138bec85ab05bc07382972b9906160b7830b0d8e0a5c13380e7030a450c140814706160d6c14b81a305fe1cbc39c918b05aa0b24a80815b02fe571c2a8950720aa185c71b42d586160d6c14b82ff0e5e1ce48c595dd0df20b54a2e9506830b1b1c1ad830b052e4c2c3688185001e25ac04595828da300348338967011601fc6b444bd84c23c0412f41858d8e0a5c185930b06b6039c8c586e92a1606141658101027e577a1c9c7912382440a16ac35b151e2a2ca3042b98c42349a0b7c2670d8e039c0b78bf519de0d0c15c957d0502352c16a84bd1ca20e4a25ec16f19de1b1c13382b92afa0a046a580e717ea0d0c65d834f06ce218447487f910ba20ac1b08d2b0da2186480c80b304521a4406281ff0caa4d4a16ac16f04ce0ae40408d110d8e55f41408cef01ce2fd41a18cbb069e0d9c42f880b06c20c3c2f486d1097a1e4428e82d5029e043c1878a9d1532416c881928504c619ec962919c8da3352c5fa8d2b0c9e) (ReplayFast.packedGroup 6 0x69c9af426d81ce316c23885e5192a0a446788a15143209b432a913719c2136c87a87850dc31bdc9e5426d88e20a042f28a1514321ab4370828106c242a483e826d2bb65072370ccf1192a179467780e718b60a0435686b30dc2335c3058bd70166335c1a4844f080e4dbc36794668dc3039c62d8291142a28642268ccb22f211d467084db0f0643d4315c737275511d61ab8723022e132c370447199e2306c6b38cf11f0217941418c1b17ae08040738c5b19de0d2464a829106ae1e243ed8cd7249611c432a80cf1bde0cc2238cc5b19de0d2414883571be511b62d1912084af08c4315883104ae424caa686290f4a285450c847126e611b406885cf08264e340a586c288e3424c31487a5142a286433b90f688db068c14090930c5255343d2878f06b61acc9b98273089e034419c81430826052c18385030f4e1194236847508e2168c6ca959907fd095e118862b22aa20c467880e718b633b467786d906b6068c12b85db0bce07c466591791d66135438295df1d561b049e48125060d095e0d1828101ce316c67686d906920d6c492832504ae182c88689191236210c3eb87f9055e40948f880c50502068c0b191ea84af0a040d18925064a145c67686d906920d6c35686b50caa19dc958844d19ae1424973886717ae24647a5884304ad4ac66768ccb09aa4ac4383871119c2146c09291f1076e4e52958c76325621eb2492c51719da1b641a4835b124a182c88689131232409c3eb87b30f62409432a8707024a46f68be8272924b145c35686550f662494493892920521f5c3ec879f204a139c8f880c5088d4556418835b03460a0450a8a1901ce45543d290932a9a18f4314935f0b9e46f43d39360a2ab20c467680e718b633bc36c81a305023f449ce9342906333c460d88311acf424caa6863d19ae2f5c490c2012b6520c660d945d19e2039c60d8c5b19da33bc36c8349019e19b428b92bd124a40a43cf84e7256d18ae9ba830d0462179450a8a1901ce18ac14081a306b607ec0fa803d1062082cae0817b04e219cc068958e906317941868281034607ec0fa803d06b6285450c936b031e1e142ba86b507ea44442e98339053a3654138462b84624554677830d0bca33c43158cd70fb60c342f28a15143220c4316863928921df43c18921053e4c140d584df03f607d4181803d222124861ae830d142a28643738d6690630d742f286ad0d6a20c418685e506720a7c1228243017602dc0bd95a10352572c227483186ba0c34a9486890a82550a3edcc1b17ae08043ed462b861a179450a8a1901ce543ca14863f0c5618dc3be89210aa20a7c418550f86ba0c342f28a1514321ad492580c1290e02fc1248339067a083c7b6817b28920c02925cc1b17ae0804a87483194322854a14835d061a0bfc0d586e727551f6e0738c5b069202cca23924b10621b3c3ed878509be45e4070515584620a0c8aa550f889a45e4abd93249be71e24067866d1be60cc298bc4d502714a5610083470fd147aeaf580dea0e71b643ce4f418c7e521a72bc66d259d392e1a487a29c93010c0a048e589be113a2fac5fd0426418a2e9c30d228508de07c82b0846317d4849860b0f4a039c6788e5711ca32541188ced0e2608dc1b0820b04fa543c22bc3131fa508de6758c1b0cbe41cc7254231a12618c450a8a190f4a15c43c793c50aa2174c1188361041609f40d3827104e60cfc15e9279028203d40a59370846333ac6788c1b0cbe286484987a50ae218c450a93c50aa2316c64a8291280a44dc67087370462115c11b83ab0b3e11547cd4237897605143c7823688af1ddc26e9574846f0474091814324f20cfc8968237028211f401d88c91d821ddc1ff84568463306c84987a5280a33ac3c7823d0462050415e833f02921a1472448e58bea395ca028cd7142a2864849860b0f4a1b3c3c7835d11ca082c13e833f25220a7406880d31b2a429c05d814091cb0d7467580e718b633c460d945d0cbe4b1c34884e30a2a23944738f4119c220d442080a923e2050406280f904aa0c7c98b4e578bea2f5c6758cf12126182c3d286cf01ce316c1a3865d26221a44193832511ce20ac4208229261e0ac2490c30d0ba606ac0fd81f5007a063a41fc82b0fd20a9c11245f581ce316c6758cef1cae554c105827d0bea33b436c883f19ae114c30a8ffb252a3ffa41fc349018251d4a43824101f2182c0b189210f3917d6677834919d633c432e85f519ae114c30a8ffd1ff641e48f545f584fa082c50a8a19018251d42fa9487048203e431981632ade32547808291107d55be18694492685554e6778c5b069233ac6788c1b28ba197c47f8cd701820d24675865f11fe335c067851726224adca71c60b080a57c272bccef01ce316c1a48ceb19e22f5c30b8e5719da1b643ce891b11d2538a812d56f19d9395e6778ceb17ae185c0738c5b069233c472b8517262219741868327204a1a44aa988e7204e20ac81487ad11c61e7438380d70d9e1df474794fd83de3e0215cc2b90c2a53f215cc2b917e158061b1820b0f220cfc2fa86c90f7157fe0bd8248abe310f4af8843aabfb05ec0fa55fb8dee4702afcc0a3082557de00c801301a957d61ce804cabe701bc89e55558e665552af8c39108a957be8a58482abdb140c2158484a5470d5495155eb80f207daaf3c4cd2a3d577e3628704abb7))) (q (ReplayFast.packedGroup 6 0x225c85c838a805f039c2968c810ae632f414880bf2a62354c6a6836f10ba40a41a094731a5a210442d935b005e075c13e8bf70c2e1e843ce84e90dba1b5442881ff040a02fc1b7886111d21fe45518a9f0eae0d8434a86910b021954438827b119a03140c285c4805f0a445518a9f18820a2410c80c128ea03e415682b10aca1b542c68851040e08240178ecb03d607540f68e451d7a3b4c0158199276622e22c6d47501f20ab4060813d005e363a2b9c52d017e039c6408d531a9a0dbc42e9029068251cc43088e910562a8c168830d1f021b1412581d704fa3d8c5fb86170f3a3f3436e86d50b1a066c278881f0bee0814435864b11c615cc057838f1f6d16362c3858d0d1d1b161868d4d18821a143308fce8a5b4dd405f871d04de0d4c29686c506de4c8c42d46c581ce31ec65b83412a120a4442d885d204e2104814953301ce31ec6a584db06821b14105882d1a4e14243d0879f0c161b3c832813f205920b606094750482206607c816305591b166a594fb1bd220b215cc2b92aba2fd2296c0bf04de1c7440c80e70d89075e13e826304c207540ec81d71f9e3bc47e58e8f01ae1a347e18ecb0a5a3f3240cc36f10b6409c073827d22ba1d5c6a58cb729f654cc26d80e718f60a441b7885b0a361fbc148827d17e22a345448847204e0d4c3c4881903d607840f6882d1ab238b46bf8db71c662144040812d02d60814ac982dc905b146c2308a8f1516140c207851726061c1c25c9399105302f4a1548198a360d84230902706a61e246fc885103fe145c3d993030caa1c1c13d814309711fbe1b0819104c256dc9cf47db86820d0c5df4785853a174a38ed37504de0c3435f80be8dc30d14a7546bf81ce1afc7c086c584fa457480f46c386b6068c1a993030f661c1c32a936504b2050c13d46bf83463d8c16883530f12039c63d8d4b06820dac42d885d204e17ec125819b103e40a44208a8d02aa37e47c0827d17e218ac88686dd0daa20fc10284f08c57187430884ed10e117ee2c685910f5d13c60aa91cd033513b614a86d528a2214223ac23d05110cc61a288fe84df02fc1a9836f10b6409c96e902704db0d4c95e8c3a84af0d143d0402f805e086420a9475016a03e43f782b11032159488940bf81ce08c46788257017e09bc13687a50662424a238c0450ea50cc6073863d0c520a0464a8ced0e26285450c831306624d7c2e786a30f4e3f02198ca151432069c87b426f992a33c4676871318b60a441ab8789142e284c60d826d0f4a424caa686cf0c1618f466b8bd7068e02cc1009281045213b4278813b027a20a441686bf204e211c42187b505b60abc1588665006605aca76426d992a33c4676871318b633bc36c83131fa63f44a7286c11e6902fe9ba823104ae09b42f280e718b632541488cf106ae285450c8cef069202fc19886550cee44dc67084db04de11c466b85fb17ae4c143c1847488e3285450c8471275611d6373877a84df039c62d82910caa44dc67084db0cee0a041a485e506ae285450c847519ae17ec5eb820b1e9605ec9e5872d0ef61b1413745fb880e145c31087b7016621fc9b790270d9e1ed4279c7070ef511d635a844d22f211d4a418bd688eb039c62d82910caa44dc670824b142a286450b8a1306c2146c23a87070ef61b8423387db097201cc9d644758a2e0d5c3da89271252212c3fc87d905ba0b6c0878111029e031422380db0892102c057916e86630a0467785e5192a285450c86ad0c160cc431f878519ae142423a84db0f064e843bd86e7260911d610580e718b60a441ab8ce10e46045c16e884911024c6c05483610482073c83e43318bca0a0435986ad0c16039c62d8cef06920a441ab8bd70662338426d847519ae101c3db80b310fe4dbc42386cf0ef61c1c230902d02120b6c9d4847f031e06449da81f688eb179414086b30d5a285450c842508e21dec14083610a361b0c9d581a708c209cc19e850288e31cb4315433181ce316c14883570e46045c16e884911021edc66b844d199645e423a40bf81ce08c462d8cef04ae09b42f28c950522285c5098cf1183617ec32a913719c2136c27980bf0662086431f871d19ad0cc62fe86551836039c62d8cef069232541488cf106ae1e245eb82010d12033c39b859f0662364c0a184ba817f08c40738c5b04ae3254148826d19e217ec32a913719c2136c60d85e5142a286450b8a130d6a11c410c871d017e335a38ec517019e0d2414883570a12395c44687d9108240a449487b50e0e1c8438e877b0d9e0abc1588e4b01fa183c30d93b3222502fea4380bf041a083c9cc86890e6e48923edc72d08ce12d2279c0e718b632541488cef19e2195460d834906ae1e241418bd70402033c28b833109e620f22fdcc1b0bca039c62d8291142a28642fd86ad0d66182c238863f19ae1424067866d0a2e395c89b888d19c240a426d87831c961e8e367877a8f0b18fc66b85090c16039c62d83490522285450c8ccb22f211d467084db0f061dec36787a31232210c15880f908c24b640a047838e5a1cdc98245fb9836039c62d83490bca1d5c50b8a130d160a0c0f581e117ae11c4355860b04020a441ab8789019e19b428b9325066235dc6da8e31206220dc279808102d617ecac9447198362f5c100924b2b7909b62f28a151432039c238828104da1e9484993a30c7a) (q (ReplayFast.packedGroup 6 0xc4a17bc02f06ca0a2428e910304ca053c94280e707260bb617b82ec8c571cac8ce912b003e049a312cceb18f617ee1a7917e8bef0024a4c426b85ce09ac2fad529279d16be82a94cf0a0516b632194b88b1b36549e742ed81e20aa2137c26b04dd0aa636482a284d71e4417382f3067e09ac8d2426f8f220b9c179833f24d64692136c517019e395a118c16516e502fe80e92aa805f02fc6a6802f1732039c118937506323544ac18fc30b724f82118c23101ce02fc640802f173233c41a08d4d15422a946a9836f10ba217c4209029101601fca398d2d03ae0304a3a80f9020604c409c810f098209b410583611b2a0bb40a7809309ee13ec1c8847f067e1b3c147905a84db08c405f8d4d01ce320467883411aa600bc5cc836f10ba40a4a398d2d28ea01fc620828b1cfe557c8db4231817e00bc5cc80e719022fdc0b2828d046232045cc8bf702ca353491d8d52817f039c05f8c7b04da424c305931318b509b607380bf18fe1b8462d423d88a63f0a05fc0bf005e039c137878f280a1e94849826d0496082c1b0833f08a63e7411e8141057a0aa475494db09da1892154c2a91f8515ce0e28f5e87cb0c447c042e586323e02137c02f017e09b413782e529b655f41a9834106da2174814924885cb0d84105824b01ce114c7118ea9067e3f0c18882a985a2024c1de831905ca0b8c17387571e6e3d9c800805d0b2206844108823114a21e445d8fed07ca3fdc24884d684df09bc01782a929b613b61a0901e855302fca3a80f904da0d84105802f01ce0aa41888dfd1d1e48c419f801301a6019ca8382a2855300bc05f826d28ea03041b0820b04de0aa46bf833f053a0bb61b08d7f20ce030472284150432075c1768e4d012e3aa422a83bd07223a54018886d07110aa61b08093236e04840698067029e09ec1c884f709f2142c32a843d0872182c1fa92c70d2211fc18d835311ce1b3c8da8cee84db00bc136426f805e02fc675862504da0dbc0eb885f101621843fc885b204e526c1b08a8f151603e4081813102723654087814f0a16146c98184911a6d09b614584ec83af02eca1541998a3645c205fc0e7017e06645df834329d5066601780bf051a039c1a08199203e075c118cf4d25361e920ccc34106a60db442e885b204e0a343c480e70331075e5c9816517e106660cc8e5b1bca075c5cb81651e9a4cdc950929b2526087c7d88f0f05521fa20ebd0291bca185c99b879d055620fc787821b027e3b1a0ccc28d01ce2e4c5f88d4b02ca53ec7a680cba5360624329914f252605ba05fc0e718b600bc0738b73051a33ac5eb8165266e182c30b909319dd00be07381bf005e02fc5528aa10196066413e8f8104fa37a41058361067e0c4c14e92911b2a05e4a604199817e31040df8231005e039c05f8d4d06de2184474885d2052216c84a81991aa6424c305948e833332046a8886709ce138c330951c819706fc017823101ce02fc6408d4d1aa20d041b7885d20522fdc0cc8d530f4a1b3c84985712a9e032c43087f910b6211c1b0826d197a0c4ca9882911d9e4aa46fc8dfb1f02214469e81ff0436146c19f8ecb0fde4fec96681d684db039c6408d4d06820dbc42e8bf70d9e182c1b0882b0232218447487f910822a7c55181a30d2a1a442d785ad0caa195c13680a9015e050407c820305260a5429987d1019a01ec06f426d845203740ff906283af2fdc696864d0bea40620ccc61720e5032e05f8bf7037e08c401780e7190235341b7886111d22174415885b106a0d046a88aa1154a2a7c5518c4105120804a2e8de91bca379c3f4828f052232f41ae81d71aa61e94849833f0ae2182c375860111de04642a894b502d2032c0d58ee901cb09347af40bf837e02fc01780e703320394137827d04da0e2e1898f8084db082c13e94052126182c1a995c1252219540628ed90caa4afc693420386820ac2072c0bf06a60664849860b2622039208cc203015608a2072c0bf005e0dbc42e884110b6409c0cc87a50d9e1e3c1a980e718f635241a092db1a6e09b4276824b1f020c4c16881a3024a3d7c79585fb03360174410880702320a4c07282b084db2fc4144836f10b6409caf4836106a60dbc42d90271a924b6c69b80e718f60d0454588610ff2217442086cf23e2031412d833f0a2e4064147829d0d86349c15882ed03d6078407c80bd2be9066605f802f033209b41c5836f0a5b216c81389f089db1a14aab8fae87170d4c0738c7b1a9635241a095510db2216c42e90272052219c3ce84e30a12182c3d9949720ca555a136c35306de216c81392dd06de216c813827d04d9066605f802f06de216c813819913e237941b7885d2052210442d902701ce45741a9878918f62a346a58d4917e2219c82284e30c22187427692a726061ecc65b870f2aae19b40d184f11ebd066605f802f06de216c813835325ba06620ebc61720890666144824b06de2174814884110b6409c073915d06a61e2463d8a89151a352c6a48bf1208a219c30e861109c613a4953930309da32dc38786bf034618ac27881eb03da23347b58e6f0102170a017d375017e14b46a680e719020d045518a9f26b6354c1b7885b10ba2184420902911d251cc69685732a6232f4148802f1bca21440ff882d17ee185c1028fab0f3a1b7436a8f9d0d2a1a4422a842f086616041de8f871d8e) (ReplayFast.packedGroup 6 0x154c2ee856f0ad215b4047876d1a96447439d873518ca0d141a992e5146e28e41b48fb71fa23f347a7885b0daa1854306902724b61ebc43486590f8d4b963b687690ede17742b4856d011e4474383879898cb31b43cc8c64a23b3f3430a8617198e2f4496c905d818210f26a5c2a50aa631c67db8fcd1e9e185430b803722392296452873b0e6a342a452cc9f0e66329a3ccc3530a2a4d5472d416780ce471a047c08f0ed21dbc2b79462811f1db43b4856d25b2175c2ee816718d21dbc2b485df1f923edc1df83cd1f9a3f0c7dd92ff1d1e023c21e8c7082cf1db43b4876f0bba15bc2eb85690ada177c8758d4b26462e046668fd11f920d243838fb71f9a1e647a7816722e621bc45292e520ba328c39a8d19265f0d4c28a9356a5cb1c1c3ab92e509ae2a3e2888a8f260541761a7834906d2216c423811720b94c8e3b6876f0ada17747db85971f924c661df83cd1d1e47dc7dd52ff882e3a3c7e18fbb011e3b2a6a5c5df0bae17743b7876d1a2e2e740418d4b01263a1a6a5c4d11a954bce22a8ff6964b2c9403f9596a5db05947a352e59a321ccc68252d989fa11fa968c51121854b3674783cd1f6d4afe1a0861727ed473e9d486490f2a473a95ec2912615416e288834520b543b61a290ed28414ade4829570a5630d1430b92ed28494a861b892818d2223a445b527b8c7643aa935c4d30a4d4966924836aa497545c95552499096218a91dc52708425542918c6410dfa1ea27c2c34106d5131628684c50a453e0e1ac8dfa836f3e141e783c91f0506d60db81b50a6a49ea40bc30b102d41861b09060a44b0c3ca69520f8df651c2903c03324b12076030881ca31b01ac8c651fb868e4cba8f8c347263147ae1a39330a36b141c9ee517fa8da54e4166517986ae301a8b7c73b096942f628890bd0a4545561a98351069e304a89bc34b0f3d44869908ad4a1eb169c2a84f8d890612043818045073d346e26984d11a35182610a86089d033a041e08e829f0b3e141e18f8ca1bf14448774e739cf639cc1e08e74a1a313f42414a8f951e24aa861d0df0a4942f697288b0a0e7144498150638a22416e1a990eea063149c812c42106dd407600c800b018539a60ad8e689fb7137c2004f43838a36e2769c35321c12e2e283850517153b3e0058299020a5722591c4d116453b0e2328de49647134c5914d8f810204da14dc29b1b1d3af61e78fda9d6b2e8c2678b869cf314442924e6b8e9a12fa734c15f0485396e1a295508b9f173c8554e5786de1444a064e4d8e261c8c6724e4b86a62a22722d08f0f3d38c637687a89bf71444a084df3aa720b2c164815b28d935960ad8d649bcf0e7c00685509bcb0a6490346518a7a152c3284db5a45612126c9c7030591363e37791309aef141c2828b309acf134c26384d11a0d2ce62698b389acb05740f94d599fd23fcc1e48ea09a9b01a491e4d498f220a5c9074d37828603da693cfcb1a4e070c0e38e6a9a4f397c0e28f429a1b0ce41664ceb9eb631ee73881c51eed30ee1a183451319303e283850519b92fc68338d65067d2e4e4578b1c951f224c2924a8b83263d82544c34525e5284e8149320924b3b0c1108f4891cf0d3c60748e381664e02446c35525a121b67938e7902523c32425c8930a4d21262698764906f3dd4738812f1e0d20c61a1834515c120b626883d381020f4a410d52306dd201e286849a8fe3131c2698ce48fdf1d8c97f85268f572eac1a58c208e3b00443f846e18c420d2c9b746c58dce3ad235fc3530d1f407496d46579a1a219a11ec23d029d18ae91581890ca610fa312d0f70f49125642582da86631b3c3d242378d9e08da17bc13f09090ae62bc870484d70c340d191fb252108f6176833e81eb0c3caad40ed805e08f407380ed05ca52041f240ed81ce08f407a838b04d603b2137c1792b5d09ae017823d22060d94942826b1f0103d601783650f2203b4833823d22061474942905501ea5804a5840f5847a00bc88180f5234a3cac7c080ed250a1dc47d280c50b3a04b4ab68e7f03ce525207ac02f06ca09e4a4080ed01ce17d411e92852206167432a87070a3a1e443d5810f05da54a419f820b037a4154312862b02f6177c0fa81f70ed647548618f3b28ea002c0468f4d1f623c3c19882ab0d7e125462d40ed81ce00bc11e910306ca4a140768f8104de0c4a076c02f2902440c17b91a527d24a141b282790f22147411e85f501ce0cfc15480ed01ea3cac36282b90282140c2138f9c8beb0d943c88e6885ef00bc17b836504f252043ab80e7250a0bb411e81bf2206167428e8791067e4154302862b0aa6177c10b824b04d20eec7d48f5f1f26161c9448687119617141de92568573193c15c84531f310bde008801905cd08f601783650a3a440c9428791047a0a2c146820b04ca0cfc0a780e705d90b9e1b2948104f2049a11ec02f06ca0bdc13e9103250a039c11e8657234a4f3c3479528847b00bc1b282f704fa440c942823d05ce17d211ec02f0f224a14881836505ee09f40738657234a167428e823d0dc208ec7e193cf08a6180ca3a847308791b8613e86e105fa0ce486846e184fa06a4a4a423d818208f2362d4a1196d1b0e2c390bd0b890cc664a8cbb066232a2312c625196d1afe63f8c3f19de0d441a0917e8c4b33ac6a583450c491a3eafb82a88caf0bb42fa439385e6)))) (q (q (ReplayFast.packedGroup 6 0x12a46e588df0d72472a2dac7570b6216d43ac87af1c2239022dac4fb06fe056c3ca85010af611b472145b18eae1e4c3c88e030b62421c70445b18eae1d646f58e111c0d14c61bf83a11d4e1e5428084fb02b6382c915857b1daa1db485d821921ea11b4152857f0b3e105429885b11c3a38a471d84771c721ae437188f10d0e45941da8dae8b631db42bf857b1d4e16c42e088a50d1637849eb8e368b6342ec20a8ea72456086446688cb11b61a1c2d885b38bf21a3431345b19d4e16c470d93d71bb516c627d837f02b61e54280857b08da4f648098e2722ca0ed46d6453198ca37242fc868d119e2292160ca390742382c7538ed51c3e0b0423b8df0800728e461583bd1d4e35cc6b5922b1daa42ec00185b50aaa155c2d885b31aea35ec31f86fb1735000e6b788530a6228e46b5876d0b3e35e427d837f02b61e54280857b08da35f487a8d63077a15fc7538ed5054a48ac6158d73067a1e449ec88d71816091446c88df11b62f8c34388f5119a000c2de86e31ad20b046bd40038006475c2e0871312e1214e0ad8a391ad615ec87a8d6302aa1db42cf8d7909f60dfc3ca850108da35f42bf8ea7077a48ac025833d1ade4f6446b8c0b048a35d446e85f910a61ae46bd92671ad1302e3b6859f1af242ec20a8ea7245608642bd8c2b1ae60cf49ec88d7048a35d45f184a894730dfc3ca833d0a021e4c27d83370f220cec0ad8375232215641e78a3921ea11b42a8857f0b3e48f4027807300de01a41d88d61060e09ec6ae8d631afa35e416b824d02aa302c60981a10cc61c6c8e6523da3220f3c1de8d7f1d4e48f251cd19107960f3c1de8ea705fa35346b742fd8af215d429a855906ea0cdc19d83b7247e013c039807500d235846b18d711aea35ec6ae85871c1e35e42fc824d246e35f488382fd147148de0aa86b905ae14cc916c8250341474e7538090a32338cc615c15b0ade30aa707c7950f22167c70791298d4219fa51cc7930f22168c51c50f58f2a1e4c1bf90f4a0b7141c82d4a0189ba2802891c60f000221c26f0c7950f1e37849f38ddaa23b1e4c3c885a50e95441e3c987910ee2421a876c3c1240538463c9878f1c21421e2d184a70e95402e2ac900a9c2b384c3ac8e14a0170f3c8ca4e1f8aaa155c71a8e1f27b2384a778c7930f1e0b043bb82b89d4f37f40f08de89c230b0415c4e0f8f2a0cf419b87910b3e4a0c13886889b8f1e4c3c8874b0e9a12241688d4a9b831c447214d4ba20e098a615c7950f260dfca534b258d4e2c923d7c7590f5e11dc6fb4c27985619746134c71882e4462632cdc11b7a36fc9ec8dc6964b1e543c78b2497c71e543c7868b0d1a35d4592c23b2b8d28e62538754946f0f241e78dfe914b155434685c08fcf385c3f1ce0b078635fa3f0c7e11ae2383c1e18e028fc31f846b583c71bfd1f861df83cd1ad91ebe3ae8df08edb1e543c9815b06fa15ec2a847699c2238141e18d728cb315642ab8e068c1b01841f545ef8c2a46d215dc2bb250d177e2c385c48bbb0afc32943eb8b0e448a17ac33905e90f66210950885f70d4c28390ec85f3197c87042878696185c8da422d85823a9a0ecc1d91d3e3f641e68fee83b3076475583c31fc107661df83c71d2903be047876f0b2e1db47e481d9045a03bc747422d877a0f1c7dd84b3050d07663b7822d03b23a3c1f894fd012507663b6876f1f920a1c116876f03b23eec1ec84b283b31dbc0ec82f91ec507663b782fb03b23e0217cc22d0ede165c17c87e30fc242dc34383eb1d9649847e143eb8ede3e04116876f0b2e0fac0df92371f850fae944824b02863bc42208fc31f9e0fac8c893cd1f9a05c47a742f99f863e0417c85dc83cb079411743df847248aa17cd261246e3b2c0df91d2845b1dbc1168f80850f04b4798422f847243ea116c76f1f861dbc7db876d1f921da47e885df1d1e50dc43987d30fce00b4117808f0b2e1aa411685ef279a06fc0ec8f4f240e3d8c78a8053010a04b4798813f0286097a116c76f1f6e1db47e487691fa2177c747943710d24454117808f0eae0f7c2f48fbb045a098c7b1812d05f63cc2116ce8f00aa1aa4a1b886f11ea21a434385631bfa165c244848f1e620bec7b18593050e3d3c3068047031a062c15282bb045a1b8c19f86b705f20d943aa460d9d1e04bc78a428783821e2c143819c8bbf1dbc047859701df3e047e183f701dd17760a18ef084c7164c894422f8ede3edc3b68fc90b2e0ef498c40ef83de48b2020c76d0ede3f24020856d0ede4b32047d323008301042ef85690bba023c8758b84811f01042ef85dd0ede3e047e192530b5a2c92020c08f0ada15a42b785530ede31c43b687690ede17742b785690ada023c88e83450aa61c1c07780411f6e3f447e68f4f06a60dd436a86150c1a054c1b4925b10b621a481387c70cb21eba077cfb71f9a3d3c30a8617210d0106020808f0b2e1da43b785dd0ade15a42b685df0aa63e047db8fd11f9a3d3c1ba86d50c2a18340a9925b10d21f1c1178f63032a03bc24488a4845f402c8dc934f1de23eec13184411f9d03be0e085931d1e248c7dd4041811e1db43b4876f0bba15bc2eb85690ada177c6a5911d0a7a14ec383873b0e6a0d746328a371f023f447e68dfd1e9e185430b82ab1a022f8c78a92d9087a11fc020822f051613dc0778d95047928de38387690ede) (q (ReplayFast.packedGroup 6 0x29ea174c6cf09090b8601c921685833e8c24c8f26857f0ba48f642618a6a14fc326422d8ab6170a0f4c1b71ce506e61a586170a0e1e8203ac0e7159100b62478db28007018435c9183225e1b8a000cde900023a9c1ef94a51da9000617091911c46000c0008e17062a35fa001c2e1005a388c130855503d238f43ca87910b3e1a2433f81b904961a2c03a8f43000636e402983ea83d300b47118dd51bea06e63ca87910b3e44a2016ce23037237547118261045a06e41c38d7f03d221ac130855500063a9c19d8deb005a0f846c341e98b021a342aa800302b623342df93a71b7643d42bc8df70ebe40cc1ee8df0837308b41c3858104c21a342aa80031d4e06e446688cb10d61a1c6f481e900ea0afc6b58d7b005a480c6ad82c11abd0afe0f4886b04c215540018ea7057e1e346de8dcb005a480c6c08d9f058308e42ee42bf84c221ac0f48003057e15546e582c10496467a0f4cea724e607a2160ce071b3600b403791991b190afe43586cf058106e61308555000616fc3ab8e1106fe098400187950a0213ec0ad81b9057e1d7c721846d220e02546e193a705fa16c215fcd7b1c7e4e9c04a8dca83731d5c70881b8845b0e1c2c082610d1a155400080031bfe37646b68ded045a21ac46693a70b7e36fc3ab80951c223852116c0031d4e00b46c48239045a194c70982bf2406368a1f0c239266a194a1c3c0011c2e0c5601e806907c2474a03acea709f613fc2d391b900ea424417890af21420f7425c42fd9ae20f7417e42e18002385a165d0331c1d07a6778907080030004711402d806231c2000c00109823a9c1658001098213fc23f40019bfa00040168e42812b1e4c3c885a505e21d32016ce2d1de213fc242877103d2000c75387930f2214c415f92930aa614d42ba83150e960bc4244922f012a38146b98e2f1b8a00b413188771bbe21ac11c9119082e362a04acd7f1b9e07146e3400183d20e846fe8451000202541ff400188a237f4000868b0b1e07a41bb80031d4e3bc41fa8e0b05c235cc6bd85590eb216fc46688cb10d6445487688bb1abe35841c3853085c3000470581e91c66163c001855905c216d2228cdfd000238b42288e0a8b6b1a2c00185b50b7d114622881e90d1617cc75385bd1de2163c1bb84ff070e14c424243878ab2000c75385350aea49d41c38d7b1c6a372c8ca9085274d0e1e2ac86b90eb216fc466886b11e6402c8ec83870dbe448c6ba45f39c66000c2c78ea70ab216d42df88cd119621ac88a88bb2016024c6b0413d827604f4002409589fe025423f45bd807a0fd41824001800207a47198e2d1c7a382c2da8de90b7a38dc3c890790ab2000c75385f32452364420b93df10d221ac88a88cd1176454c6d986270cb242c46e74659838a463c6bf46278f2a1e4c007803d224a35fc0e28dce8be73a9c0128031031608e46c845b58b6a15ea2decb251bd1000622880010d1a09861308de88003000429a84511c5a16d42c781e900063a9c2bd86590b7e23346fe886b0a62390470590ed1b4914c6023925e88a307a471940018a62000422885b59de237f2228cea702b61e4c3ca8551001e06340f48e330f22000c1bb858f03d215ec32c8451054a16d415f8e37164a36846eb87cf1bc5114634684511556137452145b59baa09865928e36800307a42ba80011c6e1a34719400183d215e42bd85750aa6163c00180011c5e16fc4659115117611046d681431b3100060f485790af6154c2c7837700063a9c2fc80011c0a381c2df86b9119a232c438911502aa22ec2208dbd1b52365c93a952d04c23752000c1e90a6215e42bd80030002136c26c8d148af738cc0dcc7591c8100062bc85530a6207a40018ea71c6617e42c783770f2216fc465911511c222ec22080010f8e1ae46d88d9b00d615ec38d8d190cde2e7c1fa824b1af606e40e28dca8af734149e083f51af500062c785bf119a21ac00093df082a114a298c58f0e0e07a41d0837700063a9c27d84ff1c4a380c25a85590a6215d42bc8e271c561a342fc86b90eb216fc46688cb10e244540aa8aa71176370c3c092751b5514c62ac80030f2a1e4c3c8815b0aa211447138b251bb9114634685f912622ac453b87110e3647f20f4c1e907e613fc23f8ea7059749cc83842c19c16462472041e99bd21aa40f48450845f19843368d1880070ef41608003217616d20f4c1e91d4e1404592822f087907a6753850108724f5421b40038582000c3f382cb0a623a9c0f492730582000c1de876d08f2165c2de84310af61dfc2f945bd8c4e3832165c5310ade0ef475382cb0be617c42ca857b27aa43ec11c85bd24c21ac2313cd6f078e38622dec2c10b6b000c3f3457b9d4e14042bd922b08721a8c21e42cb8a620b040018ea709fe0b2c76a916d0fc10b2e19d84ff0df6120c3bc82ca8af70cf4280863f08761aa412245318a620b0400183bd1d4e1da49158ed528ee42ea298c003058215ec1de8531217515ee51b8d6d078235aa298c00305823a9c2bd8d6d078214c46b5457b80063a9c1e783c91bfe14c691594771da90b061de8ea70125012e0aa953480070ef402580031d4e3532025d19114720ef41e882c10b6a14c42dd81c5009640cc6de404b86fe0e8475387950a0213ec0ad804b245615ec76a876d2176086487a846d054a167c20a8db918ca36ec6e68dc924ce) (ReplayFast.packedGroup 6 0x26741f9897d26420e0450443f386ba0ba4105827f07e50dce8188a251402287c0109375145a141c1ef88b3205222044588a3509f611b427d850706e625f2236d055204e1dcc5048a6904fe11b435180a914b128060109375145a141c1ef88b1204e28d4288828725f225f44ce8a650a93152428d90548a9338b42a48a0094cb1a2c51a894305d2005c0078a1125562794ae0808b12c201fc5328eb0952b141c4984a878682496253dc4d3144929de305909294e31cec4784a69a95a2672532ca1f0cba28d252fc35925952966305938e949b144497c4a4b86b20be2072cee901ca3eba523d37f0a410e061c0837d0706141c1a591370f421b3c30594890909290e2839136948355fc0e081c71ed50c5618a8f46947714442868a8694731f540dc4a199fda3ff42208ef893a3101c4c4c3590cda033c7ab4373a26e1b3c1b948bf8faa1e82351c33d13110ba6174801c86e70dcc351446da0aa0cf40008240862b3d6c0e18f7685d30ba445f8505062a11b450448bf85d2195450c85111da643842928a0913a222c445f9461212a28de06292ce88db286417480210caa14441a987b31256224c29384c109a617742364a19804228d4287802105d229a44f3c50513bb409429249d186a60d5c4f248bf8f12195445888b3204e42543d987ad06520d4c5048a11080e500422146978a36049425f446d94be289455d85051da511461ab90e085d322fc1c0837d05d210dc34d8f9c85d322fc34b877307020df42268699087a22fc34c90930d4200841bf837d08a20ba4526846d03d10ba64e8850706fa0e0c2888525116640a43cf813f05d111461be8a4b08da11447c349bd9d2a26f474f49d1868a0d2c4be49cb9fa23f2c3ac8fd29387114c7fd49bd87823ab24d4d2810a4d2626000824292e30c6ca3948bf804222fa4b5d3b9116125361a2947292630d1488048f386825422478c30d26c92386263910091bf0f24749469787020df434e8697086d236e29088d7910a22da467c10b090922ee1b2827890a7195422348178fb222dc29047e181660ada1f9c14b04ed0e1e2f3808c862b141c2828a6483b3033c96741b788f60502010c7912091007650c8387036e003c01083f32a9a0074849863d129a005ca8d898901661e94367860b062a0764a1291f110b91e3631e87a883b31f841f941b7836e25ac1c382a5129a2a7429d8017001e1534045807f03b22a5438283190db23a320ecc94d036e25ac03f8017001e022c50c8a9d068a0fcc18a87e106ce217c40581390982076452085e3277906de0db83868a8704e4405885f06d506de54e8a19068a0fcc18a837d0706150c141878d0d1e2a542f287e106ce217442f9029101606dca61847e836f0c541bf837d0982137c09c81b714811f861a8835313525054552477387020df43b9478d87020df42848a590ee718fc82e468f8db20d1443385eda576247c19290368a8726242a18a19153a0fcc140894d135243e41008a9d14320d141f9838106fa2174430882b0ff2511c52c82b7015210f435384388a87150c6f490548a87286454e837f0a3a051c28d8aa514e23cac7c984990f310fce076894c87c318f4a1d431581f214ec2a6837d0706253407387cf090a286418a8a950e0a1db41f08f3c862b0c541bf8017001e0df426f8777148202343c6431581f2005c0078315011a1f3c2a184df09b21db454a83f314e1150e0078017062a02344a680f90a7615341be83830f9e137c24280e70e090c564a680f90f9e0c5407c837f06fa0e0c26f84db090a2904538877301020e8c74d431581f214ec2a6837d07062a5418a808101ce290426c848514e21c143b683f394320f861c3853107c10c5654a838107060c541f98d730a06286428d851d14e22a94298c3530d1d0fce1f9896b01f214ec2a6837d07060a9424287050eda146c27085e701d90fce07c85430a76003c2a6837d070600740df894d00fe0e1c15287cf090a1f843828141102e17c42f683f30a623dbc06148178a76003c0df82a5031a01fc732816513121f9e7b780ec8fc31dcc3bb8e888f9f0df41c184808f5f0a5c1af93fc8f1b3a041e483cf1f691a3e1a0868e8edb1e3c82a4769868a542236fc30f02ee0b3a1b9c37320a9158e1a98dfa86e70dcc7524549877a1da21b9c6df06fa0e0c242810b06e6152426c8769137915263c889dd13a2150c2a6874b1b82270a1b9c0011b6e054c1be8e0b0ac60dfc70b87910a92150c1b98021002e15346fe876d077a1364911874b10d242e47218687222a163c35c88bb112e36cc09382ef05a2373c03081a10496199c3448e3c8edb1e3c3b48a4b0db2291a36fc37d1c16158c0008db706fe385c3c88017001e0e0c3ab848509be136c36f87692446293451d89bd10d623346fe92bd0ef2279c719830d22a6071c0488d7e8ed30dfc70b837d002e003c04687e28dbf1d5c0008db706760a941648779061e471c7198d7f038e4902351c38107063904281467f8d42440a337c35f102d1966087812929de053a298c38106fa4d9a160c2c11f15076629881d88c4f212c48e45f38a32140a2eec6f31d4907661be837f03b116f62f282810d590f661a283d90a4d16d61bf838322dd16c61e78efc8a630ef4236c017001e0232228c37f1f260f0c73f43e18a3a2a921efc50f0a450e1e4a6831581ce272a17ec4d3098e))) (q (q (ReplayFast.packedGroup 6 0x390c25a848d0eba342c68383b916fa0c3432e86632b26327a016cdfd000236dc01681c3038e373c43a8d7e805b067c71e82cb1c2e021471683c51bfa1e4407580951b9e371c29a81d50e9e0b44179802d1a9507561658e17033e38f40428e2d078a00046db8de90b0a37f427d84ff091212dc13187cb03aa00ac6bf40eb878a16140008db70ab61d5c3b585c51c82233446590b7222a481c45584411b4a36cc6ce80eb05e601ac40e81271b9e122443a93c11afd067e1658e17010a38b41e285851bfa00046db879309f61e4427f819f1b9e16841be890f05e221d43b587551afe390424481c7278245d4463437d801e1e541658e17010a38b40cf8dcf0b4205741e285ab09f613fc72184b5091a1d7468386c50ef5067e1e280011b6e156c0e18061033e390c9dd91752305067e03080011b6e070c1e285850ab616746e387570bbe067c46582d1222a0df2042c0850a9235fa042cdfd010a1dc404a8dcf07720b2c70b8585000236dc01583c91b8e14d42ce8e3d03aa49149e041d5800236dc3ca878f10ee21e485b88d3117208b410c868b0d1a192c71b408587720b2c70b8dfd09f613fc72185491afe0f240428db3097e12644618b7d03aa373a042c2cb1c2e15246bf83c9000236dc0158e43077216142ad85ab06ee054c3c7879107c6373c0429153045a15ec29d868b05a210ac8c38d4b1c6e207c41287110e1642dc2998d1d0c2222e2042c3c900aa00046db802b0b0a232c4698687222a1f948cf93c1010a1224067918d1b3914ee1658e17079200046db802b0b0a156c3c8853b0b321c642a693c1222e444a2cccd4b0e22329a2a6c2190b5615ec3ab83c9000236dc01585850ab60ddc0a9878f0e321c349e0887710f242dc43888d302e6184411682a51c6e1a2c852453b8f1e1e4468e8713194910ae0008db70f2a1e3caee821908ee1e2c70543e3800236dc2ad82cb1c2e37f43c882ef07c607560ea8de887c70f242c28b8716ce1c8c389917727810ee66fe80011b6e071c2a642cb86e637f41dc8e2d0a760b2c719859907c611e41f78db31b4a07c40948d7e8597388c6fe83b91c5a14ec0008db70ab616d46d285dd216e233440a88dd0856390c1658e3d0eda10c42d98d908edb160c0008db70ab616ac3ca878f08ee15ec2e088a50d16482c71b45b3800236dc2ad8415085e38dc11085b28d2f11e46d245dd800236dc01987930f1e05cc90382a51c821ddc8a445b58a760ee423c8e2c8a770ee4716842b1c8637f4705853b0a9235fc71183f31c6616d41da8db28b6b04a46d280011b6e159c23d8e412446421493245a790d6488a2a4c5491bf914ee7058dfd0a7638cc1e7854d9afe15268c08de88a770ee471684b39bfa11b671183f3a4a237a21dcc42b1c8613ec19b833b09fe13041dc8e0b07e636cc25c8491209a373c18382d7193e0f2c1e68e33124635fa1f9c3b90856390c1f9925d1c650fce0008db71c16160c3ae83cb22124fc446643b988560ee42d385991c660fcc23683d11afe00fc888446d88560ee42d3859907e6373c29d84b31afd0fce7218e330eba373c26084fb066e0cec27f8db309720c1c24882d7196604ac1f9877a877313042158e43000236dc27d84ff08da38cc2ad83b92776232c34385491b6612e48b2904d1b9d1526215846d077237f42598d7f0a76373c86a8de88a7700046db8e431c66156c9dd88cd216e00ac0b982a511961a1c2c184c11bfa014c09791d71b4a0b4423e877b062512ce03991c2877310ac721846d1c661d742c184c11bfa13ec27f83d11afe388c03491f5276a0edc1dc8e3d1c6e367425c88a5215a232c6e78687049a01640ce446d8f2a1e4c2b6912b215d10ae2d1842b23ee35fa215c4b31b6637f4883812d1c590fce23e8da487071e4c3c894ca8703003c0ae87950f260f141df8e331c16166c2b6855086ff00046db83c5077e388c7198e0b24c24ed46c881711c6d0df62ce87930f2241dc3aa848907520f140778e3286e737f400781bf000236dc3ca879309fe37a40498d7f038e07047198dcf02ba166c2a891690ada388c928847e85fb05042408483008a15dc215839e85d30594113402199ae34b46378d1f0a6234a200ec7112605003e00e800f09823a9400784c10042042c3e7402185d2003c26085dd05d21b3c01042e9801e14ec2a682fd0e0a146c3b6402180420ba400784c106fe0e0c263837313ae2b0454083410a220d4c1b5885b204e4c0c383913886e70084174800f0982141cab8891d123e224c43287690a4a142c2888a3b0b6a27f2174c00f098229ec2638021142228d499e85dd1d4a14444dc8a2d0d9e0d24283909f0f3d003e818837306fe0e0c0108a35001e28b428383df271622d44f287d705d21b3c3b187070e221a5c50842e9a0620dcc0078a2d0a0e0f7c459902910ce26e41be8383119d003e29390310eda003c0108a3512860dcc45888b3116a409c44087d70a364a9450889e50e2253243b1899d0d9e0fccabc87a912fa2824305801781664e3a007c0212062250c50f8527116640a4458902706e60ba400b800f146a144497c92a5133a27941c08a2d0a0e06e4433897d13725704825808b296e25821c0c8b50fae1db43d2851b0d9e55ac5084373a06228940109375145a141c1ef88b3205222c48138a351402287c2a48a11255627941b99055295a) (ReplayFast.packedGroup 6 0x3a592c46102ba003400a815b00f2023409884df021e4b4c9d7847e949f29f452793211301274e2a5853d02ba003400a815b13a6192c2f281f7011a113426f839125b243fa4e9cc272b7200bc2a585450d02057400a801b13a62c9406a80e5037225ca613c15d001a00540ad85e503ee0234605cac109be0e4496c4be393222a8455e8ba3a7f22e062838b8094432f8c0858be302c2056c510870105992ace3b192df06dd28865108ba3184e27d44c693f910be1f5c5f18ab3181605840ad82cd0d9e1d8c3898bf11579309e5108be302c2056c1b7885d20520b3436795710a0e039a605c4c114422f8c006816102b6006c07394a5059a030c36787011816359c016851b08c246842404c0b89820e44838939320ce302c1a68c138a0e2a22605cab3099a29f25f8c79106ca419a510cbe31746278450a8a21001a057c00a816102b6006c269810b059a1c045148507271628c43c883650dd92f8e5d1831307ed2e8e1ae8b9f82be05846f4833e9737145cab94b8f8a0e2e0e1b78b8190c6224c1b843f79aca55840068015011a0fdc7b944ab895613825b4cf7f1e420b5c7ad4b259556253a267c4cf27152b0622694c69577056c7a64a919522271c36c8a98905f246c48f882f10ca1b44193836893a7274c55e84ed15592ac63248e689557262c557903513552a9e0ae800d002a056cac89560954b1c8c81e4a9d811a07da540c30d0bd21e0253dc6f3205929a61b089ae94cb12d425b8707021e44d252cc91f10ca3e1251dc5192aa90f8613f83e0946b1e3c83348c7918e0dba516c081262d28963149092943f1d0c3dd4a138cf21f0a508cb41168a1c4c5844a099e5e3c4c0948e848a9b09dc2a682709403037c9bf852493fb039c59049e584ee57442cd49d78c8e521a4dcc513074611224cecf0d1e06123c784497d8e025194849496390c20dba4b0c459090921ee64b8cb70a1e409443d4943880e1fe444287d901b6106c2228079070a0e841ff4923810204e2487d37f01bd2376263852290f7149c43d852491af11a408e84b891a700640098782919f1d0c39e8372918f108429148c39e76002c88848bf868a4bba43dc5071982134c9ba8cbe90f312641ea48758c1643aa41cd4dd01c12076203852511ae10623ddc5190f75205630581d48fcb1b6495b4235846a0cfa3f1c0ed12911f3e9e285ad212618c41b9437d8b3a424c2fe837c8f9701bc85947b9887e453c7a847a78bc61dea1cac395017a10e23a5c7511a921d2a3c5c5ff013e104a007c00f1bcd1e0e0078df28ee7003c8bf476d801e52a23aac00f1c611c3600795388b1b003c2c646ed801e2fc2312c00f0c491b16007946c8d2f003c36245df801e55222eec00f0f051716007921e8b6b003c3dc45b3801e43ca2d3c00f28b5166e0078d948b33003c9064595801e54322c5c00f26d915ee007948a8adb003c9834551801e46722a6c00f277d152600791568a77003c98244fb801e4f2a259c00f289111b600793988857003c9d143f3801e4e321f7c00f272d0f8e00793aa877f003c37643b9801e429a1c1c00f22590e06007912486ff003c87b437d801e1e9a1b9c00f0aa1008e0078022860b42bc29f841285e3146439987ba85970d4441c953c845f01a48fc41df8b06155c89941dd8a0e14446fd8523063639120eac5070a2222fa0e3c59b03be50220cfd11f06d1059e94a885c81d700ac889409594262172042d03303ed017e1178c26808304ac6d9402d86e600b471982cb1c2e37f427d84ff0082017c3b7877901d612d471681c7078e0efc6bf8e0b03e200fc182405f808200b471982cb1c2e37f427d879109fe017c04280951c5a0f1c6bf81f127a62e8c75a84b5099234f204ac02d096638ca042ce0b077e388c1f98e2c80bf01040168e330596385c6fe84fb09fe02142cb8383012a0bcc25b805f033d02160168e33059637f427d84ff010a11b425a40859c860214020802d1c660b2c70b8dfd02ce36cc0e38e2d03aa07c46bf87e302521a5a0eacdfd0596385c0168e33008202147218167038e38b419b833b171e1c4c5b483070b36067e1f7819e838f36cc721833706760f1c1c08d7f1b9e0c1c0f882d716d1059e0428041005a38cc1658e171bfa43646e7805f171e1c4c8c3881f216e059c71683c706fe35fa0b3c041005a38cc1658e171bfa059c0cfd1610fc5059e0008db708ee11e472092071b4902563c987910b2e1d2a042c2cb1c2e0e8c020c02d1c660b2c70b8dfd0f22010424480eb010a373c0ee911d170e37045c140859bfa00b47198085012903ae3b787791c8612347164095801e00b471980951c7a165402084890596385c0008db70f2a1e4c3c88963170e15442a9856d1c16169c40f918705a21c8c3aa8e42812b00b4719879100be2e1c6f4865d1c461aa45c0405f805a38cc0428dfc808300b471982cb1c2e37f407580411c7a162c02f887b104a02546e78061033a37a40f687910cda2e1a04ac4fb09fe436425f84b70ee2025202fc2630752373c02f90d91b65010600780eb005a38cc1658e171bfa00046db87950f2613ec27f8595010a258c8b485511c82154c2b68e0b27c636942d3887704c6373c86c8167097e010404a40eb805a38cc6fe8b7d010b07b46f4402d8596385c1bb8dfd000236dc0a984fb0f2213fc2ad80851c5a0f140cf8e3d005a)) (q (ReplayFast.packedGroup 6 0x8d200ec51100390bd619982f4914b160445241d38002074a4e3c0012465235e28d88d693570d8c50948d38016234a3d7c30b0f5d165619a85948f1710b43c548d58c66235241fc0011b6d1ce61a3883e8b4b169439c46e98e3a1ba24cac35124dd17ee1a085fa93230d04adf49818a26535a4bfc34b288d25d61ac958892e7000473e4595867a16524b7c519119e1efa4b2d05f0c8e0304a3a9273289d23ae24391a3028113b62838acd0a0e2de48128507171623ac2768ba50a3a1e444b6852724d6504c26084d117422e445c28a3b08c2048caf089650a0513b65ce896f16ae51dc2768b6292df43045ce48eb8a0e2de428388eb174a2e2c1a9896f06da50941a08b5728ee2d8a4b7c507171625b443088630ff2224c9358ba10a4e13044b784d1170925be22685e30722100c1fd807900d2038405491e321fe259620783b892b3082c7a0489586a2138c2738447107a225418f903691d7141c27184e72206505432a8b5d019e111c44a886516f20d441b6831f10791a063c7833e8cbf0d8c19f447582ba2aec7af81c31f51080e148820285a7143c8774167819e2692007c78f20ce0d345f8800f02be056c1b0835d02ce0b4c23a82470c16191c32f8a311332286c2888a5e8cbf2fc432f88eb0a22297c340850514b523ae4fc901710c6224c9359375156d1a062888a5f13e5197e5f889b3133e26542888505149d11d61b0835d028a05241698bf10cbe152c2a2868121261e9423a80e50ed63e0232fc54b0a8a1a042a7874d212611d4072c15d1ebe3cac7d980e505ae2652169cf6f001d059e5f88aa101ce271c50a834106ce216c81388ea801f2fc41698167146a0d3400787f30ff2409c4308959284a2642007c00f146a0d34054865f12b224b44329425056e25ca4acc00d0036003c061954d135523aea5689a48cbf0adc4d9400f8cbe003c2a5854502ba28d42fa83610292553434489730512039232fc2d30cbe003caa68015003603541a1854b0a8a0574144868322060394555901f1365197e50a800f146a17d4849834d06c25534518860b0cbe286c28892c682cf25e45189035146a0d844cc400f91d6059c007854b02ba056c51a814106ba25640fc87a505861bcc1894959a7a2424a475c00f050a0b4e1b08a3482cf003c0ae800d002a01e48f488eb12b2039c4c289c7016628d41a68a1506ba05141b08eb71d7636146c1942513da2694169816692b314144ac80e10ff2218445b8a35069a0d741b28965284a39e4518496592f2405c4ba49598a0a02cc51a897906ca395c4c848eb92fe28d41b08365133e40d4533400f801a0054007808b0282003c0ae815b130228d41a68365029225644758a2111921dd43d2495992ce25744ac896512de0d0c28290de9443005451091b714f92a761a98351136529f618b88c88cbf286c4cc865f146129ce34c86a704e927ce51a835d13e6293e2928a43917a219480b4a0d8dba1b5429949f5a8aa24d24f4c16102b60b324d5c9f1295a26aa4f0d4ff1565274e2838370936b0d147f2879e9317423c26249358a0e55c2346c4d327150fde26687190ec500be007893f07ee00bc184893d069e0c3c4a8893506860d9c42d902712922fc4328d2a512ad00be0078935005e0fdc29e854f0ca224e449f86cf061a24f44a4834f1f0a21748148a430de6254a328c70513020c4a017c00f1292194401783f706261a344c0c35d14691a364c0868d001e254c26982fb17e2255a4c0c02f001e25424a7d0292699203e28385228d1b003c49f465182c2056c407438d8a221eca017c3f7061a003c49f8935127a25241a787a512a6141c9b192b10c1618844a78c271289003e1fb8a21001e2854017838c8c971dc4942438d861e26d418689e1052228542a2815d002a056c1c68bf1146214441ab92bd141a146c2308a65276211fa1c6c15d001a00540ad877909be2a72017c30f136a0c344f0829102ba003400a815b0d9e1dac3ba8777250a07dc518808d0a220d5c3798a290a0e4aec95e80f9141a146c9c9846107b62992007c3f714421d5c0df815d001a00540ad800f13021dac3ba877703ee023437986cf250a00bc3258f0f1f4a3ea47d98f870b060e32325c39107da194435a402f8a96151429e864b2b7200bc7d4836f1f561a0442e8faf20521a345568a43131526065f8800f07ee2884187830d13d21e944fa83f714420c3c8ae800f061a29cc1a9898106d640b442d885d204e40a483989d30e46293a539cbe313f127d61fb8a21061e0c3400787a513d2003400d80c3130227e44c88abd069e141c9b192b10c16309c557498187ee288418787a522ba0c341a9836b10b6409c4c092ab13ea29b626382fa93030fdc510830f0f4a45741b5885d2052003c8168a7d13024d8c0dc860b184e29ca4f4c9c713da2a84148930b205a29b2007c3f714420c3c186813f17e2003c4ba89ed06de21748148b250f4a274e4ba89f52642274c4f44b258d9e1bcc52189f4801f0fdc510830f17e203e40ae815b001e1b3c379847b0ed61dd48ae8be303ee01e4a84885b10ba217c813902910164aac098810f033229f44c08a4314d9003e1fb8a21061e2fc43d2915d17c6542442d885d10be409c814880b2556003c1fb8a21061e2fc409f89d2801f288407c854b0a8a14f40ae854f02b6293c230851b164a136c23f81f70bd2) (ReplayFast.packedGroup 6 0x169427389888b6b13942718711093516ce2f1844d080516be13e92908b4f141c95c92a4801f00dc00745a586b219b4870459b86a243ba2c9c5051cf116361a190628b17045c9dc458993fa319a16bcf6905ae3ce22bdc33320d105ce89381728adb15c42ff80228007000c5c2456580062d5a2a8c0030f09153e001896e8a97000c467437d80060df22a2c0030f9d14f600187728a77000c3aa44fb80061632259c0030b5d12a6001862488eb000c362446d80061a5a215c0030bbd0fe600185dc87e7000c2e243f1800616921f7c0030b690f9e00185b287c7000c2d343bf8006166a1dcc0030b150ea6001857a86ff000c2b6437380061542175c0030a750b0e00184fa846b000c259418b800611b20b0c0030855057e00183f282bb000c1f7415b80060f8a077c003077d039600183b88123000c1bf402380060dca00dc0030045005611a818a801f49f42b39238801b101c4c0400380363e04006800f037e006c0af80031bd2469a001c00d002a000c007801b02ba05841ae83070ede11d200ac01b002a0bac5cf4015801a000e00781bf06220b0c1528757001e06fc00d815d002a056c7a68f5f08ea245c0778fb10aca1de48e383e71f663e941de80031f2500be0958f20803f04ac0978e52801b003c0df801b02ba003400a815b1e1e3d3423a8f81122e00cc00f87570eea1dbc7d88fb30556159435c86e311ee42e404883bd07e245cc7c3401f801e057400d815b122e3e0423a8f5f1e9a06fc2a2853d002a007c2f8919b077a0fe41f38f871f4a3e4c93e80610b2621a488a88ab0752460c795848923563eca007c01b095200bc0af815b048203040728aa7061e2fc42a5800f129225144ab893f127214142a7454b803612a4017815f02b603943ab8241027e08640ae800d002a152c2f281f7011a0ef47878f4d1ebe3ea4019855b0d85153e1a0906281cb006c254802f02b6057c12085890a9639a42a2854f17e237a4833835d028a05241b0874d01ca1a647ce4589801e28d44a4895109a6149c45890270ca1152e00d854b0a7a030455844a992ba12a44b38b8f12d912a6007893285cf1a9484941c38c2e141c81541c19ec63d3c0e08e8e82cf3f2c7b181c31e9d022e520957f1e8a07147aa401b8952162400d82e712ae145c72d88631126252428385248037162417384a900362e3c550401b801a005400d81670502022c1b084a902ba057c0b08e5b06a6145c42d8863204e224c98187b313a61c1c32a896701ce09ec03f81431d1e0c1c1884589942a12a400d816704fe25e41a5828112ba24fc006801502b6141c4e988b3116e40a43fc87a1011601fc2aed0230442399a254c01b02ce505449e8abd127a2a6400d8167127a28a41a9827f131a509442d9027050225b44a9815d02be14443d98655095209ec0628edc8953006c49e824b14d1059e00d893d02ce0b9c55e8aad0496151429e854f02c256a432e8a691c7a1662173c01b0f220d8c833416785ce286c3f18bf105ce12a400d836105ce0574006801512ba419c41f81671b9d12a600d827d12f228c4288828685f3143c14342e7971e1f8a0b3c1c105cd05461a28a9080372fc40a8893d0fc60be454e801b06de216c42e9027205212a41a293630c16416c557947302ce299a17cc15117e228c43448a1b13320d6428382f8895326bc55e8a4d1559059e0608b9082a32fc400d893d02a228c44d98abd153a43e442e902902ce299c2848a89117e1b3c3058b91027e27a44ec8867156e40b454190f11541054649e801b05060574006801502a224fc514899912ba0d640b38a050a1228540458e7900fe438445b87f901be09347374151927a006c0a88a9902ce29842828e5682a3006c54e815102cf030431f8b9082a3396c42e902910b6409c1a2816700361a2c10c8151126e267c52a892f0a0e41cc49a89f3117e162435c855d0cca420c25449378506396c431889310c21fe428488bf0c162e440548e792046259a0b3c93d12a6569449b401b82ce006c4cc4689927a28a200dc167127e059c00a801b0512035434480cf22061a8477c42e79afe47a46fe416785ce059c49e8b8f135d0b9e0b3893d05ce2e3c4c642e7927a30ec1a8836d10b620d410095a305ce2e3c0b342e792a650fc55e4167927a2a644d290f910b620d44c2820106a225240738015003603540b3903515420d948d282550caa264c84c82e707252f8e1a882d295232e041b649ad9126274a4c9c93d187614f4006815f002a153c00d8be30f22147437680d5029e0b9c382899302ce2a4477749938a0e274c28788b321de40a41a8893513261b644d64c2b86a2309e36c8a8885cf005400f82e697c726cc5508ba5970243e2344ca310a96151400a801b13321a2406a80cf1dfd2e7606288209723057c0ad8246927b003c51a893f26ea25441b7885b204e2524328c35d06ca194449e4b8b82f63d2a5c2c69716ad2d8e39d933d06212d769158047090d2d5e1dc902c964b1acc2fe86b48f0b034c06880230bbe1e1255dc5e5050207ec01e81f495570a749a44a7d919a229252fc08f2189296e0628852949f130426984c716362c5423093a4944309fc83249058a0e1b64482886688d70e7c211846b0a05284e0058007024d0b8e17782e301ed27e61a5949293e71444ab9454d86b60ce414f854c93db0d5486942358002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x440c8d287070caa031449c8806931b0dd41bb9481157e0d4c7c2886110fa20b4524839109be3f824c2c50d064525ce2fa897292bf00cc45689f68647148c45e886506f60de4191921d06520c841b5432386560c8c1b546a58a1a141429188b5101622c484a88db0d4a141446346a5815214141bb837913c625041ae80b312f6050407c94af12be1a944a88443018a266c32a90a892f30dec1bc910106520cac90e48db86ea0de428288da92e74dd455c496f913a14341bb837b093a25b684588b50a4d25762fa8a2a913b2574551894b113a03b24aec95d152614541bd83771292285c4a589c906a6128c7c289ef10b6409c44c9303093a1c1c08783531f0a217c40588610ff2216c81394ad134e23c44b4896780fe566ca57495d9156285a251c51506ae1c8c08b84a3052242224abc7770f49254e05488db91b6106a4a8c37706f2033c290888b088922768818655250a1c1c1bd837706f250544d38513093622743ec844b019e252a4a4c0e7129525160c982de913717d4551489191360ca4448489b8f120dec1bb83790a2a1c4444d493f881a008a49ec49b2a8a110a49cd383089524de1ce801a926700b428147558a2e0ddc1bc8754925f1c1c24d43d386ea0ddc1e9476d8eda424a2a1c0810a85245e30586cf0f511db6305876c91ef1c1c475c1170bf51f8e1a285090fc50e661cc9392919f04943a3819891570d4c448c37b06ee1454388929f25b5203614b954a8fc70dd41bc861525d651ca3e7c85b06d51e1636787a10c1651aa3b6c88108311d564f8865d11211a961bb83790889128e1bd83770e46128a34bc10b1399159e24887988a171b3cadd426b8a364b4a12cc1a3061a0d6c135825904f50c7e141817b0bb607f2177c0cf06a2143c44a90ef06e20c7c99588b08447111c2738520836751848e84175846625ca03ac6cf205224d2020c3bf029d00ce34b822301ce141c03a829702160a940d98d4920220004016883f1b4a0b341de80330d9e0104716847709b2382c9c2856724fa148c43988b30fa640a489b81748083042c0d990111b4a00b4260907107320104177842a8367088c07380750d2e1a94a5280a90216142c36781b30a0e274c45988b720521fe489b825b81c201fc5a841b382165294352850b052e096c3778703013a0cf411180e700ea4f0c1ae80bb1eda1db4761801b03660c1c3a487f0858f529408595cd04660b1a285c09d06ba0a5c1668043046648ac2158625090a3b0c29b84f70036085c069814e84b71a5c11180e704b626b4485425b8dde1c0c36786970446039c2838075294a4f0c2858755226e247444985230a1a096c3c287070e8e1d8c672425b8446039c03a86a504b64e123c2d09907de48523aac075294a1a949e18b5117b6096c3b1876717aa1c1c38885b917be2f6428e909913564852285c6ef0e061b3ca52809d067a088c07380750d2e4f0c1ae829701763db43b68ec3003606cc18387070e8a07743b18cfa844701d434b82970216529435280a927860d7458b8b1b158e293c283850b116222cc45a9027105640a43eb8755067a096c58a8785163e088c16686cf0e061bbc89b87630ece2b5438385b90eda426433a8b18844707fc054816304662b541a582228f0b07fc96d94c90e220c6c57481dd04161b3c56a935105991d5658d82971a92404458f8001005a38b416684d90d9e55ac58a450ba78601d458d8697162e141c52786a5098a148c58a851104b6352458f40758d2e1a942858075052e042ca52834501524f0c1ae87550f0a4bdc166816312e608cc1b781ff2ab22d523c2c6cf13e91dce4d6891c8eab1a9428586b900e9142e34b94a501520d743aa836f10c2217c43187f91016224c3b980e700fe141c26980d9026e148c062810f0a16053a3b9c10b0eaa0dbc42d90270ee61e146a49011168a00b46d2835325b62cd409284d91b6604ac71647858ee6042ca5286970eaa0dbc42e882b20520d1414b86a5013a096c59a9427099a2d143c282cd0d9e1c0c3778ab30f3e1c1c2849099165618141f780c1042d1e160ff80a902c608cc1118ada8ee7042ca5286970eaa0dbc42e882b2052218c4498345052e1a94054835d0a0e24d426286cf25ee0b340b1897303fe08cc12d822315b11d5634b94a502164f0c1a280a906ba0a5c3aa8b4106de21744159029126a1b3c97b82cd02c625cc0ff823304462b7a3aacb8f01cd1a5ea52810b0d4a0a5c3aa86650d2e02a49e18773174201fc3bac0e10ff2258a3b9c2970216529435286650d8a1ae434b476f8d9e1d9a3aac2970216529435286650d2e4f0c5a586b90d8b039c5a142ef8d8a0bbc0a186a5294a0a5c085835d016e027480894a312e60b343818755050a37a23aac27104f60b0c14646c58d4a529414b95cd1d3a02dc21546c380fe04dc40680e08d73134c81846978d2e1a96a52810b052e0c240be82c70002404404e865108563b0a34bd4a50152042c9e182970cca33e45bc8b1d19de134c344c527147a22da332d0930e02539a328c297061205f43f6801a8c4b0a5c97b82cd061249fa12dd4a5013a042c19e851b024a518423085030c0e17c4a5a80d304b646bc97845f1a8ea104a0cfc3530f1208041a1819e879f082c14e82431442010c00d43c987923f8c1e18ff087930f3c1e48fd88bbf039424245dd8de61ea4a2088ea8b8b) (q (ReplayFast.packedGroup 6 0x182c20a834901f208ac260894b0ace29bc230851b274a27bc14882ad02c6091c19ec33d041e083494c45679f0a217c4058279045613042658a3f0eaa2a8c25187990ace27bc3838131150201fc4b447558a261d52455c27926ea2a6c284810b0b6a27223aac37b06ee4a14a40870713de045c846903c8b6b296412b456b817202f400d45698ad615a43d4427984f208ac2da875526ea2afc26389928eab16d413c822b26ea13041bc895514560d4c26884c7149229fc99e89d51f0a216c4319027212a224c83985930e0e298c4c48953033226c4062852f11b516d613c822b0b6a134c55a45b5845609e448b88ab12761344522875514ba14141e985110f1214941bd8379116222f44008865065216d23aac15d15521d54511493b89a608aa48bc4d3098e29e2455c4d109a6131c55a8ab9148a29e43c784610a32140c511836f10b6218c84a88931156257446dc123031603941cc48ab881e297428283708f4f4694135806f01460efc06a43218c2e27e213cc22b0642131c26984c104f22ae45428a3308c24e944fd8b810ed109e611584d304f22e3c51145ed868a141c2f6893484f308ac26382788edb0dc4210876884f30d94283850f290209e44f58a0f0d4b0d3c1a290ee865f1b644da4321864208ac263905b141d0c8611584c109a2134c1904323875a09aa190c5110a0e1e1c1bd83790a4a22c445988bd100240a4432832906421e7c36784610906042c19195bb0b6a1444283852511620de41bd878710020cbc2298e208b6b273c7c28a22865f144428385251162409c1bc837b0f0e200419487b10e0e0c8445990290f3e1b3c3d3432393763e144ff422b8b6a1a941158323065d1a5e23089ae86471e2428383230a220dd41bd837706f248742918321116622dc0ea902910fa1e7c36782fb0d2e281cadd89ff105a250234bc60b0a0e17bc3108a1d12f6250446d80a9144225444cd43238a22141c1918a0e865f16d434b8a7f04561a941978a510eda553453a476d8a22257a197c5110f1222ac07c810b065e270234bc6a50456144434b8a2b0eda298c28283228edb0d4c3b6810b150e27523b6c37506ee510c5248527116e21f441689548d2f1a941158985122e1db41ba837707a6149c45888b7117a409c43e88652b1627c449d8697105a05744dd476d86a614441ba8379131614143b6498b8a4e22f41e988651f0a26fa48bc98501f21a9411585110f12262c50383d3136e0cbe282837506f60de428f88b111662004420888106420cbc20c891705611db628f876d1165262e352822b0a22553450e895f8cba257a4c2c1410f1e146c23085030f171e2c849422b8d4a16d411547018356008a115c22b14dd0f4e23089b30e02424c08594a523461212115ca1707a603e44c289491392252c1a0878f06a6146c23085030a86262c1a98f8510b6217c813880b026a043c28b8edb045526161a983d301f2146c54d834506d6216c42f90271016042c4e48135021e2614aca9170930b2a6c1ba847b09b611e454986d91fcd0f4e50b84610f120d4c1e98a7b205a136c99e8a9b0d9e4e944e4834513de0dac4da829111372174274889d0fd221048149475055e1e7410e898687a70d4c549889b15360d141b5885d10c240a443e8a931296039c4e48867113a510c1e9489b86a6146c4b689490d9e27244a58f8510c2217c43e87d70ec61c1c38989ef024a45c426c83d387a628fa352c5b5130a1a944c7889b153525b60a095b50f51257e4af896c931f2694282898f2062281a4cfc675143d263e4cf8461134a26142da86a5131e1e3c4149231139a146428189f3881e27a620689e38a96276e28c846106ca062c84c814f13b3066425f84d9250527368188a32931f141455f8a631456263c87e89f6931f0d3c9248f8506d627541a19477131d26962da89850d4a27344d28a2a939b26942fa8a3293671184380810b135f136424149a58a1e0c8a4cfc5b5130a1a9454285f514fd1a963528a79141e29bc1a28507134a270401989eb0a1e1dce1a791008d4b267c3528ab9146626944ed803307b227ea352c99f0d4a288c28389af0ee6219a4d7c7870a0e14643c8837b06f226dc230810b294a02a42878371243a236c4598321140e40a4a6195ec935b0d943a392e88d4b1a944cf49a58a0e2686a2a8866933f2a8c5498a171296039c4e486d906de2a4c42f87d7133353fc3b1498b89b228fa4c2c5b526ea26144c588bb141d262e4c58993917629fa4c5c98b0d4a295c53787330a321e444c6d09908c228ec26d84b52736140c091859f08da103c2b2498b8fc622ec5378a750a4e22f4a0a886521f226824c2d375157e2a8c51986a58a1e1a924bcc469023a37924b9c78f08c21bcc87584db2a1525be33a82f092db0ddc1bc844292bf222c293495da34a03144a9c37706f224e62878444915714141ba837912a6050244ec5070a12295a403c86528491a96283834512f116d644e896f022e1434352880713c625045038033136e16d451587870a0e2244511837506f60ddc1bc8523243a22dc43e882d13fe0e4426f8e009123141c4c588668b6b1e5c9ba85b512ba28ca2daca2306ee22444b685b4900f045c35289850a0e045c087895f100e4dd449c88ab06a62a1c4e749398d7225ca403c95f0a1a0dec1bb837912aa275453189f7131a2ad44558abf250a) (ReplayFast.packedGroup 6 0x42e407080812329044633487ad0b1e110a05ac27f04160d847be94a303020b0c13b89e502024dec14c84ff1a6d02ae287828719c602aca0a8ce8815708ac283834b0a1e0a1c67189d3116640a43d086110c161e7c45a880b116e209c3fc92e719aa092c50580b518b2219c672826316e201fc0b2902301be07240e680a9015602bc066858723fe283466488250fa213446c781110341098e67182810bca098c64984510caa1ab205ac5070a1e0a1c671834b13a622cc814879f0d9e22dc3fc88b1204e4b9c66a80b516e2443c81140b5850202d2131c30d03462aec2a8852f0856512a05ac507016a0c241878c93254e339205ad21b11a60efc29786510f06324c4c794e0804f245c28785071832033c4e985c5116222cc45b8ce9212a40a43fc89af17aa0adc06f80a9004e01e4040807f19922dc427a8ce30cc225ec96784470892098c20588770fd602d227ac5e7050613d462c834910ce1e84672860b136757fc1dc44f5a88a13d41849576936303049ff49af93a622dc3fc88b320523064067850f0a0e0d2c143934b0f42338c15b80df19aa182c054808123fe33224d2c0a9070a106a2e3cce70a1e277448b8ce70b8e35044d38c370a1e26946a386b91a86139c2828d23135e216c4308863212a23a444985270982134468489b1018a51f422349b1a41e31e46a091a5021e26c484c87070e6a17ec65a49b1872219541f3869128824b64305813f2be126be1b78ce6934f198417749a59276407c28283410686348c63c947717dd171e67385c71a8e2694a0a8c36934b51f417746ed86a20804a8c45c78b8a30dc1b083530b8e2fbc13f820b12b2348c28285931da622f432a886520fa09dc7c2806d01a231e423a81810dda1c3427f8d37077d171e1a98511284a163435c885b10c2218c27385051a8642543fc88931a46149c26084d11a1211342f18391298a0fec20183a1075e01e422280e1018a02a429780e50b8d266e9bd904b024d264e1758f4a911b0a4444641c38696070a4c7c65508a1262e847926a930f0e4427090d0930b134c482474ba9461d2a4bdc9d3019e22c441a825292cb0d242f747858f0a1e7a4afcfc91d1e48bc7e147dd8b721f749a0495d85d60f3a48bc9171669254e32e9572922f25744a9891715b225944af4969841657049488655146d259658a8b3712761414a028b28929703c44a5491792a6245c4afc5f51679245e58a8343122e25764a985f5167a3dbc4a98b1515b20d0c9ba8b39247525561a983432b3d254e59d850717062c524a8c50721dd166e1a285070b352276283889c8fab1f54433494b80e2049a4a4c2c304ed25063368ed29277197476944218842396a48bd01f166d227684f9320830f061c94d8b5c91370d1444ad2a720365422417c20b12ca09f44eb47e3820657821ddc5a307751d56168957716d11cb637d95ba8bb3176435a46cd81221ea21ddd0a1077601bc8d244a3853e1b321bdc7370e5a008a1bbc21108550dd684c84610a3a27648d242798eb61e7a115c27906ea2a4c115837b04f20dd4549822b09aa28fc1bb8aa30a321e44230850306ca128c46d809f01460294a52856d847a4a12251c22b098209e41bb8aa3119e14641ba8a9309aa28fc3c884610a0609ac8d28949075a028c18980e527260f5c1bcc3db14110dde13c8375152608ac260837706f21e3c3d29093115a1bac26684d514de28fc230851b0a0615b41d5826b1f760494189437984f20dd4549822b06f20dee2668a6e86f309e41ba8a9315360de450b8353068a25241b589c910b6217436c902720525504ab8437984f20dd4549822b09821c1c3898199024a27ba1bac279129609e407389c90946285c115837b14de0de42658a3f06ea0d4c1a8834f1546269c4f794150e6a114c84c83e728810dd613c822b01ce27241bd8a6f099628fc2518a1706f24dd454d8f8510ba22041ba9475288211344c386cf257e2a321bdc2790946285c9ba8a9b06921e1c11584c1205a11849d286cf13de0a444da8769069e226a1bcc27901ce27241158a6f099628fc289937515360d24251878706f60de43f18aa3105e22741ba887f10020ca43aa482f894609e49ba8a9b04561304a3a95e1072251048f1898709fa10dc36780a90c1620bc88d47e384f208ac53784cb147e039c4e484a326ea2a6c260835301da3e142f1885d11020dd4af0839123c61194a6283fb075e15aa1bac27906ea0de452b889d29d2106a2b3c5152ae5128e09f8279142e09e49ba8a9b0ace0d4c1a88aa3134e50542518a8d0fc6295a2b3c2790216272407c9375153608ac260856714ae128c4d3889514de11849d2894b13de43e442e884104061b3cadd8a3f0102560244ac27926ea159c52b84a3134e2a6c11584c106ea0ddc2658a3f0722225496c840d081e11b40728917075e3ed4799876b09223f5a44ac39121fe10f4226860b12962a3433080cf112a22fa48bc10b021208ac260837506ee0394215807300ca0ffc7da85e90621128e13c8109020608ac1ba8377077e0d8429780e5115629bc2658a3f0722128c55191a523aa252c0398e911de6035c76644a384f208ac0848103077e0d8429788ab14de132c51f810b1392128c4f7842b029e252c27c952b01d922ae28d818b029d159e13c93751536142408589c9115618844c38f8510ba40a4ab886cf1082))) (q (ReplayFast.packedGroup 6 0x140411e833f054649e42a0822f09b612d423f924d0ef508be1898461143612d423f822f04bd286e26c911104bd282e08e812503ae048c1c181450286062c05b80a70a0227ae19f92790f490cee28d833b029e0d34230851113d6136c25c8707218527ae505851b0676053c1b094610a220c4c50d89eb0a4a22cc81485a5183e219c6104a1b88c2286c25c8707151d286e26c844f1f85282e230851b1416190e26d90eb0972190c318837a9417146c230833b029e0cdc2818361069a0ccca30851106261e943758a0b0a4a22c481387b10e0e16940cc8c1f180e13049c54a0b88c2282c50d91db0971286e0eb846109b211ec227814101ee02dc9278a1780d2282219dc14908c2144428d8a15067611a413584bf1416130438389eb0a463e0c4598c212052219c26d8c1e88d3118403780d50146140c3c98001005a44f426c83ab05d6473a19dc1d708c2146c10580d301a20efc07282a101ee0cec14e850308d214dc29f8a1709b6159413584b909020bf43b5822f07ae282250bc4610676140c072874d2bbe12fc34b8304942b118428d878f0a06028c20986312125283e05d818a84df082c13e826e941712fc50584b688d3146c0688469077d283601d8140935f26bc3d44a0b89821c1c2b14a07803211a62349298940b02ec0bc8248905f102c41749ff868243ba2d6c0b70b5927f65c582c293f7151c29f874c93f3082c13f824093ef064c16c49f58cf2477a4f7d2a50e264aca4f5cc5713a22fea24ac927032212524eec1291e292766212845293af0b0c35849d5835a41aa4e7c1a3060d273639c88ca8fe3252c13846f18fe2009caa686f119c21fc401389171a3e273c61a80e718ee0d042fa8d3d0a2e3dbc5f680b326ea34e4ac591972ae6218465886550ff2037406293ed1399273e4e885f51a7927369b98b8c936f1c9c41149598cf22894a0187310e5625640af94b88de3009c378954d0fe125661b994848de32564378802726ea40942c9852709a634824acc6f1004e17d435c93751a891bc63f880272a9a1bc45ea895919d2009c48b8cd50166164c4598881136729dc9c746f18fe23dbc01346e5858657022d6c0bb003505a60b4816b10ed15161c2841c84c315141b1878f262a0fcc3d290930dca1bc413083ef0b32456415e82a3203a05021f9c7a5297e0fcc37289b28a8b16b42a293c513670fbc39894848fe31fc44d9497b81ca53a23f8c7f112b2009c4db897b2126182c35c93131a891f8e23287e2939346944e0c52f08551fc6013895919c633a44db87f1212626fe30589bb8cba26a24dbd375004d26ce0768916935f190c318802282030c240bb8297020240424c7c30902ee0a5c6a48101ab561fb481f820d0202006a4bdcce30d7234fa4acc5f5004d23d628780cf0cc24b3a3ded4330cf20d8c2f294170f7a1cac17548d399d2393464948a7889e1aba44bc2eb0d5921de39387cc90e30a0cafe47c78126349a371c6e311ea1f1a42ac793219920661b187910416521c13e947501820aec12385392946011c0c642bb818251d419f82bb048d08ae1158a0c827b08ac09e47eb845648da278c22b09e1187e115861e8fa308ac3e84005845600123e6c22b112d1f2611588708a6708ac29947c78456215239cc22b0f8d1c9e11587cc8d7b08ac3e44651841a10aa2e3c5b70ec913d630a841e843f18fc06092f4804f245c01384f519c234ec07683450b8e2fb41b7885b204e505469e851706a655cc3d886630cd2087a2dac4df0ef5087e32a930d1a3e039c63b83450f0e29ac2da84e90ca2182c30e821f010201fc6818b8d089a524210fc22b06de21843fc885b1042038406480cd015e087c42886bd05264c22328c22b01ce31dc1b7885d205220ac9868d1f068a29ac88d90450232111c36a86dd1a72225c32880790102340c2d9c39109be16ca328c22b065a0dbc43087f910ba210441080e1019a02bc10d87cd01f60ab22dac22b01ce31dc1b7885d20524c3468f83450f0e29ac2da9137184e182c30e86cf0daa34e442a8897114e1c9c14886510102302c681465184560dbc43087f910b6208407080c9019a02bc10f87cd027621422e3c0e718ee0d841a2827f0416102c0eb94151a3e34f428484070a2e0d4c2da95731f0a182c32a885d20ca27944409029015202dc0098465083655c41c286cf0bbd13d60138d3b19c2245c0768c35122e033c1a2835106ce216c81394ad1a7a13d45f6858fa8fa1bb227ac34506a2039c63b836710b6409ca568d3d019e21843fc885d20520adc41080a9010201fc6818b8d09ea142468f863f23fd13d614183450f42309c30589b31a71111e814878704ae111c88d4449868a0d441b3885d0f0e4ac430b8201257e111e2748738881709fc4ac42998c7e51ea131c29d077d06062838320804f171c5c780270b8d02ae1aa903c804f245c287802706c202ac5ea820b13a622c44599027108222040c08ce304c633a43c8833f051e0a6462c8349236a17bc3058cd5018251d440c8246853351dc66a8615221e4e3a131c20b0a1e4b74780831b064a324c8da85ef0c1633540609475048e03e40b1800120960ab462c418181562f544e988b70ff222cc814888111624254813850f1416141c13f895919aa101c05a8c5906921e843cf860b0c1e186c83280a9220a0604a0a811119d1060611586d5112e) (q (ReplayFast.packedGroup 6 0x2d3c5a6832f161d0cce6bb851109a62d2c3528b0a836f25e408594a50af206dc2d6425f89b20c8c58f8b4f161e097c085905113690c8e2888523117a21941918b1b16961da45854323a7162c1472d8b0c80bf017c037801308c2146c15c802d0a06028c18242b98a3601bc0a181d709b211a48b880d1008203944bc81dda726452c34b405f85721304191802d01ee004c6bb84610666017c0ee85790e0e12c20eec3350ac62c7458d81dd15e90cd658f8b4f169a1f94581405f83ae118401680130282040c23c851b077e140c22780a3249e104c031820f0bfe180c02f8245048e1aac14192c48667118408594a5016e15e428d8033097e140c4fd85f08573050c135423b852e0c1a0dac5631f062ba2009d4050025013e32286330045004e0279475018203dc28d9461002651dc23081d702062354321814f06660cd419b91850a0603941d883ad036a136c15c41b58626169c5918fc91646129c23d9131146a008c2b789cb16960bec5a64013a8ea03043a084db009e518407b9477062628cc5918fc9005a518428d9475018228ac0088013000e048c23784791156010419a8a350476501c0da809300ed08ee9bc845504763e7251ac2470c7e27664ec8fc2946751d406084d90e83075c081864304d5013ea029477009e136c28d814305721cdc8b842b98a3611841a688d51321013e027947700de51d40a1851b057200b451590af0b46066215cc51b00de51d426c81d7020656ec0cc8041229a1b0432282b92279013e0a18a3128ee51d40a1804f04d6146c191802d01ee28ac28d93951646018c230826b11aa11e429388bd10ca28cc51a83c90ade1d0251ac3131379169e58f8b1d16362c142d38af494672c4457b958b164d1d063a487412255017e22a8fed1d523f7c1e1805e809f050c0278a3189b609aa027c51b064600b4a3a8143009e09ac515c46f1027103c0724323828628a2036c20b04fa0902027d47701ee018c036804f01a60c640e08812809f51d407b8219037e28ac518806300d6013c191847904d528c614189b0864711547f68ea91fbe0f0c1914a2b80d628a626c826a90272b3c5618ac709da2502191cf511d52204c7ef40f781ee51dc1914a238dea417a21cc45508e610e250fc0cf1845283e487852680bf1a1402f8ffc94173aa47ce91811f85237e00094b2809b0fd41f4804c8e9b307c9528c068b634ddc2d888df1fa91c161a9835922f115e605b8a0e864703dc4bc851b08c2075c019810b267a529405b818b003606dc26c802d0a06113c2098f191e6e151c29f874d272a01a40948ea8836f11841918f8c81ef03dc0db822f0af2130426d8527116622f4814886506de05266318cfb269a33f207bca0b029203dc28d846103ae13640168503143e04fc05b84130a8e14dc38290e8943f118428d814909b200b4281844f03ae03dc50581b71da2050408184791fbe287c0929461008211a40518fed01ca104c03185ff1d523fec1e184171a01287e26c844f142b0c4c7e14a0b89b605221bcc1291d523f0c186809284bf0c4c7e4414981ee052423083790332097c09f95ef0901097e07b814906f209ac0cc85a303ae118428d814102060104234946106261d34a72853908fe097c1cf437983ae118428d8125023a048c0a28143031628741898383016e12d40538501067e0a8c93c854108fe42bc12fc3db04bd01061b08040829303dc28d846103ae4e941a68737141628741358a1f02920de409f8481090615dc926926308da4e6c355437983ae091c122828316c6297c0c6414983ae114c0a4813f0902120c2bb839f0ed60de20a4c4530282091c122933b00020cfc1b081490516078c50a4a1f8a360cd41058469029d287608e8123028a050c0c582ed070602dca904a0b88c20fe48e7434d88c24e940eb851b22e2235c25a8123028a050c0c58383069a02dc0539279268918c6293937f01c103de3188a0b0f1e146c23081d709b6136428187a5089e11ec3758141016e104c29f820f143a006c18280f7053a39aa50ec51b143a12fca72914528c2018c5044a1d80d201bca308313141118c684986311416066413585a30951285e7fb8f37025a3aa24decfb71d1e0f0c7dd43c9879226f21a6c77f0ef6559418841b7836e5014a3a80c10a3611840eb81030c8615e426084db09b200b4281840f01ca285c3838a1d069a0d4c1ac814f077e307c6108bfb03bb1b640ee4a1d8a221ec450dc84b1255285e28d80c1097e01a450b45798a36118446a80c103ae51d40818643280a066413585a31322286c8a694e50c8a15e4a3083bf2be5286e2d195bb215e4a7450bc06f28c20c4c12f4a159d523be406b8ed091ab4e6c46a499188c211b41bd839b08fd190e091814303160e0c8c2422fa0be1e3ca3a851b08c2075c23d8503081e10340c580e501220ec413541b7845e141428381d70a2206dc0878125023a048c0a281430706190c63a8cdd195a17141a08991186255cc0c895008c87282c0dbc22f0a0a141c28881b718ea33741a0835306d6216c431902711261ec42938707067713040cc41b788c2146c321851b142a053ca3084610f1e140c3d283130676539429f85a3082609ac05b81b686770ccc0eb84610a36066425f84d908f6113c0a080f7016e285c00d422f83ae118428d833b024a047409181450286062c1c180b7014e) (ReplayFast.packedGroup 6 0x4c2fa881d002e148426985a712422f6a00bc8b3110222c484a80130bea2074849826d0c16005c5ef48e3802617d434284530512238c6118c1d0cba3e6a471c2891f3619843368cf691ab33cc5258cfa8dff1bfc3d448cf86862452460d389295921c6062874c903b2b545828b131636143c269850527162c7c2fa8b92902f1ae45fc4783975602cc60b45eb8bd61714304c609184106de3c1880d0a2206dc49588930a4a164c2738989182d20362d38a1f17be238c66f47839706139c2828737131230bc8cb8c088e6f1ae469946a5a02e2f3a304cbab0d4a305a1ebc6b91a610eae23084dd076212d41eb83ab0c111a96287889c8c1311fc240846d01ca104620886088bd733f46118bdf2696337a0c7c4750281011e0c780471c91174601c8a0c89ff41042f5429f84160a7a257c4d922e1019e0bd9371049100ee0bb9445007607d40338783016e1a9201dc03b2b5612ba0b6d34728c205b427f45a98756174439b85a88bd715a42f541cfa7d6082c0e781a513f23d2c2d682a105d51f9676183be8f772774798476da04e41ba3a6c50f259d1d0686e8d8e81af3b9c73d80d71d890a7e0d6829f067d12de0d784b6853f0a7c0d7895c8be71e442f947298a3252aa27fd4612b1a22aa25dc52726fe036a25bc7490605019623084b700ca023225bc03f00761202032c06500d24b4a0dec1bd096d047e08f8aaa803312ec0fb400b8032002cafb88aa85530cfc27f82a909711aee7e58e8f038a3d8a352c1772a0a416225dd09b227e12ea32fd0330969191603192468c8704bc7854633848a15d412044ff89fe576419f40a7803616b405346038a0e1414618437b86f60aa4a9445f18bb621c22e5c50f19b6141440b92ce8833101c28291050b9610621e5c3d107963a4a15cc46d0571172e054860b1441169e2698cfa8adf52b458f454f982a169466944b18a324d72253c6b30d62172c1754469869e0d44573445f841e41d2210c60b11810ec623084b500e645c215cc4db0e661dec2f182b8869b143c20384448657031413583a112710c9632a92ce863f118415dc4db27490ae626d84610a321ccc51d87bb209e12d2117c4db0332136c39b8990836f17143a640f78c7a43aa027c7910416197a009c013036e004c15d804f250a1d1c383851906ca03dc7b7879108c2140c0eb822f06560ae418984c109b2544c19280c128ea102c46a84792aee152c21f831f069a440c7b186a10d3a31ea1a6cac5069a2b2a192c1d7064a0c8c227820b04fe034c13986af138e090a027c013009e06dea3b94a5076206da027c46103ae013a1ecc5e705061ad21d8c5190f224a1488184a526e10d364828acc866f14d429c85370546442a15dca3b09b61ccc28c8461096a01cc3c88503267a075c15d80e501460caa15dc579028108be11788bb002508be00982bb045e0f4c7b78453069a13044678313066e15e409f8f2f02563c4a19bc8cf06ca08bc3c8851908c2140c1e981d702823b2408183370f4e22ac7758a1d041a035c25a86811d0a0af4a8983db08fd0d3600982bb1ede08bc22983650f22146423083d303ae149c45b87f9069a02a405b8579027e4dc445594ab018a0c4c06d92771e5d0d3611787910a32118428183d303ae050419b946106263b247de8eeb09b2035ca898e84866f0d9428c814301460c8c1ba841329564ceca9443238c0657e215dc2bb00260c8c26082b98a321e44230850303ae0cac051814313b609ac3d3874300de42bc3f182b88647004c28c836505761e44230850303ae013c191832b0146276c20987470a6e54a48a6933b0d2e43a2195d1a5143a4a12192c46108d257dc0518143097e0aa4a9484128647004c07b836505761e4428c84610a06075c060947511aa103c8ff810301ca062c4ed88ab2a261e9c23c806f0e8e152c189831f0a4e22f4432836f062626f4747807f16d9013e28c8791009e440c942939b143a281c27d91a48577004c0eb9477294a02a405b8365115606dc06284c12701017e1248245039e45f2027d2850e861cf487e83650f22017c105804f0575097e96795450ec503de1b2862d0c72153a02fc3650f22440c94290fd0e7a1d0c9e7804f041e0aea009c0f70026017c12f8b330a0a118419186f321d6136c23f860b070a143c40e432381ee097c58f805f00262ccc3d28b4d09a60f4c58186cf08c21e3c244851b0a0610141a085050a1e149488088b3116a0c94194832b069e21043eb82b10ffe1d8c3b380fb0d76117c2c188fb0e51097e07b801300be097c1e985111ede0c8c2828af9165a0d044a943238a2250341a9893b1f0a2bf212fc0f700262c4c288805f1ede2c64a1888b1204e42547808b0528c2031432e92ce80bf03dc02f832304be2c7c5a78b27068a118426d84d10a4e22f44329509274a2c3a12fc337064600b402f801301ee146c23081d709b64e94281825f05fa1c1c0818199096a048c0a28383215e0cfc2a082a2866f4cf402f433588425082199c30b10190c8e02f80f7002635dc1918b1f169e118426e93a50eda2c3a191c05f267a118426e80f700264e9412f87070699097e6bb832306a641cc496886504be1da47c28af28647144458283572185097e7c28b0080bf097c02f80f7002651845918d7706462c7c5a783d9161d097e26c805f01ee004c6bb946104be06dc2d383331606)))) (q (q (ReplayFast.packedGroup 6 0x1aca279d3a1089e1aca1d5c6550ce61ed423684f28087010c00b9369075512c62828bdd17b2185495043ab8756010c2fa84b108a6004c32785a90a7602cc7fd81b70bff186467a45a980262f7489d8bd88963010c25880168a7725644c58b1a8087010c1d5c50f13cd03be1a1834115a5010e02183ab01dd0f5e0928a7087571e3c009851b0f4a424c2b8864d0bfe42fa191cf01178d03be02180130c9e03bc19180b3036e33d430c89c286472c7c28883d681df004c3278bd920422f72021c017008603bc9ba83230a76146c28285110a4a22741eb88b3116e326c05988810ff211441ab90230caa4b445bc87070bca0a049c7860b0d5e0eac227432380262f745e38bdf002614142888525116222cc84a8847205211441ab865525a21c1c28d836108c2136ca0f84b503320ec45dc84070742043c1a48291088a0b643cf80c503221b3c13d82110ac903be021868b0026005c1b0850501de25bc1918c9d19f62c7c2d380b30a4e1a2445988b7116a210444087f910161f5c059878f0a3611841e9850318c610141a38291083e106c30587a90d9e0ac43b387630cb21c5c6c79146864714140098043002e03bc4b785110a4a22cc45b88b5117a210444087f90fae0c8c9f68505064602cc3c780130a3611841e985030626101420f860b0f521b3c37e86eb008e0b0c2d484d30d1a1d9c3b18b6513be16ac3878709050253840fe861f0ba247222d4c78919322ddc62f835705020d1c14882af043a374442b432396361a3458240ef802603bc191853b99fa2c7c05981b68647004c28285110a4a2274459902905a61a3467c40ef97be14142888525116640a4169868d17b5010e00b9461024a034c28788710086058439d88f10f4a19dc25b81af2b861ddc2d4844f142d010e00b801300861e3ca3080d1024a146c1b080ef0502068c85f818f8646253c20940ef802e034c06880132b860c64072814114121d4c1cc844e8087518406980d1024a146c1b08979052e14ec0c78475047601048c580430e9203bc1664871a8c2031409280130a0a14941eb88b1212a21c42038939074228c2438c5050a4a22dc3fc9461018a40642828bdd006621c24b7cbdf17b61a345e346138c261f224b2c2810cee57123b7c0e5028116e645a87d7116e23a496b85b90c161dba4aed3ed16f125668908b1c8b9b19dc2e641b1836209d24a9d5d30281253e10982728edf1dbc3d44625913a2f644b28bb88a771e3c1ad8297067e08448c581af035a14ec077818f08ea18d431241c38cc2070a4a0c6d90dc124ee28893890f5923ee2688a472a05238e38389448c4f189c0dc481d86b219b485e41b78a0a06da40bc9cd0b851eee2688d1c864b033c19246078f763a3a2c8c591082516862d0952c837b06f425a45cd8b9a1aca2c8c607067d15d61a1834517d1029e1c180a689eb142427a40158aea005217ec4fd05f9017602e859084c3256413047eb8f2e009a163c339058d166e1ab859a8e5f004c37844a38e5e128a1edc3db240916be10585ae8c070d5c53245918b221faa2cdc117154915be1b089e48a9f28942a742b985720bc22a7c0ef0f490ae64b78671057113ae1a0957286f71cec1bd43d780260f5a25dd04702810f5e2b78b1285a7326c9908bc6836f2274990862109d64a5a00bc54f002e06dc16983d7186630c430183530a220d1429286a5117a30bc4328f850ed22ff41998c0887af143c00983d70a4a141c5f489551a690f5e45888bd204e2194a5688cf17d50b4e0db854f002e0b4c61886030a1e149445e88650ed243f460442d3836e153c00b80130a1e166c28783510a362fa41a188cf07ae43bc42d873305e2139c84a865508c2136c97d8442836f153c00b8013036e12ec282850f0a4a22f443282d3068a2274aa88bb485a7312c5d9881d06a63e141a18c030d4a0ccc62341b78026005c2a782d30a0a143c29288b1117a425443281b7103a227440b481d97664fe460842d38026005c2a785050a1e0b4c2928345068622c445e909510ca06dc80b8bcc902f1da45d442d386a2141416946a589a649622a7c5f5002e004c2a786a50d724dd461746a58d4a25542e28ad68d4b4dd439b454f8a9e141400985f5002e143c29288bd10ca1a941a98f85102e163498a8ba6902f005c2fa80130a9e1a94282850f0a4a22f44328353284a004c00b86b917611a96282850f0a4a22cc4408bb515e2182605989b28a9f004c2fa801709770d44282850f1282149445e88651f0a233c5e2881706661a9200bc017181e153c30484bb182d18262a780130a1e005c2f5c5eb0adf2c7444e8ad48a9f22ec00b8c0f0a1e153c60b8cdd19b6149445888b3204e40a4a56934d19be207462b454f8a1e005c607854f0a4a22c481380130c1217ac2b7454f802e303c00986090a9e2074438c50f0a4a22744598bdb129e2ee240ec7910a36118428194a50b4b49c4881454f8a1e33e45ee84d30a4222dc3fc87e1163912ee2d28cde87870d6433687b508861c1c97d41b78a3652aca30865510e1005e2fa8017182e004c5e98cdf206a2c4a00bd3750a0a004c2fa8017183e308c57484d30f0639e40db88b111660494a309095110203141a6910509760e841e18a290a9d005e47180130f1e146c2308503002e0494a3085f701461d4c06a8413028201bc31492d308f61ea200bc50f0a0a) (q (ReplayFast.packedGroup 6 0xd845ed80b327da2ddc14081a32636182c3d486fd0dd6011c161937304e603140a183390b2a036c183859700f24e422d4c593116a1f5c459882b1162409c263864f0e22532496d878317560c9c18d87630d9e1ea430582288833164c4589027116a1f5c4598881098e4e142d483e10e2222a431e8655083216be5dc88af18c11066282889110922f745bc85ab01660a04aea86ac87c32f6c4578cf8879f029c00b86f1270a14142638523116640a44ac83cf26ea2c6a1e7c505098e148c459902912b222d43eb81b58e220cc2053c0170de24e1428281b5014e164c4589027255622cc84a83cf04f2325a1e7c0170de24e142638505036a029c1e78593116a202c45b87f91162425481388b307c2106428089670d5d140613785510b5d10662c988b311624254813850504f230721e7c50505ef2c6428f88b1116604be813909504f1029e00b86f1098e164c458902725560bdc05380b5025d029e17b830b052e40fca93835d2a5208d4910812102360e0c80885010286029a17bc0170de2164c4589027255622cc81488811ede131c28283cf193631341a481d50f3e182c367812f041609fc1b08a210d46106419f838527f60bda097c12f180d0f3e1ae83cf041609fc22bc29f10aa18e417582c3285d0f3e00b85050de20f3c2c988b5101622c481388b70ff222cc81490951ede1a2c3ab84c708ae2fec4cb8c21069207543cf84070222183c30d86d504561ce446585ef16b217042f282831f3e23947cb45ef80fe52bc09b80f901f603f408a81410fa202a42e5c0c901b5115e00b86f107c3131c09743cf9ede131c58e83cf15ea02d40978ae8879f141426392bd06922c140978ae9053e147c30593da853f09fc105835d14421a8c05b829f067e09c406983ce836b005c2c988b11166409c81483e1036a22b437892ab0a0a131c0198c970436326c4b88dfa836b0f8400b86f1036a164c4589027255622d43eb90951166131c9c285050bde1e9436785a908ae172c105835d0d020a740eb83bf0b5e1abe13c8b7488af131cab584568bdf0f8400b86f1036a164c4589027255622cc8148505270a1abc37288a925b6195418d8709192e17bc64d4709802e1bc426393850b5257045ba85ef16f11b966798c5f2ad233e2357c4570c7b53243848bfa88af235460f43e1802e1bc4263850507c202d4019821b0e0a37ea1f0c0170de2164c4589027255622d43eb84c7270a115c3d286cf07c2172e10d876319310f86367863d002e1bc41ae85cb041609fc1f088551d5e05ec37245cb8b2622d43eb84c72ad6193a22bc0170de206d49c285cb0e9e086c22b45cb802e1bc426385a90b2622c481386af04fe172c45486552b822de44488b5e8b97082c5bb95c12522195406285ca8d5f005c37886af18be53245fd46af802e1bc43578709a992224461046af802e1bc4327c4c7025e307a2d4c1bf00fe0c644af41b58a0a005c37884c7270a2c6c38881b5163215d632e893a836b2c6c38884c71636148c0da88b3116a02d481487d715ea219c58e833186621d8a249c35d06160a5ca939529046a4954087807f026603e437d92f687af045ca26433b8e464c02126c51f116a202c45b882700fe52bc50082ab049a07220bcc24504920ce4106817908560c02174c34702ca0ba411280a9065a254a194c34725b60c9c11442fb86161bd4a9384bd046a10ac92a42798f12101c32e906f25ba110c24983290ffd086e7268711193104be28288c080870d141a982fb1cb61f3c42e9027205209e48394017802e16a49b485a926ea010c19d864f025e0d4c1a78cae825f010c19d864f002615d41b58863112604bc4e98d34825f0cec02185a9267a004c2ba836b10c6224c43087f910ba40a4420885b204e005c3c4851120e61ecc383865507ae1b3c49a8cad16622fa463a829104060dc4157852709d204bc3f4821b01c1193e18f85a98d5e17d42d4432b865646922d4c64f0d5e010c19d80130e6e16a41e983988c9f1abc021833b0c9e004c6558be71a660d3c9fc83430f12144442d88632ae6409c449865520e61c1c1e98c730522211c0218cab002e0d841b8852709d21304428819903fe043c0a1933304f51abe35786b906751abe021833b0c9e004c6988cab17462f9a327c33b0086005c35c946101a603440628b2f12f61fea2d4c3530d4914ee283858c87330d0c1a08bbc86770e649ba8043002616a4021801707320cec64889f519be0d5c2888c0f19ba004c5e9852508a24b4445986550e0e40a489b86cf07ad13fe03f8a0e87af146c1b08461267a136c81684b508fe235c1d88109249a15941df878104224d4c188433b9626518409283d70e7603145b7807f0676283a1ccc04319b6134c00b801317a614ec66c8527116222cc8139029037233741b0851b073232449528cdf08a6336466d83d306263ef426c84ff198e16dc7df43998026010c66d84d30a4e22dc3fc801728c2031406880d3073114ee009804319b6134c00b864f192214ec2fa8cdf14364a9229dc04319b6005c009864f0a362f4c2698cdd181e0d2c29d8cdf13561c1c482852718ae22cc4bc8461294a042c81485f305aa1e7c04f801b0d9e0114242464f89a6518406280d101a6149c45b87f907332c4c07281410152030c06d83990102331a2d4ccdd17a60be466c453b99b61a3464843ab8756) (ReplayFast.packedGroup 6 0xf3a055c1170155003601994150d16141439784c70a1a148445a87d71162425417d8a2719f2308463081d9019e1954333866b001a4264383876310921b4c36d824d102d0bee397850d0a0a131c29088b1212a505417d83cfa8fa07621a6d1a50ca208f217dcc1f11222fea106c1170e3202aa0e2c1c50076005c48b84c70bea141448b850d04190b4e14b810b294a45041848664853f03e40848103026a043c020420d8a4622cc8148958838b00ec2828017053e0b4c3788b050a1a131c08b8523116222cc45b88b5108e2264440902911d2202c3eb82fb1632083458d85f5163a1854a39879b06360c74367810b0dbe2b1c09b82d9038a1a52106c11707ee1c64af386cf093e03e4277820c85f71414263850d0a4622c44238b05022e02d45749577080e0bec58d9225250a238c56342fb8a0a131c2868523116a1f5c40588b3110222c444c811707ee1c64af386cf093e03e4106c45904190bde1aa89f685a70a7c01d87910a0a005c48b850d098e148c45888b5108e202c5828af5022e04d428e80f902820b4c1aa8ae9009e4fec9b8910285a7045ca7f903c853f00cc01d8017122e2bd414f948116350a7e44885f5163900ee01d801704f31bc4109d025282508360a089a5090905269488965042612a2099c5050223143426388c681b70a5c1ae8681041a54a417d40c78ca24882053c34102ca23bc19682ac8077141400b86f1270a131c0538b1f0a4222cc45b882b11021fe401d8cf7018e036c152811117be02cc9f68619083a089c47d800e8223141437884c7270a2c7c29088b5101604cc37a8111193a0f5c5bd830f12f904ce3c78cf7116a1f5c3788cfb0f4a16e43678b7b07ee040464e40db802e1bc49c280a70076031c67b8505098e2c7c29088b5101622cc44080db029204cc5ef80b30c324c6a0a4cc9d022e363c09a90eb0de6334c07c860b09be050424380a90a8904ce28286f1098e4e1458f8521116a202c45b87f90266308c4b3850116f504ce28284c70a4222c484a88f481b7029c6318b1f0a0a005c37884c7270a148401d80c719ee22d43eb88b1212a33ec2dc87a521262dec367857107ee32741ae813317be193405983470c0217f49c080db018a0f3a099c8f5184609f44b440c799ee14142638b1f0a4222d440588b3205222c44238cfd115e51ccab4861517be0c6c18e8c630f361b3c0638cfb022232741eb8b7b025f05dc187946282230a5c185849325aa2dea063d2a90066327201dc505002e1bc42639385014e2c7c29088b50fae202c45b87f91162211c345803b018e2f7c9f68b7b02224c5467d812f049604cc64e81170e320fdca0c813705be21242ab807b07d504ce14b8309228104be0538b1f018e00ec088931510190446053803b02224dd467d4111814e031c5ef8c63068e2c7c28280170de2131c9c28521116e1fe49f688b3007622d43eb888101b62dec1408b1f016628bc98d860b0f521b3c3b187670e2a1c2c2d586fd0dd6187c16183bd114d036e28284c70a4222dc3fc8bdf27da02cc45988b50fae20ac5178c23040223ec114860b0f521b3c3b187670e2a1c2c30f40c79ede00ee28280170de2131c9c280a7163e148445a880b116640a467e88af17be031c06d803b0222327201dc11707ae2dec18785e50506511401d80790d9e04cc3cd80f90841044614b830b06ba124ca94952716f6040491287930e01036e3788b1f018e4e142638cfd115e2f7c2828521116a1f5c458884719f6042ca528033016a32743a78c23022e1c641aa92a907ee3cfc7e9828f0d9e05140ba82cc818f4e142638cfd115e2f7c2828521116a202c459902918c605241a487a10f3e182c36780c7041609fc351829f193a045c6c7813506c2334c07c833f09be50f2063c505098e4e1429088b320520d243d0860f01b61e7a04cc207018e026206dcc230a0a131c29088b70ff222c484a88b3145e287c488874d001a0d345bd866b19a60e9c2f2822b09be250c05480ad016205043e880f908ba0a4c08987c4814f029c4568111014f036c05380170de24e14169812f04f2005c37882f70b2602cc45988810a0a21d498d42798b2622c481390951166141413c8bd885ef141426382f6825f14142c98625116222cc0978cf4879f068c13d42d381b6029c00b86f1098e4e1428282d3079e164c45988b511021f5c1f080b308310f860da8bda879f131c2828b1b0e22147c45a83298f4a1f5ca9242d3898e0b4c2c986250b5e0f8445888b319ea2f74813882b0166186419442d397262b5206dc0a70a0a0f3c2c988b31102036c1699315006618244b7441994ee4c6a0bec297061205f4215914285a7036c088c0170de2029c2c988b1204e4aac459902900660b4a06dc0170de20f3c053938501b64dd42c988b1204e4aac45b87f9116640a426382d30b5e17ac1bb8111115e2572088c5931162409c84a8407022210621bbc30d0502068c55d855125220ddca2544198496164c4589027255622cc81482d30eae22d440588b70ff21a2c263850512ee2f741a481d50f3e183c30d86d504561ce4465841916a213c42e085e50502068c7ae441980fe52bc09b80fd01f604543e880ad0b9506de3c18c21036e2eaa06dc0170de20f3c0539385083216a42c988b1204e4aac45b87f91166220428285ef01b632622f7c593116a1f5c26381b481b7))) (q (ReplayFast.packedGroup 6 0x171a210d1b1060d011e9948046883f1c4495994c8883b05945b54419933e153a07ac0f901e902fe1a980be86bf0d7c86492550b421f0a0acca5b04e1055e0ab815910a10f863e087bf237616749e78751094a4e6a1e6c9ed10b624521d9c5d70c721ad214ec29d07650cd6150856e86533f747f983cd1d450a763e5859f206609d204cc1d701ca023e971801a80ab4a140478750800b0d34456800d002e009c263800520623372002c00d003a0a741a68017004e131c19481170a0e00ec4599029116a202c45e88650ed22c4c1eb8b6f000a336c1878137026a363c03c80f9198e03d42f483b9066a05dca2281f904fa55da002c4c70a0e00ec45a880b07ae22f4432876914061f5c4588899108e045c28682a50e32579c24f84a110920b7c09b84ef08ba01542c3807d294a03fc05488030d0e001404c819c8653131c194434d869a17d400e434d802e1bc4263850d053a0074006834d07c2313c63a8c570a0e0d143b943e18de2131c2868329022e0f841a0834f11e6440442d84e5113253fc24f43e18de2131c2868cdd181e2c4c1a4803b116222cc45a88992052202c3cf944d026e363c09a86cf16de01e466380f90bd2137c2438483072e11641dc849d0742114c7ed429d806600742fa801d29020d320dbc29d036d0d3600680170de20d34263850d0d7234c4812880e869b0d3462b43cf86be1f0ca348306874b289488192850cea1cfc1d4815f0dfd0de65129103250a0ea433a86350d990cd666c81b917a50cc61d283a710ed007600e800d002e34941098cde865340c46484043898e14441ab8723067613946fd401d803a010c1f08329098e40c4263800d19b226fc875432987c2010c00687a50d9e131c81884c719b61c443f741b58e2241ba021c00d002e010c2838d23098e40c46074043801a007400b8027007622c481392ab008632b482d8c908087003401d88bd10ca010c006803b1162409c26388b3205206d452688b5101606e482d8bd3182e00cc0068b13098e315c4488cdb08a614047fb8b6f09be51341bc94ae836b144466c8d2f06a624c2021c36f19b90076006801d0086141c69a93751a66337c00b8d2506de0cd4431401d836a4dd40da800d002e010c37884c7003a0ca445683310a62503c08b8c4e866331cc95e8caa865313942718c910436492a00ec1b5001a005c37884c706620f3c388801d0652249a1e7c03305a631ca1ccc8631126504a198c4c7001a336c388833112160cd644992c2836b005c00680430a0e348c26384e509c633740da8d31066a31d49e18cad06774aac08b833a866b005c0068d2305a7131c924958a836b14c4a078c75022e00cc6564043802e00340218d25007622f4432836f19bd010e021800d036a0cd498a83e1098e158c388872305a632aa19ac1b506a614440068f6f073223841f041b5802e1bc401d88b50fae4dd400680170de2131c0da8cda8087003400b83cf008604446924043879e003400b804308321bc426385630e460cd49e18cac88330d4c00683e1007622f4432958b218e31d21f0c0170de1010e1a985110086131c2b18711126234c2021cd23008634821e7c00d19be0f3c00680170de200ec4589027255600cc64843cf801a005c37883cf18ae00ec45890272556324401d88b1204e10645e98cdd098e0d240ea8611007622cc814879f1626280c4589027255622d440588b7104e0f84125837716de059403f944d0392073408a8587245a08aa1f0c03b1162409c1f04419849a0f86a568c16879f003462b800d002e1bc41a6ccdb1122337219bc4d30fa90c96108801a811f440c3389415250a0d943c886c10d921e3419f8217296a023a17dc3a3191d0a8e23685b4849b09fc1ae820b08ad031e1ae830b052e4bdc25e82c92a52549c46f8235018d07164678bcc836f02ec05b842b008104063c8873502021ebc33785a1213100ee28688dc801b00ec2fa800c826714741b287910416013c33d823d053a13ea006c00d0266005c013418da0da54220c1c3650fe246920b9c3511f0903c633c87bd22b254da006c03b0a0a005c0e2800d0de214342638521116222cc84a8881205217d4282840701e205cc05993210bfe107a0b9d47d096103c6a0a9103064a06da047c71d2349003600685f50075019e0548658801b005c01d81c50a0a1cbc263850d0a4222c484a8899116a202c006806708a65204126875706ca1e44881865501e20a949bd89070aa6060c37c8f51259e03148d2810f13363cec03892850e0e023c24f8fff01163aa422d807d02e503c633d8655009e082c397850d0a3a0d943c88017259e03148d28a1301e2049c19b82a300e21924365827126e209f40c6944e849b1414263850d0a4222cc8148881049a3074610840709ea55a405494a517f50936282824c80cf14741b28791282a0ee488185350a6e18e432a91670fea1c1c0ec8c07022e0f5c24f8b5908b20a0c033400d8a0a071439784c70a1a148445890950076003494291030b3a195400b82fb2bc61d449e786c9009d0bee0eb872f0a1a14741b2879100664b3c062834c801b5054282872f098e143429088b1212a003417d83cf18410beea0a868b0a0a1cbc263850d0a4222d43eb880b1162226442382fb183e301c08b83d707ee1c6416f88490942363c36b860c85f7141439784c70a1a093629088b1212a) (q (ReplayFast.packedGroup 6 0x6320fdc1170e32127a0d5c17f1b2506364c3848482db547444583de81eb0d540d540c7889a1762050c27900ea028406380f500260d948819285279e1674107874a81eb031c144851d06ca1e448819285279e1674302874b1a9203d41f08fa4818f05b406381fb031a00120fdc4c70a1a015428e8791056a2c7456a8b1b000a141c26288b1116622648148033294a042c89b8b050d9e57b438c811729bd06ae100850f019e454441e883b09ce064e44983de82db0154013801701b7486c28e8791294a036c85f80b90e0627a2063c0c702da131c01982852aee0c5c0c9416d80aa14741b28791004e1cbc0d5816d050a0c5c07a819384762c14a888ac681eb005c260810b28860bf485f40a184f201d407a80a103260c2498a84c704762c7456a81c31631064e1878309262a14741b280270e5e064c00b81ab05e225e43998289243655dc2a787550246050c0c5856b230a08542078683087610f4820845507da07ea07ac2790a3a0a2c03a8309262a03d40c98b0516ca033c26384fe85170c2c39a835e8327009c39781ab178e2c1443d92e1193503d603a827906120a2c98a84bd0946064c28684ed000a131c08b852328ea03d445a44a38a1a0c2414593150946064e0c982d12aee3d7a25ec279262a22ec01344a396a22dd41438b788613015445d9481004e122c1848b0519362d94263807f0a0e0bba245c3b90df214dc29a85b4861322ec9428707290255dc02a802722060c2432a94d109da131c2454309877219fca6a83090509122e5638117019e11a64b583de861314d429c80050182151210dc21b11a50c06261851e8447224c443822284f301d413c42ef819e243c1ef42c982863b0a13cc8ad04f20b2499e80270b8a2c7428384c710390b262e28b1d1636134c283881c84f309e42d48b1f056b131c11d42798b4e2c7c11dd10f042f033c9c041e9873a0e6c4f141d38ae64a12079cec3020a03cc2414055a62a01520d5c36528c21ca44d68747024a08ec1849080830319846aa412f8916200203ac12f00ea06ac0c086b917620d0c00281d30bea31220e9d01f2a9a310a0d5c12f00ea1ae45c78c46825f04bc03a86b90355071628d878f105242fc91889f283572bfc17785c50caa440c645412f915a04ba0c0d405000904be03a812f018e060441883510d49060641883511696141c2878005182644043678b232b762ce2097d4a5015203be06787fa81b7118408594a5288600b4af640c7a8ee0012050c6fb025d01d603a80c701424c5457240a1818e01d40508005262a50141a880ef06da216c8138a4d0bea2c0a063c075000a031c32390ea81af03e4a3a40c78356028403a9315174e09e41a188bb203e301203ac0a101b6141c06b8ba515ca0604568872f0b4200ec57388b300ea031a0c0c507256206e4234891d0666224c01d802681af035c0d580a101b6141c1a2906303022ed45d3879106ca147499e80270b422ea418595a68357269c05040db8142036c58089a718050546a3a80f59016411a06dd02528264cf437840d784261cba050c15101ea0d7405080d7168e2bf4576878f06160a5c37a80db0f522b743058343119e4f1cad840d7800a55349e18b008143054407a81c5000a1634a4080a11802171464340a1a9021e3c1ae82d10eae0c2c14b83330dea288c84986f1202212f416485c90512182c320862f0a1a131c0ff9213042e02840b181bf046a0c04864810f056a074c0e881ab01ae1e04760802310363eb49db86b7094607a429384590a5622c445988cb113220ac47c849f11de1c942e28bae8b1b054407a81c5278632120e2c0052a9a52042c681c5180516361998213004d063631f956281eb054407a818d168e4c5457e418d867611a45778b0d0b1a2d3c45d9285004e1c1c08b9413116222f4423886503191636021872f12aa2b8207ac15101ea16346428c010b8a17d4643458da62a0014660901710c6224c2d7920f1a2d03d607a80050b1a5534601458da62a30445218005262a16bc614858d189622eca0980268b1b010c39686f08677553400240f5800a03d419d88bd10ca405c4678c53280a2eda19dc00501ea504c37888bb2a9a07162e28c8c81eb071481284c70a1a4c5401d85af09ca163480b833b022e217c40585c707ae04d41dc80f509d9171e9078d1c8b1b483c65241c5a62a1bc439788bb0b1a22f443290170389163698a85af0b8a1cb468e4151974a0544a4093c3180a29b4283872f0b1a2e9a2dcc10f1b1d05460a888bb0f2e009c088c507022116d618783e282a345540a845af89a2149a2d4d33d004d1686286834f068a141c47040038a32136c8ef87330cfa0ec400145938db21d8c4808903113240a432b45738e8a1cfc0ad85448ae30a441a3885d0ae22104ae745718f0e216c42e8851205251fa2b1c6630cd21f22252c4a51e8e16ac913928d19d5154e7d485731cfd06267a881890f71153e8c9853520fd151621f843b073624fa223c44710b9148675083cb87960ca2282c1ed06310f167518d59078a3a5a27dc049073d116e22d93ef1a71007e436801f1e0604b472744f59caa332a20cc48d093204d21d2c0c50856469202ac3a52206106433a8054858b0b1424044f196c20a445b544c9a0a61ec2258c4c92559107e266841e894b3ddc9478f468927146c4b9445b8996133468744578992) (ReplayFast.packedGroup 6 0xefc1af90be820f0d8400381bb0672041c72482cc82ef2c1c0218b2680a72d9c0218b86802f034406984750475003e1528055001e005c0298005050209fc01983171d9e1224a0a874f053652941b0921b077e00d40bb84e102f905de140827f1d9e486c1df8361089a0e440bb917b029d00d605c921b050209fc99f815b0d3600d20bbc391089a0a0413f8ecf0066051c8f0951500be1a7c1fe405380a60012028c96500a209c413b867307021c0c1f140538066005c24482a500aa003ca0a874f06c2131c14d817709c200b414e829702860ea421e89650b32056c38185db00a505f62638fc882ef11342e6815b018e275a07fc3250375038e24b921c80ef19dc0d8405f86c2486cae682c71d9e0efc020894b04f5014e0bf91c080a30ce40d58594806b04fc99a95ab1e3a1c32007c005054a015400780d3294a0b242b5400f801e0012014c29b0045003e01a801709120a9402a8361001e440c942825d0cfa1d2a007c035002e143424482a500aa0d84297817704fa05f43a788ad294a042c14d800f029e3b0c27b856b034a00a4af08d67201212f416b8bc919460a1c652402986c2053c27b84e100ee0e441ee83af090a45ec381907f0b2a4182007c017098e005c2448035054a01540bb852f02fa0144a5281bf005212f47fb845508621f8c7f09515001e0ffc0f28f528053005c2448035054a01540bb852f02fa01440a3874f0536042ca5281bf082a13841de8391034e017c02983fd213a00a2029c1ed03ca117c167840d255d00a60be80510216092c15283fd00e642842bf802880a3078c0f58f1e80530ef40df83fd2a2a038c7548fc303c203fc014805100a63b7a07fcf17001e3c12014c02901fe200c402868710de06741c48f6480bf0a940df848909c20ef41c881a7021e529428684270a4e140c45888b5117a116444c880b0fae219424f836f0436327402f8cfa82ef51dc1464035800a0a9402a803502ee486c3f24177828600d61528055069a005c244848b294a042c01a87910a3a440c94291a50306013c33d867d297a1ba43a884b30dde063201ad4a5054a01541a6848b002e12241b0874f006a3b0c199829700ee15ac22990011e6e12647f64077834a021c03b4035802e12241528055069a122c3a7829b021652941b083a9006a1ba410590a902ee09c41218549059900d6152805506c2005c244834d09160ea48c5874f053600d42448333098e4bcc3f1839108be3cec1ff4035854a0d3400b848909c20ef41c8841500aa0d8424583a923161d3c14d810b066600d20d3c83f001e382a01ac1bf04960a947c98f871e1e003c01a8f4d071205fc43480230d0e069c9448f5e897b0ef4979448ba8de05f214bc489052d117e2ea85e100450d361a68143054a015406994a51d8615ac002434d854a01541b0834d021600cc1528055062e0b1c0dd8ef70c0d0cce84e833304e90d3600b8489054a01541b0810b00660c5c1d482c72872462c138834d04ed10f690d852f08560c5c7e442979ace138479c8fef093240220c1c339052e060a1d4c3390fe107a623085f3081a07a21afc40f11550d36a518380866709c483d90790b3e165200bc2a500aa1bc411c8016856b0e74240423986c225e490d83bf0a5e22aa0dec239059d04066da82ce801b105400640dba13606f203acbb5188a0a1c625405f83f6579c1fb845901f21b3c0c6850280ab015402f807517f60ccc378850d056a040460f926b116a1f5c40588b111320d7c06d4333983a0ad40808c1f09a6004c5d5862707a6308215ac00d182d040606d88bb0de2131c60e8527116a202c37884c70a1a17d46108287175651d408080f92a3e301a06dcc230752036c15a86f081b73074288801306662eac38282871842502c305931080ab0d3402f807517f6015461085070a1e00141b888b1116a226440587d7087a307c06d86f106bf134c28e879106be579c0fd83f701f2116436795ed028110f657488bb29021bc460384c709160f5c5ac434d80be01d45fd8c23069a308c1d4cc1f075222b461043a98a0e1a341afc033180d0d3698a933d004e0ad602193c3180d08562a08f348143003462b405f814201d415a805f042905b6412853280bf2bd400986f10a1a0d3426380c106be317c02f926b1162425462e816d0cc2139ca8e405fa8ea03e406084c706ca117c31f85f518c2274c06788b509fe202c5af95e7050631347a089b1140a040c19c865102f60e0c1d4805f0fd90d7e00986f1098e14342fa8c610a0e148c1af88b082db3174330816d29c626a21afc4c72206520432a9285189a033c383858a842f101485f4215814201d457a80a100ea0ad41af843d069a317c5dc828918ba134c313926b18c222c445b8047212a1fe425e850d019e198410a8217030a547430580a90442315420294f91e9112f603a80a118c20ad4251c1c50de110f61a685f518be457c63084d30a0e10f437884c5116622dc81487f90f42182c0678217030a02a48ff8c54887b17d4630850709a60d341b882ef116602048148c5507c3113426c878486bf0ad4050807517722bd445d910329021bc432a8c4d098e03d218ac3a310590ad6050807505690c2618a922719d507060e0928f0d750ad657a85c518c50a2e1dd9209213109e61d189b913021954277892f213108ee38695c8842b19844d4418d89fa))))) (q (q (q (ReplayFast.packedGroup 6 0xd243308371236a22c4459860b212a40a4af8879f080a1b3c22182df074601f207ac829139203d40bbc0d102b7034c3b74127856e19841c480a904f60e440a08405087103d605480b9074a037203ec3911621004e2fa8012809b1c1c1e74013802601f407a9285000a056c1a481270a3a141c3c88461217e103c1e184c109b212ac8d280d3009a1b3c3cf81931239056e1a481270a3a0d24002879108c243f485f83c9081e0dac1e188630982212a093c51d0a0e00143c88461217e2c6c20789d303d222cc45a902910161e7c36795bb11fa11fc66780f90982248a07ac07d00260d2428386f1007622c445988b7116a22f484a889920521fe4474880b10ca1e843cf860b0d9e0dbc00286f1098e147407a92850e0e0a7c378850d0f2251d40c68bdb0a0601c422c8ac109360e8c66740f5983e2c6c37884c70a1a1474002879104f2333c1c8838919e647fc560813f031901f600994ff1309004e0098cf9068201f494290fd0e0e330c1a788f30a1e216c4319095112617ec8778527021e139c260832a80fb33e41098d42809b11840f485de80271ae426980050f22013428c8013250a1c1c29388b510161f5c3b186cf08c242fc14f840f03d21212009c4d3009a308400290fd163a004c07a80cf0caa19849c08a0f213233d405480810e861cf4668815b23fd013626980050f22339c286851d00fa30849619285116222d4383889910161f5c14f876328ea1b3c0c6850308b2119423181fb093e126c64d810f07461d14093804119a202f41ca94f906660134ab3910280fb001458e851d19ce14342698791019e4b0c45888b7212a22643fc88e904f233441c8838919ea11340bb84ff00fa2de406f85e700f20ff4037828a878714643c890bf03d24b641e1848087930d4447343c381f21b3c2f64279819e09e21ddc00f05f22f021dacf9d1f4a136422a43af87ee579c0fd86cf01f225821aac8b105220d5408b87de87530e441c4c661056e09ec34880a9080a182ca9d850287031c1c055435f810250642db887908ad0d364c5934c8667056c226843a864b12241d183239cc6397c7a88e610ee20c4435083b5206642cc069906a8603131c3a0830080d3178c22685b30722137c3f183fb00d215ac87f881323c50bbe04084d105dd0c2e329929302810c06286830085bf57c49bc84df25b10b5e0678eea80fb033c7728ee3089a1382025c5370a6a009c16b8507000a131c31b804b180e0f7c06788b1212a26e4647846d1815012e263850d022e0c2c1aa83df08d222c445a80c9108e226440582df093e12841eb813708ba01f4025430b822e131c286903d2592213a16bc50d1842326c0678355098e045c16b430984fe41f207acc9b01ea2f7216bd03d109a213c3ec889f270d0b3e1dd928485931cc48d442c786a22a5214dc685183a439c61142979f0a410c9a6427b8a1e54720fdc4cd03f509a60df830884bb144c258423b8682573a063c637018d086e26083ca83db01545ff41eb8a2e0f0a0f2c5cf03f907860b28f48838731a41438c6a837724947d041b9868e0594ae741b18a1a2c745888507060106ae007915d12a22f0a0d3d0930c5e12a20c1cb4905f22d3a0bfcc6318be31542678c4c80bf017c668417d87ce440a0bbd4d51d7e03720a6c4fd2bd9014e56a80531639049e241848708ca0e74020410d8f2a103425641079e4a3e542478f88820b4aac80d88f2820333f467b81c317bd03fe67381b919c503ce6668f01191d01de5ec832317bd01c6679828719f1017e17c8ccc80a70be458c40518d4e424a01ac281129100a69f8881e802f109c21686aa801f003c00240158c2a4c6a007d477000a0a9402a921b03060a9402a800f02fe005400b86fb06c200a40a7810b09ee5294a0f8485086a10c43b8877907361aac14d82c2805305fc1528055001e0d8437d8015002e0c2c90d817d050200a4079812700e200d4915839b0216507c6868463058609ea01ac10b090d00a6007817f054a01541b086fb002a005c185921b050205f438e8771053600a4915839b08f23434161827b00e214f2014c2a500aa003c0bf8015002e1de4260830b243605f4140918f0b664a2c08786f1282a0f24a52817700a602a4361401780661bec1408029243605f41df80168053119408280f30356121200bc2810df60d8400b814f021613dc080401786c21bec90d82810e3a005c91581ab2a0a03cc00d8071265a09ea00bc3610502529408582c72946051c242803500be13f43508436802b003c00b830f054a01540bf86fb002a486c1df949d1d86119408280f30b6605342428779005a0e6c23593f50d6900560078017061e0c2c152805502fe1bec1b08107002a3b0c0a780ff021613dc03b94a5283e12143b88779073610c45928028802b003c15280550df6005c185830f06c2551c00a810b2976343200ac2a500aa003c37d817f002e0c2c187810702fa463c2d9829d06c2551c19c94150ef2042c686801524561ab41e482690aa6014a00bc2a500aa003c37d8017021a060c00b800f054a01540bf836128be014419c94a2802f0a9402a800f00661bec1b0810b24360b1c00b82cf2a8e48ac0d341aba45611e416741a78a521212029c05316f905fe002800f241e11540bf828d061e3f0a0c1c2c9077d05fe007920f24ad05f637d83610a36136c39680f3005a) (q (ReplayFast.packedGroup 6 0x1e94420880b0fae1b3c09a876305621f740878707051e273c5bd405d877e14bc0c54055861a15444e09364802701d4050811100ba0154ac588631126001400e80130b5e019c03489d31851019e02a958b10c6224c1a9851100aa0d0400986a500fa149202ec111014214440338075000a007400980551832308428d84610a0e0d2407a872f15d2307c5d5852509b601a445888b3116a4e940328c15204e40a4405870501b6134404087b10f3e1e8473681370dba184402e40a1800a004c6118111171e312a033c05502020b4c26381010222028402a92bd00ea001400e801315d21eac6108c070a4e141c07a81d506ba22cc45b8c1f0c1640a443e80690f3e305436783a3105a0e140334133826624ec38f89cd03bd04ce2b18a7c80cf02042638527116a202c45b87f9000a0074180813901f212140b784f700cd044619d8074814304042638075000a007400980550c7e51d406080f9014204cc8ff818106820d4c08885431851060603a8005003a18fc06084c7014247fc099947501f2004c60a852701023d6445a40a19ede01d603a8181000a1a1400e80130e5e1bc4144851b08c206c41da8de91f5e3e7426084d3217e028422a95e1081e416cadd80e51f02311c3b583b080eb004c002850f030230e400e872f00ea0a240d841818202131c00286850026015429388b1117a409c432958b01420a6c454900508aa137c60f413380262ba40888aee8203131c00280132062308a050c65d1839004e00985c5000a0074009835900aa19b41c6892b125a224c432958b06e2149c9358507098e2c6c58e84930de1004e0c0805500260d24283810102661bc45f18507000a00744e982ef1166028466941338202060402a80130a0e001400e850d1122131c1638cfb00d20bbc669410180aa004c1a485070f2e0014099872f17c60402099c181002601541a485070f2e001400e850d007604cc4588a1f19ee040484a949f236a0304a714181802601540c08005003a2c7c2878351052e0b1c5a684d100d22c9a0c0c0130a0e1e5c02a812702e6218c449803b000a060c3978ae2824f001458f4013824e064c002801d00aa06040c68cfd06a20d040b9850f10c61a944498d5700d2004a0c6c005003a1bc402a927b02ba346c29388b7117a1fe44328173143e06146694181824e00140c980550302063467e418180aa0634002801d24f618ec2638a1f19f64b0c45b87f92702061405491ff19a5049e002801d024e1bc439782890d0a06c40c08fae8363146c3c790bf212610947ce4127832600142638127206233f2093c055031a131c3c7850d000a007467b8a1f0cc2149c9c089a9044622c445b80a90c1623b484a87f92be213e40934193800a007402a8b4f163e0d441a08193122e124c3528b4c832701540c6c39902e504ce1a889fe81eb141c2888336814340a41f0407d8a0e311a009c0050a4a149c28387ba800b004c002941500a9012e2d69064800b003c050801301ea00145c78c84800b01f4002851d031a012c3788003a3be19ec3c890bf081e000a025c13301ea004c050800500fa504c45e886522be5424286818d03260a1c0258bb68327028400980f50266457c002807d282622f44329509031a012c629418d826603d400980a10d720eec644413380fa013c00280c10a3a082c1b18791250a440c11e86c907de099431940f5800a028410984a28143004c62e80f518c201f405082f9177251d4027851d06c64a143e0933b03ae04ca07ac01318ba01f4050801315ea03d40e28c5881eb004c1f98c5f24d622d43eb880b116e21f43fc88b11132134c28783f318be03d4626835f075e0e4462a40a18026028203ec01300a9017e1b2851d0f221ccc17890bf09b610348d9859f22cd012e0be87352206486432a83ef073607a43058ed88027004c28e804b0f2200141b788631126504c37887331319012e02588bb0025012e00985f50a3a1bc402f800500964d7458c8cf50a0e0d244e988b3116e40a443e87a10c1607a41c28391062a3332025c0130bea1bc4002851d00fa440c1dc87f500d24a1432a870700962ba45828355036101f600985f50de2143402f8005163233d460e85070692274c26388b11166425444c902904f21e7c3d08ccd0d9e182c1c89441027e0b7a02fc6f10a1a004c152868b000a01f40be818d0326017c1a4828713a646d445b860b10fa07a41c28391062a2f420f4c17d05be04fc242944109fa115421b405f802617d4378868b054a001403e817d031a064c5ee84c70a4e22dc43e81e9070a0e4418a805e83d3004c2fa86f1000a01f40be818d098e149c45b87f903d223a434582df0c16196a0f4c0130152540c668813f2881064e1b2851d0f2251d4105804f03ae040c1df89c9047a4fec40c90990c164fd432a847f098226a20c6c07d0bea1bc428680050d162c74029834928ea075c8da8103077e182c4e4881880fb17d4378850d000a1a2c28e879100fa014c0c682870a0e274c5d582ef116222dc5e890950ff223a41d4407d802617d4378850d000a1a2c28e9475018203e403e818d0a0e0d2429291b5116622d43059029101657c43cf840d0d9e0b7c1cd847908460dcc84c86830b3e131c7fa84191fd1063628687911842131c06786610a4e283c11188b1116e020447690950ff20ea4668407d8d16143458e8ae90a0e) (ReplayFast.packedGroup 6 0xbec4ef808100f90156002801d0196024c02a8b6d12b602041d1807d82660f5202ac07f00a901ee2448bd1178e0e8c04083770196024c5a894af05560c9414e8e6080ef14442838523116a202c45b87f90c16004c3cb836100e2333c0408075004e146c0c280c50b72053a03ac48909c20e8c75591dd1fdd01c6002801d089a0e448ff8ac122f6388c09f814c80c3014c006803b01ea001400e806109a22c6c0348b1080c300341a485070076144429188b320521e7c36781d50c16004c002801d00a6102c07a8797001e2c6c56a806900c20a04038802709b640b4230847f229e04fc0dd4071a57a0ddc582406196222b5456380cb0126020c02ac1651ccd014e0068349007603d428387970a22001400e80530982131c268872f004e01c42308525116222cc8139029274a1e7c28580f280a7014c002800d0f2e0d2401d80f50a0e1444007801d0026148c0ea88b3116a182c814880b0f3e1b3c030807100aa01d426d95bb25e5015601d8511001a1e5c07a80530026001400e800f0692075430585070a4622d440588b320521e7c367806100e222c48138789257a01dc02a95f105be1014206840f07360e7421182350856388479b80e3200101de0028077050e325a02ac005003a02e405e80a90a22141c29188b1204e004c2158055050e1a245ba81a311e2174c2a892fd0af501562888523116e1fe4002801d00262f642ba870700aa096a038c07117b5018610580c128ea091c12280f904fa52bc76a82df16ed014e006879700c2131c397805280eb03fc5ea4061801a0d2401d81d50a0e144429188b320521e7c367860b01ea2c6c0078005003a004c58c861715aa082c0608245048e09f403a400d800a0074030807d001a01a40168cd109a201ec6738527116a202c58e851b217e10342dc822e80f701f40308005003a00340348cd109a2004c2058bdd0076003c24492bd163a326c040837700f62de2006c013000a0074030840b00fa2f74513803b19f2134c58e8527116222d4813880b254a326c0068ce728c2146c069829f023e02862b58140801b134c29388b50fae202c459882b1162409c1a3868b001a1c44ab588a925b61d9436986db0cc619a419385630e72233446c862301420aac11240a1945a52bc2e1407d800a0074aa6806180761444030807d19ea326c02182910de2118432e8f0108a224a4495851b09ce1f6444984430a4e0e84260860280fb001400e800f0f1e01f437884610926146c281831313b2424a03ec03b098e4af4293887b1162197481389a91152182c8758c9880c301843788067800a007403e801280c3019c01d8511000a007400984c700c2289c67a8527116222dc45a9027212a1fe4474880b036a33e432e906f0e0e1c7c38d805516f201fca57944d122218c407e80fb022a126404b89a90d26110c393855508121f3202ac82900a90186263803b000a007400988292462149c45a880b00521bcc875860b0c5e08d490c8055004606bc03094af289a03e408785dd12ae0c0a030c9bb16e900a626385271162409c0098005003a003c41780470912144412581a7035e00a438390d70b2e168c3d68061037e0c640b3406181423d4c25e8f6920063fbc2ad80610cba0faa050d0930f4a1e3c23d8141086610b450c814b255d00a60d381af105e011c1ad824b00520c64146830305fe050c17a4029834e15fc84982d1037e02847a984bd1fee3da4217819b00523f82050c1bf21261e940d388290912138423d8477077a17540a080b9086610ac79b90011ece3f7c7fc871123e5019e01d80670142001400e8b1d160a245c2498b1b0f4a134c36789ee8143019c002801d0026245c03ed46101a6034441480e5023e0efa033c03b257a2c142638005003a003c0098b1d105e2b5402388292462019c875862f046a0154563828d03c2255c976406796322c74263803b16361e9438886cf0ec61db4480403b8076019c1a48507000a0074009807d0fd6274c45988b52052202c9a6879f19f61b3c28d8069205a334c268829e80fb001403e8c9d00ce00ec58f8507003a224408b8cfb060201a4669407d800a019c03e87eb08c2274c4599029269a0aec67d407d800a004c007806700762c7c00e840b17be1224263889119f601a4669808106ee2dec03dc0cb01260e8c0b283231cb900ee033800519ee01ec64e807d0a0e001400e850d098e00ec08b8a39116a05445ef407b800a019c67b8349069a33ec03d807d8e5e0be45ef407b800a33dc283800f003a004c28684c7147246d45ef860b041603040eb82470a02490c03aced505bd019e0028067003a553467e4067824e001400e801319fa20bc5ef834700ce01d43788493000a3274148800f003a33ec189926b0f4a424c7e188b30d9e10cc42095e5056101d60028c9d003a143426381170a4e22c445a889910161f5c6c7813519a603e41c883af19f6137c2ee4067800a007403a86f1092601d4378800528c2031400e8013105e2f7c67d85a700ce4c3c9c04075800a0074009882f17be131c29388b31056210403a8829246243ac305862f05d208d402a8b7a80eb00142638527116a1f5c459882b003a004c4178bdf068e28bc67d80670f4a424c07c80fb0d9e182c0d381410ec604642bf80a90e1608a43188227040a01ec0b44067868e001467b801306b6134c93588b3116a))) (q (ReplayFast.packedGroup 6 0x64a20cd27924d9103e0b481810db2070a204c51b126510163c48787036102561a1809506d50f3615d815b062a0f3410d43ff80ba0a5a1fdc3510402111c46743d197360a1a1e3c0830b7607321e2c3c51ab20f441e38fea801b003401143f38a2e0c761a9935685970cb418e82cb04a90fbe2b187b48383145438884cd0b25059e0e0922702cd0fae131816505150f9e9fd833e87c7091c1b492ed03d90f860da818d25ce06c21efc37305364af40d343d593a207121e7c22513a2091a1e5c34d03d2185419543c990be202c25d43c3818218fc8ff840b03aa033ca0282d328ea03e4a4081bb0cda0c7c15d80810fd60f0c4dc8f59111d08b691a822c800b001422d43c3800a13d21ddc00509e10ed60028588875f00145084021800a00821d4c0052a610e9600294cc873300144224395800a32c21c6c00513050e260028a96870700144a34373800a2c221b8c00515d50da60028bac86c7001461f435f800a268a1aac005153d0d360028b3e868f00146a7433b800a34aa19bc005162d0cce0028d28865f0014529432b800a2caa194c00509ad0c960028c0c86470014628431b800a32a218ac00519410c060028c9485ff001465c42fb800a32ea17cc00519790bd60028d0285e3001467042ef800a34ea169c00519dd0b1e0028cd68577001466542b7800a33b215ac00513890aae0028bbe853f0014637429b800a2bea14bc00518b50a2e0028c7c8513001463f4287800a320213ec00515b509ee0028bca84f300145fa4277800a2f92132c00517ad098e0028bf284b700145b04247800a2d6a120c00516a508de0028b6a846300145b94229800a2e5a113c005173108960028b8884470014564421b800a2dfa109c005172908160028b4083d300145a141e1800a30b20efc005186907560028c1a838b001461e41c3800a34420ddc00519e106d60028d2c836300146a941ab800a35420d3c0051689064e0028c40831b00145fb418b800a344a0c1c00519fd06060028d0e82ff00145904169800a319a0adc005184905460028be0829b18e4aff41358e86436a099c2c30b2a09da093c7930f2a008a08fd4150bed04660028d2b1aa6248461f4115a5ba201c4964111800a2f5c6778cd72696306a080d0cf013e030a07fc00517ae575c67740f5800a2f846338d1100e23282079c58127c903b6290821b1d7a0ca2073c00517ae08c462d40e3800a1f6a05ec3830b5a0902033c00500ce2d0a048c00518fe32ec5cb8341079901f600281ed187a30b46068c3f0a120cba03dc0050fcd01de00280ec80eb0d3c038c34906d22a24274857080cf26d45844061800a1b1202ec00501cd010e0028ca926962f2a01dc283112d0076002801c8053001472c401d883a2f2a009c20112e9003eab589011206409c420931d0f6100360489218800b00340078005003a004c014840b00c200ec033804309a6134402e806918d614ec5dd405da0b63222021d031007700a4006800f000a007401d84d309a2317c0348c5480770174002801d002600a4205805306c2003400780430de22ee429388b3116e40a43fc803b18c2141c89b86cf2b7631540c280c528b25184091856502fd010e03b806100860174002801d002600a4205800d001e2ee4630915f189a274c0ea88b70ff201c4034837718aa2d7c065809301021572038c00f001a004c002801d0052102c5dc807718c2141c02e89d3116640a489b86cf00c2457c0ea860b00e23154040807480ef001400e8029001a003c01dc7970075019e002801d2a9a00a2030c005003a00a4006800f18c655345c78c8c8053004c002801d00a60034007802900ee14441a980610982131c26984d10e5e1bc428d807b12e606ac03381c280f72f048608c8280ef004c002801d00a6003400780610982131c26886f118da146c033d4430fc6236c084804080c340c4014c00d001e001400e80610a2200a426384d309a21cbc3788c5d1772317c62a82872b761bcc630402980c21444006800f000a0074014872f0de231745dc82870a4e318445880670926409c62692a518bd00a603080430a2200340078c5d189a149c45b88e900ee2ee41438c61005243ac32e909680ef0184007800d18ba149c45890270026001400e8053105e0304a3a81d718c2040c215804125ba13e418d88152be10186006800f000a318a02ec00d001e2bd201dd54d18c10036006803b0a22562c42d902726061c1c43188930026001400e80532826149c37884c108c2146c8b883b10316039415a405586c210ac0d7906b04c60c1a029c0d10a5d00ee029800d00aa11841a090310982134c1b7885d10c62104449805d274a274c002801d0f763314148803a80bb00144e98d5680ab014c002801d00261e3c41483610a3642fc2079093115610b40ad40538de2084c006403ba88608dcadd400d800a0074009800d0f2e141c1a4803b0982131c013846113a622cc814879f0d9e11fc241839d0206146c02e8040807701840098005003a014c0068349007603d428387970a22148c0ea88b320521e7c367807700d200b402a802709b61184816851b08fe0424081813f217e01941df84230ac101560308053007600340098005003a102c07a834903aa141c2888523116640a43cf86cf00ee01a436a86dd116a202c45b887d0d16003c95e807b0c2201540df8377191e) (q (ReplayFast.packedGroup 6 0x278206ec05d02fd035e06e900d01ae405206ec0dd0eb21d7c80440dda01e1d6c80140d78eba401a05cc965026502d6089829301f611743e2407d816a07541d283250db21d5c1a48797054a54244da807d10ba13a442085710406035c1b440b5817243f405a40b9816a1b640ef84cd017224344cc40b9a8a6075205ac19306920754ac5853110b621740ef90952052146c230886709ce138ca2b831d064a1c1ca308125018a12fc1d0844480474ad401140a5869e0cda00ac509002a21644a64091868a0d2c132408f8f2e017419b8373068a0d3c1b3885b10ba409c4239029011e02440d392ab004e561c1b880b5047209f4990832a812322ec1b2851d26ba0ee4164802706e214dc37c9285022e1c1c4a285b50445023e02e8337068a0dcc1a7836710be1f5c42e90291056216c44c88470f2e081402594a5021602a4047827d26420cac90d80b9014a118404880270c164aa419686d0814b14743c895ed0a061b3c38186ef081a0fdc01180270e86276a048c4fd08c22b04013817f022e1c6412e408f80ba0cdc1b9834f021652941a2804b018202d419583712aee142454492ef0d9e182ca3c8223062e06f4a884061858e0d0414f401d803a0c8a02dc18b03020aeca2b8314804b08ec82b88f280270ecc16184a6800f0094003801280970cdc0d383af07e5004e19b87a50d9e17d41b9834f00264dd41d740138bea069c28b804b26060814496931510ca004a025d303267224b42668865122e0f4c009cf850535001e012834d000e3dbc00940199dc2050c7904013869a00641ff9375054a011c18085f504ca0c4c00981d500b60a04025405b81ce08c476b807f01a6570c72f4013860206ec15b87130025006600c85f507524dd4030805a80db098c80c833280c33e1443087f910ba21043d286cf040603e40a080a901b9016e1d48f8510c21fe402e80e3069a09ec17c82ff0d7e0e540c283152032057418d40198bea4dd400c404b8522017402385f503764af428b86f100c2034c02582b702c255342f2867709e5012e1ab87570e260c4c3d884950095001e012834d1ede001a00cc05d052e0c8c1459197050d001e012800726ea0d34028805d0bea0c4c00c80290e9e3f0200cc34d0f4a1e3c28d801900b64abc3c5814080b7050428d834d00a21e94173805b05c201b4ad6408d86660f540d5406d8f1e0574080405b8f1e56b417e90ce8033146c02e831300a21e94062813f0032130402d80651ca1016e15e85f50f1e11f49be94e500b500663d282bd00ba0c4c2fa878f00321c1c02dc51b08c211ec1d88503097203940a28057814a0cfa00cc6eb08f63f1c83b94e50b463f142208fb88013033c0ea40078bea001c02e800926ea00a2004d3750e9e0c4c7bf4007818a001c004836128b2048caa395c303fe0174023805d0622374c6e88f471ce2039c03f83a901c60d9c1dd911e801301740238311019e0f8a003c34d018a018428d805d008e002402b80070ba201b418989570bca006202bc05d008e0d3402b80110f1e424caa68629082642fa02bc48926ea06fc1a6831300963d1c0368f21213642ac04681c700ae3dc42bf83bd045a3dda004c047037e12241a681450246047400493750626012c7a3806d213642ac04681c71ee215fc1de8f7700b608b2004c0470f1e00242e8806d062605843d2853f083101b60f2804a80c3146c3c7836112ca516408e805d02c2011c1898061115617440fe85690266151c23385032a9a104a030c78f042227aa025c1f303ea17441c34025869a0bec1c482d3069e07a4030828906820a4421982ef012206c4202843704960d8415180c5019a0324a2c810f02460474025827901d24fe42fd822910b621743908281108e0b640c8819d04e2208c0ff82110fd222ac09d80250e4d012e13f820b011e16b4aa3804b04e201b434c81d11d810a8e16981e900c20a241a081b10a2e10ec1a782a304f203a49fc822910b6218414085e5204e1fe40c281c309ba4e841d5844d01ba02cc19d42a386c207a4169827f1dba08a49f5840b087219542f285bd0d660fe431682a3089d10ee0d882d3112a0d1a21cc2d30362145c03084eb051110de0d882d32b0e0d8a048c2d303d2018445d831322064a14a0a86550ce21c1c1b195770a96033c04885f10dda09e2219d2bd036223dc94240eb855a03ac098434d80ee0d32218d2bd0601023e13f90a28113021c04480e50856023a20dc4070835108681a81ba883b08548df435b8a124c84433826286170aac990829e84d30d2488687a10db21424199418986b61082074c36f10c21fe49f6833b00ba0a240b2821900fe06fc81180df0152025c05780c5019e03340c480e9104e258a074c07f037e0a240e681c90b56161c0c880e9062209a4146844d06161072074c36307120b4403b842f28c20684226931f0de2207c0e181b10a2a1af41d184cb052603ec089845d093a03a4450442f85a60174144834100ee10dc140843106de10cc2178861018a1fe40c281c30bce1aca21bc07700ba0b4c1268279051208a40b2807f06320dbc4308827039a07242d584358322059a219d3730863195433c8b9b03610cd61b0826f066a0baa217d5c126e609e406288210ff6020405981c3089a0cea216c77b20761dfa017cf75005e3c1a20ec1bf0f8d0d6620e81d506b206ea20ec35306a2) (ReplayFast.packedGroup 6 0x7a40478002805708e43784017866e14b400a81e9066e1da41b94015915a000e00b8103002a069c28b800303ae0cdc14d83412ae6195432e866d069a0dc4105827f0add005e19b8015034e0d4c025800305360d041b5885b204e00ac0f480f7002d00ae19b829b068200540d3835300060dac42e90290a2e55cca3a832b00961424ab49571069a1b3c816891707be09343368370802b012c001833705364dd428e81e9002a0dc40b9885b10ba211c814802b28ea0cacab4834d05721fd448b928507020dca015c3370536000c1b2851d002a0dc40b9885f10162174814884110b6012c9ba81e90f2201041959569069a0ae43fa83b9122e14e4015404186e20d949ba81e900be245c94287910e561cd4015c0f9108e0cdc1a8878704320a6c1a0838306e64a1c1488203022e0cfc17b82ad0dba0b6409881ff01d6065c01592a3027a204200ac0030a3a012c9ba81e90f22075c19b829b0682013c078817d069a013484c8015020604fc1df8041021e019c4e4837327f62064a84850308520f24260847e80cf19541a681e911fe0caa00ad47502820cac0548014809b013c28e87910e561cd49fd92870a0651d42d281408097000c0eb807103d2019c284832b28ea040c025879106ca1474026837104160efc2b6404d8006081403881e9009614741b2879100ce1424195947501f20cdc14d86d903ae0d041a8817310b6217441a884104060ac41b9832d051e43f419f89170ca213340268ab28097000c03881e900ce1424195947502060cdc271820503ae0a6c1a081a700961afcab986f10a360494336804106e1019e102807103d20a6c36c83372ae2247c43280032b161a3c0338173034e03e41b8851d028206dc0274071840a0cdc14d834100e20dcc2fa81a70f4a0ebc28b86cf011501c61028071069a0cdc0398917010617d40d3408386a61e94367805480e70cdc14d834121fa407c0d340719ede000a02ac5150e22133499c401793e20d32001c33705360d0400181a706a60dac42e9029108220ac00b89170a2a0c7438395730caa1afc10283df00e209f402a807306564c840f490eb0c16050c1748259044501ce08d812100a615ac3b74055866e0a6c1a08003034e005c48b8515063a1c1c35f820507be0d4c038827d11e2088c08a8165069a4dd40f480950656032c034805b0126020c7334017866e000c0d3835300e209f414d8341002e1e5c3c784610a2e146cab9831d0a0619543838115000e0494a3084bf095e034c06883b7060a20a402a401783d20cdc00181a706a601c413e829b0682118400b80950656048c08e812500a6006c02580e5073a136c240401788c207a419b8003034e0d4c038827d05360d041b5809510b60cac81389f10a2e2e6c1a693030caa1c1c1b0851b28b2014c25784bf01a6039420490b5002e0502001c0f501f60d3405382230a3a01c413e83370536040436786d9040a0dbc190885b09ce138c2728509212a226419580530006245c082805b0bd2137ca2083910fc6042409f80e505be0104043807329e9041626583a31279040630b833728aa446a07dd41500e1029e0389415037e01c413e829b051a03ec05381e881f706fc130804706324bb2053c29b04fa0d3419b83412206195447f832b264e0a6c9ac82050c2e059419b882b108223bc8f580a7064e1b3c07c94252882218402d8827078d01c613e833705360dc4467885b204e52b40d38071037e059414284a5063252041884071866e233c42d9027295a069c07d834d066e0a6c1a885f503d2040437882b921fa08141b986d900e104062fa81e905360cdc1fd86110c3a1474467885f0fae216c423883506a20e0c02c82050fea4a1447b837280b3080436c84cd041a1d9c3b185830e0e1c2c2999099104a1954128915100b2475a07dc3370536233c42d9027295a069c22480f58bea07a206ec3310e4e112c33587cc81170d5c264400f899a1c4428a800e80b70aec089818b06a60ed41a08f8510b6409c04581810a62037417a851b00b652b428b812528c2056c3d884b7076e1c1c9ca408b876a05fc02e811303160d4c7c2885b204e0d040458315020a0bd428d901f295a145c5cd834d000e056c3d8865509b611849ba83610e0e0ec425a90330612054407a930d0d9e060c029856481170ed4089818b06a63e1442d902701f6044c0c583b502fe01741a98f8502024dd40e18861104e0ddc126821b0126054403f930d02ca07340c181c90b56032c0c8808a82030ed4089818b06820402089c1330302044c18a83b511764a1447b86f082670ed40898315069e05fc02e83412a12216c42f88470fae04cca7f829125520bd428c81350eae40f408791a501a603441db80e504d613043b186cf12da103a099c3b502260c54148834f02fe01741a0950910b6211c95482f501ba0d94016851908c2140c42f87d7101620d43ab815b2aee002c06781330e0e1cf43a1903d079a043c8d285f70c8a1e9c2608765156616ac367840f03f226bc023413388c2146484c83750caa043c091915123ea054425a8579098212ea089d48103020374942874709c200147e44101a03e0d3207dd4ad02b503763ab817f01ba05a418c8313068203ec0c580770a62562c17a885b204e0d740928517173652b418e865502b61c1c0d18281237903ee06e85f50eae0c4c20790fd000a)))) (q (q (ReplayFast.packedGroup 6 0x222436782a7108e1ff4419901901c225fc26f80c500f207fc193877b03ee4a44383819105b60c02021c44d000600bc02193750d16001c13c837729020462021c02f26ea4574001844d0eae179c0df868b0f0e010c1f083531cb6216c42e8841110240a4185804500420c347e58df91f0203ec0ab86a10d4e23347e78fcd0b0215542fc87c90daa0a5454482af0fd2142410e8276808b1134017835326ea179c05f802709ba0114367877b0e0e0fca022ca8900ea142413b404380065054a4088bb250a010c3788707202e23ac42e90290615008618d87b704f5006e02381f722d600aa005c00b000602341ac86f10042015402281bb032602cc077400b86ba011ca3081250a36002c2fb942d00361184025402f802a0a0c2f3802f04160d847c081cf02ee09c2017c06b016e02ec141844d0bce04fc01787910a3a0d94942806f028610ac176823d01e6027c119839308c605d2037c06b016e0a0c8d280d5010e4bc2017c06b027e02dc05d8283020a01bc215817f061a0fd4017406f820a1d5c226800300de1134035813f016e0a0c10c85e7037e1a2c7d48de91e1e3e0407d80fd119a42dc45c8f4d27e608cc0f386ad25e243940a2814707ce140a082c283071601ac09f80b701760a0c215808925e103ce0a89102817b05a40ea406f82be07b2035c44d01e60a0c2f38fa90006040c084806b003602f40c18de91cfe3c6c0a1814b01463cac237812d1f4901ae76381bf0006021c73f8f1b00d601bc7958f93025a3e941f48f8702460412079c5e702fa0fb41fa8185050606fc3458fa91e1e3e947d780f31f0d061614186990492060e0f38f8083030d849f5820b05060cd4510416982d20b1a0bfc30d09be20da0bec283000605f40628f1a82fb0a0c3638ee882f3043c1c9801882ef09bc01dc20b06c20efc9f582a100760bac4fe41058ab200c408241758506072c4b2899282db090411287b7045105a64e881ba82c3090411492e704490576871815c82bf0a7c4e8828682bb1b641a495e5056503b6122820f061a08d4076415b870a02a420d41518d3a1a6494286752aee0ee445d817b0be2458c0fb83ed0af905360478e988293024c742413d83560a1c36c81b0827701f40e24135807200f4a7941339d82000a091c5590b0a21ac46692690215009613b812302660c6c00a834f068a1e1c3ab829f0db20a441b589b5004a216c42e84e309d2058c42388512052226c0ff8269036a182c001824300ee0a0c942827f044a1c1c44681e08267048c13b800305a20d14197812b03c20d4448a885b10c2217c8138835212a1fe440587d7295a033c09981b5044a263c87e829f0de2309c82286d9099a144c27387630ece1c1c38a870b0aaa426432a825304aa112c8c3820902d904cea5680cf036a43f437884cd00fe52bc98780d88257093403b412384ee000c03b833b002a0a7c345800706f206d41a98f8510b6409c08ed4ad049a078208ac325295a0be2089c3bd0b7d042e1de85c2820b0ef48ec4101877a0ca207dc3bd0a55016e26a805a81ef132c02d40f58782016a05cc2810171004e13f801281e30a0c0a640ed86ba05e2075c2810291034e051818e818701dc00140a78582123c2468f28814b3c8c16084911f21027e2c885028103020402d409d9372016a04cc427217d010e0218324812b03b4201805a811f0e8c02d408ba95a0a1a041c18500b501ce7418f2d02523c42038c3610286551a033c3eb0425017e2708e86809f10041e2805a809b0a5c1788431037500a60148266808340bc163402ba82a1e5c345800726ea0054aa6814100560134028828106320104a3080d301a20392020c0030de2008402280b31d9100ae00a937500560144140803586323f0a015c6350f2e1a2c003835d26ea00543c78003008200d42a6802b067e29cc1088ec10ba210aa020c143008101363cb868b000e01340928040809b050400a8047282a4dd43cb868b000e1bc40228f790632042408183bf029101161558263031a14c4132404182ee00d63cb868b000e4dd400a802b03120df413a402b800606b40d195c306322322006c7970d16001c0158041009a003405b8098801b55340158041009a01143cb868b000e0d742fa801500061d4c061901d28b2027409f86f10f4a1e3c19f828f0f2e1a2c003885526ea00842bb8477073e017c01a82bf001a019c0178051009d00360d782c302be1044006405f8f2e1a2c00393750f1e46fc8a283f1005e0144027805f099a509c0048eec809f06ac2668fbc806b011c3cb868b000e4dd41818319006a013c0288067032606ac26680cf1de9019e02f84cd0e22509c0048efa80bf098c49081c4809f4ebc160899d099a04ac0d58263038a0adc6d3819e809b01143cb868b000e1e3c215809f0f4a051c867404b8a06028c0a7402baa9a00ac020c14108fa1e92015cf6f05a9005e1fe85b100b5005602e8003800600cc00b8015122d005e01588bb002d005600b94ff000600ac37d810b294a0dcc08b80a5002e00540f48337068a0dac1b2885b108e0b74147945f059a0c3c3258175297500ae00a81e9000600ac047804080570cdc1b9834f002a07a41a2800306d62174814885b11325294054820504ae138c2728509065651dc13e899506e2000c0fd802a80830d340f480030c2e0f2ca3b827c802f069c00b834d002a) (q (ReplayFast.packedGroup 6 0x10414b829f056a1d5c9ba948105120a1c284834506a61e6438d871f0ace392c45f85f90c361b8a020c0c300820b1c001802500fe00749ba9481067606d472d885b204e014408e827702ca019c26f81871ea1019e0498ea880830094378801d01864dd40308041000501861a0834905a50106a40937500fe01841b788210eea217405680b3016240a405a8067049a09e41c6818d0a120104ab8860f0f321c7c11580cd0fa1019e9ba948106de21843fc885d016a01fc3ba80b1015a208403a806b0a120104307806680d727441b1406786de217481495710c361b543cc871f2b4a03341af887680c30b4c020862104ca093405e404180fe14243d0891b123e1fe443293ed01be0dbc132824d0011009637880c30462009411485f526ea089ca138212804b089412d8231003a142401294811342084a012c225046200740018227261a090412683ce803b0c44061868b000e1e5c00e823104b6089411b834f06de142442d885d184e211c4408213004a1bc42cd88eb29fe089a012c003117601440b68227004a0f3a00ec0c30622000c03f806b00a205240208311000601fc0288149003a122434580071d0a4794a1a8eeb1ec22a2c004819503da078403e8509038a22ec26e85e303263ef47df8e4b0202155c46881128083010416380030622030c03f806b003a0a7c1b7885d10820a44030806704ee05940dc82ad0d9e03e434b406780820d84035851b000601fc0618311043209fc10580d51baa39c40388eb9055101060018311018601fc035801d0d16001c284824b00a2000c03f87971ee63a1413f8093012201048ad9227069e54247648f5110c202cc1558c2700ce22ec046401d80a21a2c003800306363dcc74280ef01d209fc444827b003a20ccac240ef80060c948f282d680d7000c03f80c30d16001c3cb83110de2014403580ef074a021c43087f901e6523419240f380a2000c03f81171d0a478479740ef8602002408b8eeb02863cba035c0510d16001c00180ef00d609fc02040efa82a1a2c00387970f0e0ea4043885b10ba217c8138881101603a41eb92ab036a0a1c28488eb080e144c6f7812e81d31a2c00380250041010613280e70081038e0c6822702ca0a1a06ac4dd003101b60368fa6819302047474037806e0e3a05fc117012d02ee27195728023004485740b7a0664b04900928b20d5015e02b8502815f14dc1cd84128157023c2708fe8812f03dc040813680df1b6420f406d81ea3e3a02ac547250e54a2028c00b089d010e03680cf038900be1b1806f04f1009613f8f7280330b1c01283328017002c00a802f00a2006412683e480330144017800b002a1134021937521260c6434c8f7b005604fc8ad8f071ce220dc09483dd00aa0062021c00b002a0144172844d0016010c017941506de2184125808d8bc6023202ac4411ee101460179415002a11340058043005e09fc35486a700a2092c001805512c6023600a80030ff2209c442816d00fe037c07080c5012e023418882d128c21bc405580e9016602bc197829f036a05940668e5b0f32072442e871f034202d44db40ab84ee09e40c685090f32392c38384df0f450236046807f01660a7c0b2843503910236071818d0a2e137c908831c80ab0c640b0836f02ce3f3403f886103221dd4747882703920fb41f582211f6e105c012402f801600542268043005e014433f8359010e01540f0833b2b4a06d2043cf8506ce0d141444055802a000c42d885d10c2425481487f900ea09b40f683630a12015443381c480eb064c81c822680ab0d1428b8e4b063a1b3c38384df085900be2268003002a002c0218055044a0784017807f219501560058015089a000c021805500fe096c123834106a20d9c42d9095108e09b411385f5250a08a43838509184e084ca4088bb046e02ac378405580161134001804300aa2e7473880031c8e032406680cf00e90156005844d0006010c8f28055019203340678f8100eb0d7c00a81ed00060c4418c946126ea5204378836306b2064c2848f851c961e6445f885d0daa1b743ba871f0c1e02d43e680b10e4d015641080028087000c11882c7002a0a5c03f80430012075406f87f3212a211c13681bb250a19fc383888d0602520439f8745063205e40d991e51ce1010e00180150086000c02a806a8087014413f804280d70d84118800300fe3754738806b049a082ca0d833f026a5272035c2970462099491392ec80ab0c4418c824d26ea010e13280e7205e0b4a017c29f02e60782005c02f0bce000c2268043002a0154005806b05020e2c2268003005e010c00a85e700aa002c0358281049606fc34582d1034610bc1b7807510ba09dc155902906b501d61b78fa91ebe4c3442e858703360a7c814868704d2232c30e810a80d7011c03581e1261a0d8a035c8cf10c21fe4037885d2052038c986830b00d61b64199406f8fc20cea035c8cf10ba40a442d883504020d443cf84e709c6033c992883d28fa0f82023c27704c60aac13c83690a1230aa005c0150d161e5c3c787a500a2001c367837900161a2c3cb8047000d0156001868b04ca0b1c15b82970166101c4a0800705a60114023c1a30502424c00d8a72808b0b1c132811103aa0de449081ba808700549ba844d000600bc2f3804304ca0b1c088829705a640bc05987b7080e0a040b186e110fe) (ReplayFast.packedGroup 6 0x3a00fc0190c16003400180c30a3a1fd401985f5018a00f487e801d008e0b3c0a182830de2041c1ec84e080370064305800d0006030c28e87f50066031401e90fd0de2007414582ab099a0b3c1ec80aa8033003400180c30a3a1fd401985f5002a031401e8351010e217481490fd0de2007400d802504ae007c284828b055600642668283053213847ca4025801a147406187f5000600cc2fa801506a2021c42d909521fa1bc400e8279068e0a0c2668513004a00640ec86551f320dfc84c40258d160e6414c84e11f41007e006851d0fea0074134904504c60a0c31f8f988037163c006401586c604ec0f6400f82860092006c00306ba01dc00781bb005a063401c878f001a182c31d81b5016626540c9801d034603ac015828101a6052c8b58143027e007c95787a4801b007402b800300ee003c0d5802d007206ec1b7803f0bce06fc005885f0fae2174420882b031a005414383550d16553400687a9036a1b3c05991fb02d6011403c80950982136455987670de2006c38a870b0216064c466861313290116001800f005a06340da80b3107100fe42f880b10c21fe4001808100b6567201cc00f000600b40c681bb002a0a1c1a0805703560d5403b868b036204f41b7885d10be40a43eb801d10ce1e740df84e709c6182c30e86110072518437884cd15661d9c38387150e1616ac3e488cd02160204270808f01ae3aac7f7821523ed00e60dd836f10b6425403b80c5007a214c01c403d8016020441040398d621aac28281ef0bce0322016c00f000606ec00a828700ae06ac03b802d06b23e1442e8841205200e40d88867208a0074284860b0506057406081b4807301ec001402d8256000a007c057001e0adc001801505160d4c03b802d038a3e1442d909500060adcad280cf0cda09b41a386ed2a9a0062016c057001e0adc001801505160d0400e80770a2e068c140835d17360c7432a870704e64dcc19c8143060d003e02f801d000601dc0078061005a553401c8051008a0a0473b4039aa9a000c2e891e701d60112016c05f00c2016c0078033052e007402b800300ee0b4c36c8067005a1bc4270871120121074803402d80ae00b4019800300ee0d74230851b024a5184204864523ce012c031824d050200e401f803d0bbe282c13280ff1d8e3d347c08f87042a10941db822103e201b2033ce7f05060a04132903503a901860078033052e007402b800300ee179c03082d30db201ac0448eb300ce10743b086f080d7000c03b800b003a01ac1ae94610de201bc0ea828103464712035c09b01a2028c0ea90ff02d1018600180772a9a00742f38060801f00cc00e800300ee02042f3800f2a9a0186022801baa9a00cc12680eb0502068c00d400f803a000c03b80810bce01e414b82d300c21b6403386f1038204a4007406780ae000c03b800b0a36049426c84af012a452c7ff405f803a015c001807706ba509c00a86f108c2146c092805f00f2020400585e709b212bc462809504d600341cb83ad03ba049c02580e480bf000ca1386f106de21843fc94f728c1015e038835900ae019c02f80c326ea0c7c03981b104f20d8c177833b068614541b6885b10c2409c3fc87b3000601ac05989950c161954355800b01020382039c00300ae019c02f805d00e60aac986829e80e7019c02b807106b2007418681bf0186017c035831f0de202443ab8073031a56941b440739f0a216c813930d03c206d419783fb0a2a4cbc3d9861d0c221c7c38d87c9119a22947e5407180e2030a02bc0c300ae01c61bb801c80af030c00180690102015c9ba805f00ce000c00a915d06b254fa02bc0c300be4dd40338003002a45741ac836d00d20074186885f10160c7c37880570326025c07b80810f32043c09c870709320c0c07c9033035205048d6807280d7179400e4067818600741bb81d50006017c210826480bf030c02f863f003a030414180f101d9017e0618051003a0c341418f72808b3dbc022402b849a00aa02bd37506ee0d8a024c6452a26284c8d2404180ae027a00ec015003900d606383b8803b030c01a8041003a01247b98069063100d60208035003a017c02480690519017e020801d0182017c21f863f0185017e00e83910093007402f80030102024c0208e8506320c44061835d28ea0304001954d081618fc10f948107860d648f7843f010e0124430842b0ff254ba02fc01d008218ac7a8805f051a0a14073806706a6505407140678006007402f828d050a039caa68081012601040438e8510c20c443fc80df018a5184378808f016e3a5a02fc041000602040498e768083000c0208081012639fc001801d0082024c040805f2a9a19fc350806706b20a14a3a80f900d6021c430885f0ff2202c06f8139018a03dc378946106223a3a035c1bb03aa19b4745831907860c42033c01d00be102c03380e70006007402080930102032c7334067803a014c1b0805f0d4e1a840018041012602041b788211d1e218442f80c506320c443fc880b28c2038437880a901ee025c7558139021e4f243b880f9029e41ac4ea816f09ee0b8c49b405f88aa010600580c2804b029c052401d802a0104012801d006900960058452803b009418f801c8083000c040844f1415009600186f1004a01fc020831900ce024c07b805e80cf010418c80c300163f0a020c6f1003a))) (q (q (ReplayFast.packedGroup 5 0x146c26d801d090200640a090bb000208fc9b89490802b211c84a902701860b449ba859b06ae009c28d84db08c2004442f88831f0a00bc163850904da1edc0ea8265041609fc1b0801500020104019848102b60502019c4db003a179415e933b0ef50056a788014805f030c9ba88470b36009c23084db0a3600742f282d100d20204032802f0066102c029803d807200b40fb81a50ac900e62308001229e42fc16292d88067118484a902701b607540fb81eb0002085a017c7f710be030c140836f001100460619375004e118426d851b06ae0a441a4801d0bca0b44421801101f2120c36795cf02c600540348065005a0a0406d81f90ed6235c1d880a0805b07f40fb876b0cbd0056061846109b6120c37386f7090200749ba8019002a0d8405c84710281006623084db09061bdc240851b003a075c141833d073e0504121857907f212ba008c8431016030c9ba802708c2136c28d8349003a17943ab82b1055a1b3c36e86d502a640b423f81090056004400c801f05020a0c00ac111002a569498683688033145c0988139021e040425788a30e0e0fba008c01b0102019427d8d6f009e14d400880188057136c03480810262043c1178199021a28c2004c00901bd009617c828711e606ea00fc01b003e050ca11401f80f204cc7ca813f0c85006e028845280330e7c0578472802b06d40f095a5058d003e1e88296801b003400794150185003e00680c3001e4694090811b002a15ac0e9800d234a14743fa90fd001619fc94284e1000a0bcc7ba4015801a003c8d280330a3a030c3fa85f5002a000c028801905e60b5a00cd2850019003e00680330a3a1fd42fa90fd0de2031400782b7052e0b4c26686d900320b1c28488671226246484a87d70a26097a00cc00d018643f4378851d0fea003c15b84cd00060b3c00c800b09c20204322814c80330034942800d0a3a030c3fa800f056e17d41698033052e1b6487e86f1099a1c1c3b189090ff2006a007c00d0a3a030c3fa8003006617d400a8351010e21843fc885b106a031400e81bf21fa1bc401e8019001e1bb410086550bf2093c84c81550036086400a8351010e217c3eb88610ff22174814885b108e20d401780430c3a0164185401b818a0034001801d21fa15cc16795f7015215ac06c91d50102179ca6c400f8032003400180c30a3a1fd401985f5002a031401e8351010e217c3eb885d2052210442d9095106a43f4378801b068202d400f82cf001e0e3413c826310ce1b6428984cd09ce2acc3b387070e16155484c865504aa0b2c2258209040e0ac41d380fd01b9003e006851d0fea43f4378801d05060a6406084e10ae6) (ReplayFast.packedGroup 4 0xee445d9285004e0b3c383800f002201a41cd8081009239fc33f80168023030c345800702220e947c288eb10ba2204010400f818617941418639076605ecafd801a801300740619375052e0d3c004941522060ee445d81ed0caa009c06780870dda216c155909505060ecc04e803500350026061868b05a2001c14b8345003a4dd4143950910b6217481390292556009c28d84db08c2003c04585170caa07b418e82810e0e538446b84b5001216b40c0400989b6030c2f2830b00d200e4032808480030b4400a885b00020ea47c2400181860054004801b10fe0b440dd82c70f6e099400c848900020754136888f0fb224a4008401985a20132004c01510b620243f980c3003a1794168937500d2020401283571f0a02fc013851b09b61184015806501f240b4a3a8039005a0a0400440158522030c00e9095108e00540dd80190326033c1b788610ff2007c0348082803f030c01780df0506020426f801e80330b440dd83a9003a030c9ba8361050200640138513022e0b640c88023036a101c017820b02b20c22017d37507c1008e0619375004e01a4040808f053a3c8c4618e748033030c00e82810bca146c26d8461003201a4205805300ca00f200cc0c326ea006c1f0800186c200749f58001027e040c02a803301e20dec011400188c2)) (q (ReplayFast.packedGroup 3 0x3b2c7e680310abe0e3c43987d302e23d3c0f18f808013006c7e14007aa26047c0614001803a030c345800d000e01740048301052e0044000400980ba003400780090022004a004c00d074a030c345800700ba431c42d9027022a000402e800880270024191400f801e030c0348081082a0a0412585e5037e1d5c3458f811f5239fc0f381db1e9a3d7c2ad85870b822334465886b0d0e00dc9448f8707b63e4a007c0c305020d84a0a85e500361acc35a8b250caa19dc305846d002a003c009826f0416049c19f803b0d9209c40e7877c802b0034061868b000e0d141d4802f017622fa008c0c3003a17940069375282a) (ReplayFast.packedGroup 2 0x30002003402e8313001200a4005800509c2020474395131426001c8d2400b81860004006800a8013000400680c30012002e005805d1429002628d84610002017400683131bfa020400e8503037e3a3c00484151f86108c04c84251f6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44035 : (runProg 6 (evenMask 217) (s44035,get4 s44035 0) p44035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [12] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h40 h64 h72 h76 h78 h79 h80 h94 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s44035 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3410,(R (R (R Z7817 u40 40) u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),(R Z4516 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1869,Z5517,Z1869,Z1869⟩,⟨(R u113 Z2714 113),Z6541,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3672,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1234,Z4688,Z1234,Z1234⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5646 u112 112),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2835,(R Z6829 u28 28),Z2835,Z2835⟩⟩,⟨⟨(R u78 Z491 78),Z3858,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1409,(R Z4836 u72 72),Z1409,Z1409⟩,⟨(R u109 Z2325 109),Z5760,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u106 Z2991 106),(R (R Z7172 u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z926,Z4346,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5378,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z6052,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3102,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z4542 u96 96),Z1114,Z1114⟩,⟨(R Z1950 u40 40),(R Z5540 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2754,(R (R (R Z6625 u40 40) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R Z4706 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2214,(R Z5667 u112 112),Z2214,Z2214⟩,⟨Z2876,(R Z6856 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u79 Z555 79),Z3880,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1471 29),(R (R Z4863 u72 72) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5804,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3017,(R (R Z7332 u24 24) u28 28),Z3017,Z3017⟩⟩,⟨⟨Z962,Z4399,Z962,Z962⟩,⟨Z1765,Z5415,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R Z6188 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3182 u64 64),(R Z7668 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1142 u94 94),(R Z4572 u112 112),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u39 Z1996 39),(R Z5580 u112 112),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2777,(R (R Z6708 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u78 Z293 78),Z3767,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1348,Z4732,Z1348,Z1348⟩,⟨Z2242,Z5703,Z2242,Z2242⟩,⟨(R u113 Z2921 113),(R (R Z6974 u24 24) u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R Z4007 u72 72) u96 96),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u29 Z1501 29),(R (R Z4895 u72 72) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),Z5858,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3041,(R Z7489 u24 24),Z3041,Z3041⟩⟩,⟨⟨Z992,Z4447,Z992,Z992⟩,⟨Z1821,Z5440,Z1821,Z1821⟩,⟨Z2650,(R Z6420 u40 40),Z2650,Z2650⟩,⟨(R Z3261 u128 128),(R (R Z7710 u28 28) u40 40),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1180,Z4614,Z1180,Z1180⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5606 u96 96),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u39 Z2797 39),Z6797,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3818,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1385 u28 28),(R Z4811 u72 72),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5738 u96 96) u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2968,(R (R Z7107 u24 24) u28 28),Z2968,Z2968⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4272 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5347 u112 112),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2529 49),Z5968,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7580 u28 28) u40 40),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1026,(R Z4470 u96 96),Z1026,Z1026⟩,⟨Z1851,(R Z5468 u112 112),Z1851,Z1851⟩,⟨Z2670,(R Z6476 u24 24),Z2670,Z2670⟩,⟨Z3351,(R (R Z7753 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R (R Z7832 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u29 Z1057 29),(R Z4520 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5523,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2731,Z6564,Z2731,Z2731⟩⟩,⟨⟨Z183,Z3679,Z183,Z183⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4693 u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2189,Z5650,Z2189,Z2189⟩,⟨(R Z2839 u103 103),(R Z6833 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z3862,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1441,(R (R Z4844 u72 72) u112 112),Z1441,Z1441⟩,⟨(R u45 Z2337 45),Z5777,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3000,(R Z7229 u24 24),Z3000,Z3000⟩⟩,⟨⟨Z931,(R Z4352 u112 112),Z931,Z931⟩,⟨(R Z1734 u42 42),(R Z5385 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2586 49),Z6068,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7652 u24 24) u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1119 u24 24),(R Z4546 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1956,Z5549,Z1956,Z1956⟩,⟨Z2762,Z6640,Z2762,Z2762⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨Z1317,Z4711,Z1317,Z1317⟩,⟨Z2224,(R Z5675 u112 112),Z2224,Z2224⟩,⟨Z2885,(R (R (R Z6862 u40 40) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u12 Z567 12),Z3884,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1475 29),(R Z4870 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5808 u112 112),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3025,(R Z7341 u24 24),Z3025,Z3025⟩⟩,⟨⟨Z970,(R Z4404 u112 112),Z970,Z970⟩,⟨Z1789,Z5419,Z1789,Z1789⟩,⟨Z2626,Z6256,Z2626,Z2626⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R (R Z7677 u24 24) u64 64) u128 128),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u94 94),Z4583,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5585,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2781,(R Z6737 u28 28),Z2781,Z2781⟩⟩,⟨⟨(R u39 Z304 39),Z3774,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R Z1355 u94 94),(R (R Z4794 u72 72) u112 112),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2250,(R Z5711 u96 96),Z2250,Z2250⟩,⟨(R u113 Z2934 113),(R (R Z6984 u28 28) u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4030 u72 72) u112 112),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1507 29),(R Z4900 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),(R Z5863 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3045,(R Z7505 u24 24),Z3045,Z3045⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z4451 u112 112),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1828,Z5444,Z1828,Z1828⟩,⟨Z2654,Z6436,Z2654,Z2654⟩,⟨Z3319,(R (R (R Z7717 u28 28) u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1187,Z4620,Z1187,Z1187⟩,⟨(R u109 Z2122 109),Z5613,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u39 Z2804 39),(R Z6806 u24 24),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z429,Z3829,Z429,Z429⟩,⟨Z1391,(R (R Z4815 u72 72) u96 96),Z1391,Z1391⟩,⟨(R u45 Z2301 45),(R Z5742 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2976,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z900,(R Z4295 u112 112),Z900,Z900⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5357,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R Z5988 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3080,(R (R Z7617 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z1030,Z4478,Z1030,Z1030⟩,⟨Z1855,Z5479,Z1855,Z1855⟩,⟨Z2674,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2674,Z2674⟩,⟨Z3370,(R Z7769 u40 40),Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R (R Z7847 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),(R Z4532 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z5530,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2743,Z6580,Z2743,Z2743⟩⟩,⟨⟨(R Z191 u76 76),Z3684,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1255 29),(R Z4698 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,(R Z5654 u96 96),Z2199,Z2199⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z6839,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z515 12),Z3868,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z4849 u72 72) u96 96),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2385 45),(R Z5781 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3005,(R Z7239 u28 28),Z3005,Z3005⟩⟩,⟨⟨Z936,Z4366,Z936,Z936⟩,⟨(R u106 Z1749 106),Z5406,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2590 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7658 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3533,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,(R Z4550 u96 96),Z1125,Z1125⟩,⟨Z1963,Z5557,Z1963,Z1963⟩,⟨Z2769,Z6657,Z2769,Z2769⟩⟩,⟨⟨Z260,Z3758,Z260,Z260⟩,⟨(R Z1330 u28 28),Z4720,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2232,(R Z5693 u112 112),Z2232,Z2232⟩,⟨(R Z2890 u128 128),(R (R Z6880 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3958,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1483 29),(R Z4874 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2502 49),Z5814,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3030,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z981,Z4415,Z981,Z981⟩,⟨Z1811,Z5428,Z1811,Z1811⟩,⟨Z2640,Z6284,Z2640,Z2640⟩,⟨(R Z3234 u64 64),(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1170 u24 24),Z4599,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5593 u112 112),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2785,(R (R Z6763 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u79 Z340 79),Z3797,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1360,(R Z4799 u72 72),Z1360,Z1360⟩,⟨(R u12 Z2260 12),(R Z5715 u96 96),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2947,(R (R (R Z7015 u40 40) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z830,(R Z4038 u72 72),Z830,Z830⟩,⟨(R u29 Z1555 29),(R Z5316 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R Z5867 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3049,(R (R (R Z7545 u40 40) u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨Z1018,Z4460,Z1018,Z1018⟩,⟨Z1838,(R Z5454 u96 96),Z1838,Z1838⟩,⟨Z2662,(R (R Z6449 u24 24) u28 28),Z2662,Z2662⟩,⟨Z3327,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1195,(R Z4676 u112 112),Z1195,Z1195⟩,⟨(R u106 Z2170 106),Z5621,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2815,(R (R Z6818 u24 24) u28 28),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z4825 u72 72),Z1395,Z1395⟩,⟨(R u45 Z2308 45),(R (R Z5746 u96 96) u112 112),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2983,(R (R (R Z7127 u28 28) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z906,Z4311,Z906,Z906⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5367 u96 96),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),Z6004,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3088,(R (R Z7634 u24 24) u28 28),Z3088,Z3088⟩⟩,⟨⟨Z1035,(R Z4496 u112 112),Z1035,Z1035⟩,⟨Z1860,(R Z5499 u112 112),Z1860,Z1860⟩,⟨Z2678,(R Z6508 u28 28),Z2678,Z2678⟩,⟨Z3380,(R (R Z7786 u64 64) u128 128),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z4536 u96 96) u112 112),Z1095,Z1095⟩,⟨(R Z1945 u40 40),(R Z5536 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2750,(R Z6604 u40 40),Z2750,Z2750⟩⟩,⟨⟨Z218,Z3716,Z218,Z218⟩,⟨(R u93 Z1286 93),(R Z4702 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R Z5660 u96 96),Z2209,Z2209⟩,⟨Z2869,Z6849,Z2869,Z2869⟩⟩,⟨⟨(R Z538 u15 15),Z3876,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R Z4855 u72 72) u96 96),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u109 Z2420 109),Z5785,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3009,(R (R (R Z7271 u40 40) u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z954,(R Z4378 u96 96),Z954,Z954⟩,⟨(R u106 Z1753 106),(R Z5411 u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2604 113),Z6152,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3175,(R (R Z7662 u24 24) u40 40),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,Z4567,Z1133,Z1133⟩,⟨(R Z1972 u110 110),Z5576,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2773,Z6692,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z282 78),Z3762,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1337,Z4727,Z1337,Z1337⟩,⟨Z2238,(R Z5699 u112 112),Z2238,Z2238⟩,⟨(R u49 Z2895 49),(R Z6959 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z3998 u72 72),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1493 93),(R Z4891 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R Z5854 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3034,(R (R Z7382 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z985,(R Z4428 u96 96),Z985,Z985⟩,⟨Z1815,(R Z5432 u96 96),Z1815,Z1815⟩,⟨Z2646,(R Z6404 u24 24),Z2646,Z2646⟩,⟨Z3255,(R Z7698 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1175,(R Z4604 u112 112),Z1175,Z1175⟩,⟨Z2083,(R Z5602 u96 96),Z2083,Z2083⟩,⟨Z2792,Z6777,Z2792,Z2792⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3810,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1381 u28 28),(R Z4807 u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2270 106),(R Z5721 u96 96),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2959,(R Z7095 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4254,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5329 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2525 49),(R (R Z5950 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3054,(R (R Z7563 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z1022,Z4466,Z1022,Z1022⟩,⟨Z1847,(R Z5460 u96 96),Z1847,Z1847⟩,⟨Z2666,(R Z6460 u24 24),Z2666,Z2666⟩,⟨Z3335,(R (R Z7740 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨Z1199,Z4683,Z1199,Z1199⟩,⟨(R u106 Z2177 106),Z5641,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2822,(R Z6822 u24 24),Z2822,Z2822⟩⟩,⟨⟨Z459,Z3850,Z459,Z459⟩,⟨Z1405,(R Z4829 u72 72),Z1405,Z1405⟩,⟨(R u109 Z2319 109),(R Z5750 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2987,(R (R (R Z7151 u40 40) u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z921,(R Z4326 u96 96),Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5371 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z6016,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3098,(R (R Z7638 u24 24) u28 28),Z3098,Z3098⟩⟩,⟨⟨Z1039,Z4510,Z1039,Z1039⟩,⟨Z1864,Z5507,Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R (R (R Z6529 u28 28) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3395,(R (R (R Z7807 u40 40) u64 64) u128 128),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3412,(R (R Z7822 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u29 Z1050 29),(R Z4517 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1870,Z5519,Z1870,Z1870⟩,⟨(R u113 Z2719 113),Z6544,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3674,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1240,Z4690,Z1240,Z1240⟩,⟨(R (R u106 Z2185 106) u110 110),Z5647,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z2836 u103 103),(R Z6830 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z3859,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1410,(R Z4837 u72 72),Z1410,Z1410⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z5774 u112 112),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u106 Z2992 106),(R Z7176 u24 24),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z927,(R Z4349 u112 112),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5379,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6057 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3103 u128 128),(R Z7643 u24 24),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1116 u24 24),(R Z4543 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1951,(R Z5541 u96 96),Z1951,Z1951⟩,⟨Z2755,(R (R (R Z6628 u40 40) u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z233 65),Z3726,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R Z4707 u112 112),Z1304,Z1304⟩,⟨Z2215,Z5668,Z2215,Z2215⟩,⟨Z2878,(R Z6857 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z556 79),Z3881,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1472 29),(R Z4865 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5805,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3018,(R Z7334 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z967,(R Z4401 u112 112),Z967,Z967⟩,⟨(R u39 Z1770 39),Z5416,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2615 113),Z6200,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3183,(R Z7671 u24 24),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u94 94),Z4576,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5581,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2778,(R (R Z6712 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z296 u72 72),Z3769,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1349,(R Z4785 u72 72),Z1349,Z1349⟩,⟨Z2247,Z5705,Z2247,Z2247⟩,⟨(R u113 Z2927 113),(R Z6975 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4008 u72 72) u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1502 29),(R (R Z4896 u72 72) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),Z5860,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3042,(R Z7490 u28 28),Z3042,Z3042⟩⟩,⟨⟨Z993,Z4448,Z993,Z993⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨Z2651,Z6424,Z2651,Z2651⟩,⟨Z3263,(R (R (R (R Z7711 u28 28) u40 40) u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,Z4615,Z1181,Z1181⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5607 u96 96),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u39 Z2801 39),Z6799,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨Z1388,(R Z4812 u72 72),Z1388,Z1388⟩,⟨(R u45 Z2297 45),(R Z5739 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2970 u42 42),(R (R Z7110 u24 24) u40 40),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z883,Z4274,Z883,Z883⟩,⟨(R u93 Z1594 93),Z5350,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z5980,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z7587 u28 28) u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1027,(R Z4471 u96 96),Z1027,Z1027⟩,⟨Z1852,Z5472,Z1852,Z1852⟩,⟨Z2671,(R Z6484 u24 24),Z2671,Z2671⟩,⟨Z3352,(R (R Z7758 u64 64) u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R (R Z7836 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R Z4529 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5526,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2734,(R (R Z6568 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3680,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z4694 u112 112),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z2192,Z5651,Z2192,Z2192⟩,⟨Z2840,(R Z6835 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z3863,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1443,(R Z4846 u72 72),Z1443,Z1443⟩,⟨Z2382,Z5778,Z2382,Z2382⟩,⟨Z3002,(R (R Z7230 u24 24) u40 40),Z3002,Z3002⟩⟩,⟨⟨Z932,Z4354,Z932,Z932⟩,⟨Z1735,Z5388,Z1735,Z1735⟩,⟨(R u49 Z2587 49),Z6080,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7653 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1121 u24 24),(R Z4547 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1957,Z5550,Z1957,Z1957⟩,⟨Z2763,Z6644,Z2763,Z2763⟩⟩,⟨⟨Z250,Z3737,Z250,Z250⟩,⟨Z1327,Z4712,Z1327,Z1327⟩,⟨Z2225,Z5677,Z2225,Z2225⟩,⟨(R Z2887 u128 128),(R (R Z6868 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u12 Z569 12),Z3885,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1476 29),(R (R Z4871 u72 72) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2490 49),(R Z5809 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3026,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z971,Z4406,Z971,Z971⟩,⟨Z1799,(R Z5420 u96 96),Z1799,Z1799⟩,⟨Z2628,Z6268,Z2628,Z2628⟩,⟨Z3211,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z4584,Z1148,Z1148⟩,⟨(R u39 Z2003 39),Z5586,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2782,Z6744,Z2782,Z2782⟩⟩,⟨⟨Z306,Z3793,Z306,Z306⟩,⟨(R Z1356 u94 94),(R Z4796 u72 72),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u12 Z2251 12),(R (R Z5712 u96 96) u112 112),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2939 113),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R Z4031 u72 72) u112 112),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u29 Z1509 29),(R Z4901 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),(R Z5864 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3046,(R Z7506 u24 24),Z3046,Z3046⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4452 u112 112),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1832,(R Z5449 u112 112),Z1832,Z1832⟩,⟨Z2659,Z6440,Z2659,Z2659⟩,⟨Z3320,(R (R (R Z7722 u28 28) u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1190,(R Z4673 u112 112),Z1190,Z1190⟩,⟨(R u106 Z2164 106),Z5615,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u39 Z2806 39),(R Z6807 u28 28),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R (R Z4821 u72 72) u112 112),Z1392,Z1392⟩,⟨(R u45 Z2303 45),(R (R Z5743 u96 96) u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u106 Z2978 106),(R (R Z7120 u28 28) u40 40),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z901,(R Z4296 u112 112),Z901,Z901⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5358 u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),Z5992,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3082,(R (R Z7622 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z1032,Z4491,Z1032,Z1032⟩,⟨Z1856,Z5480,Z1856,Z1856⟩,⟨Z2675,(R Z6496 u28 28),Z2675,Z2675⟩,⟨Z3373,(R Z7770 u40 40),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R (R Z7848 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R (R Z4533 u96 96) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z5531,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2744,Z6592,Z2744,Z2744⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3686,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u29 Z1260 29),(R Z4699 u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2203,(R Z5657 u96 96),Z2203,Z2203⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z6840 u40 40),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z516 12),Z3873,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R Z4850 u72 72) u96 96),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5782 u112 112),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3006,(R (R Z7240 u28 28) u40 40),Z3006,Z3006⟩⟩,⟨⟨Z941,Z4370,Z941,Z941⟩,⟨Z1750,(R Z5408 u112 112),Z1750,Z1750⟩,⟨(R u49 Z2591 49),(R Z6121 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3534,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R Z4551 u96 96),Z1127,Z1127⟩,⟨Z1966,Z5558,Z1966,Z1966⟩,⟨Z2770,(R (R Z6672 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z263,Z3759,Z263,Z263⟩,⟨(R Z1333 u28 28),Z4722,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2235,Z5695,Z2235,Z2235⟩,⟨(R Z2891 u128 128),(R (R Z6882 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z3986 u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z4875 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z5815,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3031,Z7353,Z3031,Z3031⟩⟩,⟨⟨Z982,Z4418,Z982,Z982⟩,⟨(R Z1812 u103 103),Z5429,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2642,(R (R Z6292 u64 64) u128 128),Z2642,Z2642⟩,⟨(R Z3235 u64 64),(R (R (R Z7687 u24 24) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1171 u24 24),(R Z4601 u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5596,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2786,(R Z6767 u24 24),Z2786,Z2786⟩⟩,⟨⟨(R u79 Z343 79),Z3799,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1374,(R Z4800 u72 72),Z1374,Z1374⟩,⟨(R u12 Z2261 12),(R Z5716 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2950,(R (R Z7026 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4042 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R Z5322 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,(R Z5868 u112 112),Z2522,Z2522⟩,⟨Z3050,(R (R Z7551 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨Z1019,Z4462,Z1019,Z1019⟩,⟨(R Z1840 u40 40),(R Z5455 u96 96),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2663,(R (R Z6451 u24 24) u28 28),Z2663,Z2663⟩,⟨Z3328,(R (R (R Z7732 u28 28) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1196,Z4678,Z1196,Z1196⟩,⟨(R u106 Z2171 106),Z5622,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2817,(R Z6819 u24 24),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),Z3843,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R Z4826 u72 72),Z1396,Z1396⟩,⟨(R u45 Z2310 45),(R Z5747 u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u106 Z2984 106),Z7128,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z907,Z4314,Z907,Z907⟩,⟨Z1659,(R (R Z5368 u96 96) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2554 113),Z6008,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3092,(R (R (R Z7635 u24 24) u28 28) u40 40),Z3092,Z3092⟩⟩,⟨⟨Z1036,Z4498,Z1036,Z1036⟩,⟨Z1861,(R Z5500 u112 112),Z1861,Z1861⟩,⟨Z2679,(R Z6517 u28 28),Z2679,Z2679⟩,⟨Z3392,(R Z7797 u40 40),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R Z4538 u96 96),Z1101,Z1101⟩,⟨(R Z1946 u40 40),(R (R Z5537 u96 96) u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2751,(R Z6612 u40 40),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R Z4703 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2210,(R Z5661 u96 96),Z2210,Z2210⟩,⟨Z2870,Z6850,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z550 79),Z3877,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1468 29),(R (R Z4856 u72 72) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5787,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3011,(R (R Z7319 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z958,(R Z4379 u96 96),Z958,Z958⟩,⟨(R u106 Z1755 106),Z5412,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2605 113),Z6160,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3179 u64 64),(R (R Z7663 u24 24) u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,Z4568,Z1134,Z1134⟩,⟨(R Z1974 u110 110),(R Z5577 u112 112),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2774,Z6696,Z2774,Z2774⟩⟩,⟨⟨(R u78 Z290 78),Z3763,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1341,Z4728,Z1341,Z1341⟩,⟨Z2239,(R Z5700 u112 112),Z2239,Z2239⟩,⟨(R u49 Z2907 49),(R Z6960 u28 28),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z3999 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1495 93),(R Z4892 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R Z5855 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3035,(R (R Z7387 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨Z986,Z4431,Z986,Z986⟩,⟨(R Z1817 u103 103),Z5433,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2647,(R Z6408 u28 28),Z2647,Z2647⟩,⟨(R Z3258 u128 128),(R (R (R Z7704 u28 28) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1177,Z4606,Z1177,Z1177⟩,⟨(R u45 Z2095 45),(R (R Z5603 u96 96) u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u39 Z2793 39),(R (R Z6778 u64 64) u128 128),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3811,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1382 u28 28),(R (R Z4808 u72 72) u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2271 106),(R Z5722 u96 96),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2961,(R Z7096 u28 28),Z2961,Z2961⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4269 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5335 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z5956,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3055,(R (R Z7567 u24 24) u28 28),Z3055,Z3055⟩⟩,⟨⟨Z1023,Z4467,Z1023,Z1023⟩,⟨Z1848,(R Z5461 u96 96),Z1848,Z1848⟩,⟨Z2667,(R (R Z6464 u24 24) u40 40),Z2667,Z2667⟩,⟨Z3337,(R Z7741 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3651,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1200,Z4684,Z1200,Z1200⟩,⟨(R u106 Z2178 106),(R Z5643 u112 112),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2828,(R Z6823 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z462 12),Z3852,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1406,(R (R Z4833 u72 72) u112 112),Z1406,Z1406⟩,⟨(R u109 Z2320 109),(R Z5751 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u106 Z2988 106),Z7156,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z922,(R Z4327 u96 96),Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5372 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6020,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3099 u128 128),(R (R Z7639 u24 24) u28 28),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1040,Z4511,Z1040,Z1040⟩,⟨Z1865,(R Z5510 u96 96),Z1865,Z1865⟩,⟨Z2705,(R (R (R Z6531 u28 28) u64 64) u128 128),Z2705,Z2705⟩,⟨Z3397,(R (R (R Z7811 u40 40) u64 64) u128 128),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R (R Z7829 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u29 Z1051 29),(R Z4518 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1871,Z5520,Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z6548,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z164,Z3675,Z164,Z164⟩,⟨(R (R Z1248 u72 72) u96 96),Z4691,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5648,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z2837 u103 103),(R (R Z6831 u28 28) u40 40),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u106 Z495 106),Z3860,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1411,(R (R Z4838 u72 72) u96 96),Z1411,Z1411⟩,⟨(R u45 Z2331 45),Z5775,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2994,(R (R Z7214 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z929,(R Z4350 u112 112),Z929,Z929⟩,⟨Z1712,Z5380,Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R Z6059 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3104 u128 128),(R Z7646 u24 24),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z35,Z35⟩,⟨(R Z1117 u24 24),(R Z4544 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1953,(R Z5546 u112 112),Z1953,Z1953⟩,⟨Z2756,Z6632,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z239 65),Z3729,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R Z4708 u112 112),Z1307,Z1307⟩,⟨Z2218,Z5670,Z2218,Z2218⟩,⟨Z2879,(R Z6858 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u79 Z557 79),Z3882,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1473 29),(R Z4866 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5806,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3021,(R (R Z7335 u24 24) u40 40),Z3021,Z3021⟩⟩,⟨⟨Z968,(R Z4402 u112 112),Z968,Z968⟩,⟨(R u39 Z1782 39),Z5417,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2616 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z7672 u24 24) u64 64) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u94 94),Z4579,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R u39 Z1999 39) u40 40),Z5583,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2779,(R (R Z6730 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z300,Z3771,Z300,Z300⟩,⟨Z1353,(R Z4786 u72 72),Z1353,Z1353⟩,⟨Z2248,Z5707,Z2248,Z2248⟩,⟨(R u113 Z2928 113),(R Z6976 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4014 u72 72),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1504 29),(R (R Z4897 u72 72) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2514 113),Z5861,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3043,(R (R Z7500 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z999,(R Z4449 u112 112),Z999,Z999⟩,⟨Z1826,Z5442,Z1826,Z1826⟩,⟨Z2652,Z6428,Z2652,Z2652⟩,⟨Z3317,(R Z7714 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,Z4616,Z1184,Z1184⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5611,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2802,Z6800,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z408 1),Z3826,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,(R Z4813 u72 72),Z1389,Z1389⟩,⟨(R u45 Z2298 45),(R Z5740 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2973,(R Z7111 u24 24),Z2973,Z2973⟩⟩,⟨⟨Z894,Z4278,Z894,Z894⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5352 u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2531 49),(R Z5981 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7596 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1028,(R Z4472 u96 96),Z1028,Z1028⟩,⟨Z1853,(R Z5476 u112 112),Z1853,Z1853⟩,⟨Z2672,(R (R (R Z6489 u24 24) u64 64) u128 128),Z2672,Z2672⟩,⟨Z3357,(R (R Z7762 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3436,(R (R Z7841 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R Z4530 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R Z5527 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2736,(R Z6572 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3682,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z4695 u112 112),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2197,Z5652,Z2197,Z2197⟩,⟨Z2841,(R Z6836 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R u106 Z505 106),Z3864,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1448,(R Z4847 u72 72),Z1448,Z1448⟩,⟨(R u45 Z2383 45),(R Z5779 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3003,(R Z7231 u24 24),Z3003,Z3003⟩⟩,⟨⟨Z933,Z4362,Z933,Z933⟩,⟨(R Z1736 u42 42),(R Z5403 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2588 49),Z6092,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7654 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1122,(R Z4548 u96 96),Z1122,Z1122⟩,⟨Z1960,(R Z5554 u112 112),Z1960,Z1960⟩,⟨Z2764,(R (R Z6652 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z251,Z3738,Z251,Z251⟩,⟨(R Z1328 u28 28),Z4714,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2229,Z5678,Z2229,Z2229⟩,⟨(R Z2888 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u12 Z574 12),Z3886,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1477 29),(R Z4872 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2495 49),(R Z5810 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3028,(R Z7344 u28 28),Z3028,Z3028⟩⟩,⟨⟨Z979,Z4410,Z979,Z979⟩,⟨Z1800,(R Z5426 u112 112),Z1800,Z1800⟩,⟨Z2633,Z6276,Z2633,Z2633⟩,⟨(R Z3232 u64 64),(R Z7683 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3577,Z87,Z87⟩,⟨Z1167,Z4588,Z1167,Z1167⟩,⟨Z2068,(R Z5587 u96 96),Z2068,Z2068⟩,⟨Z2783,(R (R Z6747 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u39 Z307 39),Z3794,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R Z1358 u94 94),(R Z4797 u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u12 Z2252 12),(R Z5713 u96 96),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2942,Z6992,Z2942,Z2942⟩⟩,⟨⟨(R u79 Z768 79),(R (R Z4032 u72 72) u112 112),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1553,(R Z4902 u72 72),Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R Z5865 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3047,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4455,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1833,Z5452,Z1833,Z1833⟩,⟨Z2660,Z6444,Z2660,Z2660⟩,⟨Z3325,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1191,(R Z4674 u112 112),Z1191,Z1191⟩,⟨(R u106 Z2165 106),Z5616,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u39 Z2807 39),Z6811,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z440 65),Z3831,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z4822 u72 72),Z1393,Z1393⟩,⟨(R u45 Z2305 45),(R (R Z5744 u96 96) u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2979,(R Z7121 u28 28),Z2979,Z2979⟩⟩,⟨⟨Z904,Z4306,Z904,Z904⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5363 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),Z5996,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3086,(R (R Z7626 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z1033,(R Z4494 u112 112),Z1033,Z1033⟩,⟨Z1857,(R Z5494 u112 112),Z1857,Z1857⟩,⟨Z2676,(R Z6500 u28 28),Z2676,Z2676⟩,⟨Z3375,(R (R (R Z7775 u40 40) u64 64) u128 128),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R (R Z7852 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),(R (R Z4534 u96 96) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,(R Z5532 u96 96),Z1924,Z1924⟩,⟨Z2748,Z6596,Z2748,Z2748⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3688,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u29 Z1261 29),(R Z4700 u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2204,(R (R Z5658 u96 96) u112 112),Z2204,Z2204⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z6847 u64 64) u128 128),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z521 12),Z3874,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1463 u76 76),(R (R Z4853 u72 72) u96 96),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2394 45),Z5783,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3007,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3007,Z3007⟩⟩,⟨⟨Z945,Z4374,Z945,Z945⟩,⟨Z1751,(R Z5409 u112 112),Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R Z6125 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7660 u24 24) u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R Z4552 u96 96),Z1128,Z1128⟩,⟨Z1969,(R Z5572 u112 112),Z1969,Z1969⟩,⟨Z2771,Z6680,Z2771,Z2771⟩⟩,⟨⟨(R Z272 u14 14),Z3760,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1335,Z4723,Z1335,Z1335⟩,⟨Z2236,Z5696,Z2236,Z2236⟩,⟨(R Z2892 u128 128),(R (R Z6883 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z3990 u72 72),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),(R (R Z4889 u72 72) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z5816,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3032,(R Z7371 u40 40),Z3032,Z3032⟩⟩,⟨⟨Z983,(R Z4426 u96 96),Z983,Z983⟩,⟨(R Z1813 u103 103),Z5430,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2644,Z6385,Z2644,Z2644⟩,⟨Z3237,(R Z7688 u28 28),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1172 u24 24),(R Z4602 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5598 u96 96),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2787,(R Z6768 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3800,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1376,(R (R Z4802 u72 72) u96 96),Z1376,Z1376⟩,⟨(R u12 Z2262 12),(R Z5719 u96 96),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2953,Z7059,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4043 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5324,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),Z5871,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3051,(R (R Z7556 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z1020,Z4463,Z1020,Z1020⟩,⟨(R Z1843 u40 40),(R Z5458 u96 96),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2664,(R (R Z6452 u24 24) u28 28),Z2664,Z2664⟩,⟨Z3331,(R Z7733 u40 40),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1197,Z4679,Z1197,Z1197⟩,⟨(R u106 Z2172 106),Z5623,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2818,(R Z6820 u24 24),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z452 65),Z3847,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R (R Z4827 u72 72) u96 96),Z1400,Z1400⟩,⟨(R u45 Z2312 45),(R Z5748 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2985,(R Z7145 u40 40),Z2985,Z2985⟩⟩,⟨⟨Z908,Z4322,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5369 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6012,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3093,(R (R Z7636 u24 24) u28 28),Z3093,Z3093⟩⟩,⟨⟨Z1037,Z4506,Z1037,Z1037⟩,⟨Z1862,(R Z5501 u112 112),Z1862,Z1862⟩,⟨Z2680,(R Z6520 u28 28),Z2680,Z2680⟩,⟨Z3393,(R Z7801 u40 40),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,(R Z4539 u96 96),Z1102,Z1102⟩,⟨(R Z1947 u40 40),(R Z5538 u96 96),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2752,(R Z6616 u40 40),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z226 65),Z3721,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R Z4704 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2211,(R Z5662 u96 96),Z2211,Z2211⟩,⟨Z2872,Z6854,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z551 79),Z3878,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1469 29),(R (R Z4857 u72 72) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5788,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3012,Z7330,Z3012,Z3012⟩⟩,⟨⟨Z959,(R Z4380 u96 96),Z959,Z959⟩,⟨(R u106 Z1756 106),Z5413,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2612 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3180 u64 64),(R (R (R (R Z7666 u24 24) u40 40) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3543,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R Z4570 u112 112),Z1137,Z1137⟩,⟨(R Z1975 u110 110),(R Z5578 u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2775,(R (R Z6700 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u78 Z291 78),Z3764,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1343,Z4730,Z1343,Z1343⟩,⟨Z2240,(R Z5701 u112 112),Z2240,Z2240⟩,⟨(R u49 Z2908 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4002 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1497 93),(R Z4893 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R Z5856 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3037,(R (R Z7394 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z988,Z4432,Z988,Z988⟩,⟨Z1818,Z5434,Z1818,Z1818⟩,⟨Z2648,Z6412,Z2648,Z2648⟩,⟨(R Z3259 u128 128),(R (R Z7705 u28 28) u40 40),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1178,Z4611,Z1178,Z1178⟩,⟨(R u45 Z2096 45),(R Z5604 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u39 Z2795 39),(R Z6794 u24 24),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3813,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1383 u28 28),(R Z4809 u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2276,(R Z5723 u96 96),Z2276,Z2276⟩,⟨Z2964,(R Z7099 u40 40),Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4270 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5338,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2527 49),Z5960,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3060,(R Z7572 u24 24),Z3060,Z3060⟩⟩,⟨⟨Z1024,Z4468,Z1024,Z1024⟩,⟨Z1849,(R Z5462 u96 96),Z1849,Z1849⟩,⟨Z2668,(R Z6468 u24 24),Z2668,Z2668⟩,⟨Z3339,(R Z7742 u40 40),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3656,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1228,Z4686,Z1228,Z1228⟩,⟨(R u106 Z2182 106),(R Z5644 u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2831,(R Z6824 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z473 12),Z3854,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1407,(R Z4834 u72 72),Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R Z5752 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u106 Z2989 106),(R (R Z7157 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z923,(R Z4328 u96 96),Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5376,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,Z6024,Z2574,Z2574⟩,⟨(R Z3100 u128 128),(R (R Z7640 u24 24) u28 28),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1041,Z4512,Z1041,Z1041⟩,⟨Z1867,Z5512,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3399,(R (R (R Z7814 u40 40) u64 64) u128 128),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R (R Z7831 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u29 Z1056 29),(R Z4519 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5521 u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2726 113),Z6560,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z177,Z3677,Z177,Z177⟩,⟨(R Z1250 u72 72),Z4692,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5649,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z2838 u103 103),(R Z6832 u28 28),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u78 Z502 78),Z3861,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1412,(R Z4839 u72 72),Z1412,Z1412⟩,⟨(R u45 Z2332 45),Z5776,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2999,(R (R Z7227 u24 24) u28 28),Z2999,Z2999⟩⟩,⟨⟨Z930,(R Z4351 u112 112),Z930,Z930⟩,⟨(R Z1733 u42 42),Z5381,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2579 49),(R Z6060 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1118 u24 24),(R Z4545 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1954,Z5547,Z1954,Z1954⟩,⟨Z2757,Z6636,Z2757,Z2757⟩⟩,⟨⟨(R Z244 u77 77),Z3733,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1316,Z4709,Z1316,Z1316⟩,⟨Z2223,Z5671,Z2223,Z2223⟩,⟨Z2882,(R Z6861 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R Z562 u76 76),Z3883,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),(R Z4867 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5807 u112 112),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3023,(R Z7336 u24 24),Z3023,Z3023⟩⟩,⟨⟨Z969,(R Z4403 u112 112),Z969,Z969⟩,⟨(R u39 Z1783 39),Z5418,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2617 113),(R Z6245 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R Z7673 u24 24),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1146 u94 94),Z4580,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R u39 Z2001 39) u40 40),Z5584,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2780,(R Z6736 u24 24),Z2780,Z2780⟩⟩,⟨⟨Z303,Z3773,Z303,Z303⟩,⟨(R Z1354 u94 94),(R (R Z4788 u72 72) u96 96),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u12 Z2249 12),(R Z5708 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2933 113),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z4029 u72 72) u112 112),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u29 Z1505 29),(R Z4899 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),Z5862,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3044,(R (R Z7501 u24 24) u28 28),Z3044,Z3044⟩⟩,⟨⟨Z1005,(R Z4450 u112 112),Z1005,Z1005⟩,⟨Z1827,(R Z5443 u96 96),Z1827,Z1827⟩,⟨Z2653,Z6432,Z2653,Z2653⟩,⟨Z3318,(R Z7716 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1186,Z4618,Z1186,Z1186⟩,⟨(R u109 Z2121 109),(R Z5612 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u39 Z2803 39),(R (R Z6805 u64 64) u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u1 Z414 1),Z3827,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,(R Z4814 u72 72),Z1390,Z1390⟩,⟨(R u45 Z2299 45),(R Z5741 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u106 Z2975 106),(R Z7112 u24 24),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z897,(R Z4294 u112 112),Z897,Z897⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5353,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2532 49),(R Z5984 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7611 u40 40) u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1029,Z4476,Z1029,Z1029⟩,⟨Z1854,Z5478,Z1854,Z1854⟩,⟨Z2673,(R (R (R Z6491 u24 24) u64 64) u128 128),Z2673,Z2673⟩,⟨Z3359,(R (R Z7767 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R (R Z7842 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),(R Z4531 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z5529,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,Z6576,Z2742,Z2742⟩⟩,⟨⟨(R Z190 u72 72),Z3683,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1254,(R Z4696 u112 112),Z1254,Z1254⟩,⟨Z2198,(R Z5653 u96 96),Z2198,Z2198⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z6838 u28 28) u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨Z1454,(R Z4848 u72 72),Z1454,Z1454⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5780 u112 112),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3004,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨Z934,Z4363,Z934,Z934⟩,⟨(R Z1737 u42 42),Z5405,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2589 49),(R (R Z6097 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7655 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,(R Z4549 u96 96),Z1124,Z1124⟩,⟨Z1962,Z5556,Z1962,Z1962⟩,⟨Z2768,Z6656,Z2768,Z2768⟩⟩,⟨⟨Z259,Z3756,Z259,Z259⟩,⟨(R Z1329 u28 28),Z4718,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2231,Z5679,Z2231,Z2231⟩,⟨Z2889,(R (R Z6877 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u12 Z580 12),Z3939,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1478 29),(R Z4873 u72 72),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u49 Z2496 49),Z5812,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3029,(R (R Z7345 u28 28) u40 40),Z3029,Z3029⟩⟩,⟨⟨Z980,Z4414,Z980,Z980⟩,⟨Z1801,Z5427,Z1801,Z1801⟩,⟨Z2639,Z6280,Z2639,Z2639⟩,⟨(R Z3233 u64 64),(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z88,Z88⟩,⟨(R Z1169 u24 24),Z4598,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5589,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2784,(R Z6752 u24 24),Z2784,Z2784⟩⟩,⟨⟨(R u39 Z310 39),Z3795,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1359 u94 94),(R Z4798 u72 72),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2259,(R Z5714 u96 96),Z2259,Z2259⟩,⟨Z2946,(R Z7009 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4034 u72 72),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1554 29),(R Z4903 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),(R Z5866 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3048,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨Z1017,Z4459,Z1017,Z1017⟩,⟨Z1834,Z5453,Z1834,Z1834⟩,⟨Z2661,(R (R Z6448 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3326,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R Z4675 u112 112),Z1193,Z1193⟩,⟨(R u106 Z2166 106),(R Z5620 u112 112),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2809,(R (R Z6817 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z441 65),Z3833,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z4824 u72 72),Z1394,Z1394⟩,⟨(R u45 Z2306 45),(R (R Z5745 u96 96) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u106 Z2982 106),(R Z7125 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z905,Z4310,Z905,Z905⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5364 u96 96),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6000 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3087,(R (R Z7629 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z1034,(R Z4495 u112 112),Z1034,Z1034⟩,⟨Z1858,Z5497,Z1858,Z1858⟩,⟨Z2677,(R (R Z6501 u28 28) u40 40),Z2677,Z2677⟩,⟨Z3378,(R (R Z7781 u64 64) u128 128),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,(R (R Z4535 u96 96) u112 112),Z1091,Z1091⟩,⟨Z1943,(R Z5533 u96 96),Z1943,Z1943⟩,⟨Z2749,(R (R Z6600 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z195 1),Z3699,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R Z4701 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2205,(R Z5659 u96 96),Z2205,Z2205⟩,⟨Z2867,(R Z6848 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z522 12),Z3875,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R (R Z4854 u72 72) u96 96) u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5784,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3008,(R (R Z7256 u64 64) u128 128),Z3008,Z3008⟩⟩,⟨⟨Z953,(R Z4377 u96 96),Z953,Z953⟩,⟨(R u106 Z1752 106),(R Z5410 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2603 113),Z6132,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3158,(R (R Z7661 u24 24) u40 40),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z4565,Z1131,Z1131⟩,⟨(R Z1971 u110 110),Z5575,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2772,(R (R Z6688 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z281 78),Z3761,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1336,Z4726,Z1336,Z1336⟩,⟨Z2237,(R Z5698 u112 112),Z2237,Z2237⟩,⟨Z2893,(R Z6921 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z3994 u72 72),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1492 93),(R Z4890 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),(R Z5853 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3033,(R (R (R Z7376 u40 40) u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z984,(R Z4427 u96 96),Z984,Z984⟩,⟨(R Z1814 u103 103),Z5431,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2645,(R (R Z6400 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3254,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1173 u24 24),(R Z4603 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5599 u96 96),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R u39 Z2790 39),(R Z6771 u40 40),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨Z354,Z3803,Z354,Z354⟩,⟨Z1380,(R Z4804 u72 72),Z1380,Z1380⟩,⟨(R Z2263 u42 42),(R (R Z5720 u96 96) u112 112),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2957,(R Z7084 u28 28),Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4046 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),Z5325,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),Z5872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3052,(R (R Z7560 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z1021,Z4464,Z1021,Z1021⟩,⟨Z1845,(R (R Z5459 u96 96) u112 112),Z1845,Z1845⟩,⟨Z2665,(R Z6456 u24 24),Z2665,Z2665⟩,⟨Z3333,Z7739,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z139,Z3644,Z139,Z139⟩,⟨Z1198,Z4680,Z1198,Z1198⟩,⟨(R u106 Z2176 106),(R Z5638 u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2820,(R (R Z6821 u24 24) u40 40),Z2820,Z2820⟩⟩,⟨⟨(R Z455 u77 77),Z3848,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1402,(R Z4828 u72 72),Z1402,Z1402⟩,⟨(R u109 Z2318 109),(R Z5749 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u106 Z2986 106),(R Z7148 u40 40),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z920,(R Z4325 u96 96),Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5370 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6013,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3094,(R (R Z7637 u24 24) u28 28),Z3094,Z3094⟩⟩,⟨⟨Z1038,Z4507,Z1038,Z1038⟩,⟨Z1863,(R Z5502 u112 112),Z1863,Z1863⟩,⟨Z2681,(R Z6524 u28 28),Z2681,Z2681⟩,⟨Z3394,(R (R (R Z7802 u40 40) u64 64) u128 128),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R Z4540 u96 96),Z1105,Z1105⟩,⟨(R Z1948 u40 40),(R Z5539 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2753,(R Z6620 u40 40),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R Z4705 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,Z5666,Z2212,Z2212⟩,⟨Z2873,(R (R Z6855 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z554,Z3879,Z554,Z554⟩,⟨(R u29 Z1470 29),(R (R Z4858 u72 72) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5802 u112 112),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3016,(R (R Z7331 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨Z960,Z4386,Z960,Z960⟩,⟨Z1761,Z5414,Z1761,Z1761⟩,⟨(R u113 Z2613 113),Z6184,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3181 u64 64),(R Z7667 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,(R Z4571 u112 112),Z1140,Z1140⟩,⟨(R Z1976 u110 110),(R Z5579 u112 112),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2776,Z6704,Z2776,Z2776⟩⟩,⟨⟨Z292,Z3765,Z292,Z292⟩,⟨Z1347,Z4731,Z1347,Z1347⟩,⟨Z2241,Z5702,Z2241,Z2241⟩,⟨Z2916,(R (R Z6971 u24 24) u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4006 u72 72) u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R Z4894 u72 72) u112 112),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u113 Z2511 113),Z5857,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3038,(R (R Z7397 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z989,Z4435,Z989,Z989⟩,⟨Z1820,(R Z5438 u112 112),Z1820,Z1820⟩,⟨Z2649,Z6416,Z2649,Z2649⟩,⟨(R Z3260 u128 128),(R (R Z7706 u28 28) u40 40),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1179,Z4612,Z1179,Z1179⟩,⟨(R Z2107 u42 42),(R Z5605 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2796,(R Z6795 u28 28),Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3814,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1384 u28 28),(R Z4810 u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u106 Z2282 106),(R Z5724 u96 96),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z2967 u42 42),(R (R Z7106 u64 64) u128 128),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4271 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5341 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z5964,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3066,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨Z1025,(R Z4469 u96 96),Z1025,Z1025⟩,⟨Z1850,(R Z5463 u96 96),Z1850,Z1850⟩,⟨Z2669,(R Z6472 u24 24),Z2669,Z2669⟩,⟨Z3341,(R (R (R Z7747 u40 40) u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3671,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1231,Z4687,Z1231,Z1231⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5645 u112 112),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z2834 u103 103),(R (R (R Z6828 u24 24) u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z3855,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1408,(R Z4835 u72 72),Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R Z5756 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2990,(R (R Z7169 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z924,Z4334,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5377 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R (R Z6028 u64 64) u128 128),Z2575,Z2575⟩,⟨(R Z3101 u128 128),(R (R Z7641 u24 24) u28 28),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1042,(R Z4515 u96 96),Z1042,Z1042⟩,⟨Z1868,(R Z5516 u112 112),Z1868,Z1868⟩,⟨(R u113 Z2713 113),Z6536,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3403,(R (R (R Z7816 u40 40) u64 64) u128 128),Z3403,Z3403⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44035 ok44035)
