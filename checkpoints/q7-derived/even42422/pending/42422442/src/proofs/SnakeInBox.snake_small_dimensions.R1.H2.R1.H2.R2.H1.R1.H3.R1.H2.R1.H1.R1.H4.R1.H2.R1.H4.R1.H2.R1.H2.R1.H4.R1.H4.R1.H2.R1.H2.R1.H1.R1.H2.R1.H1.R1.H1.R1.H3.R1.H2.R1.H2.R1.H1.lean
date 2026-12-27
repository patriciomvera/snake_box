import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s32651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 57349) (lf 57349)) (node (lf 12349391012) (lf 116557896908878) (lf 12349391012) (lf 12349391012)) (node (lf 44535388921925) (lf 13690847308) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908967) (lf 972885282054144068) (lf 1908967) (lf 1908967))) (node (node (lf 13624254603) (lf 94568939913260) (lf 13624254603) (lf 13624254603)) (node (lf 1369155862660497452) (lf 963886878959517780) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 134704470319301) (lf 16844980232) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129722695729) (lf 1130537662861443182) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46732801122323) (lf 107214061289518) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558581) (lf 7084333445201925619756) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 882790749048438804) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 9076861016248450646038) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 16107462768) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 116559910174766) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 891803996086911014) (lf 827427) (lf 827427)) (node (lf 3260709) (lf 140750642249776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 774706007795662878) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062962225558880396) (lf 14362001486) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727060930637) (lf 1130531063107223622) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787525) (lf 1179715) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638464533) (lf 8855211861385427648542) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 698139315498287116) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 891803990382395400) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007677) (lf 7822284272944942678060) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 882790749182656534) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686273) (lf 135247849717792) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 999886538786652302) (lf 864777999537930270) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 112162266251316) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 101165472088112) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 8560262128882793775160) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 1135001674567352364) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 138552827412566) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 134150821412944) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863536651) (lf 774706001822973982) (lf 43433863536651) (lf 43433863536651)) (node (lf 9002857885867424759956) (lf 819741998834958366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 1098963530625744908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513849524) (lf 9076861010750892507148) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671546515) (lf 13087801408) (lf 10671546515) (lf 10671546515)) (node (lf 2056383) (lf 7896161321232462676012) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 108859906113568) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 90165322580004) (lf 3482023) (lf 3482023))) (node (node (lf 29140078338053) (lf 1135001673762045996) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940565910645915652) (lf 963870381587415094) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 134150821412912) (lf 15638241477) (lf 15638241477)) (node (lf 3309881) (lf 9076897071433748742214) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11208351879) (lf 3424627) (lf 11208351879) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 954868684588482624) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933972369477) (lf 137998775795720) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192090799) (lf 1071984265065775208) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783713206178758790) (lf 864785697394393132) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957911) (lf 963857187447881758) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777879) (lf 1044920335231418382) (lf 1777879) (lf 1777879)) (node (lf 7986913337) (lf 1107966880112705556) (lf 7986913337) (lf 7986913337))) (node (node (lf 14563860629) (lf 138546787237955) (lf 14563860629) (lf 14563860629)) (node (lf 12953559213) (lf 100067235512366) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 90170356006948) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178773) (lf 1098968476817162276) (lf 3178773) (lf 3178773))) (node (node (lf 10846928735012479320070) (lf 954863186225037366) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15637995717) (lf 963875879145553984) (lf 15637995717) (lf 15637995717)) (node (lf 7986798631) (lf 1130531062167699512) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 1153055659521900632) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 15570763940) (lf 1179726) (lf 15570763940) (lf 15570763940)) (node (lf 59928820162573) (lf 116561923440716) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974505) (lf 1062957274601717828) (lf 1974505) (lf 1974505))) (node (node (lf 1206988890263601156) (lf 105564056191040) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3691421747) (lf 1135024764311535702) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 138004279394312) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510795824) (lf 1108019659154571380) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182981059645083369476) (lf 11678277678) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405158271937331252) (lf 7822230229749414133804) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827027) (lf 1044920335634071572) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675216444) (lf 1107975676205760544) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990878240020267148) (lf 86871888756766) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 138550143057966) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 972868789379727398) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 17180524592) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3440987) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 86871888216094) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523139655) (lf 16912449614) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016382146554406048989228) (lf 1098987171132375110) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95118293049477) (lf 107213927710764) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 7527055295275178770462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 85221546786828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 1108015258624950280) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 12214362166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1007679) (lf 918828887218683948) (lf 1007679) (lf 1007679)) (node (lf 8389369933) (lf 85222218137622) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569216) (lf 1108015258624950304) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 53330676293663) (lf 1008893187614048286) (lf 53330676293663) (lf 53330676293663)) (node (lf 581699) (lf 116560312827956) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 108862053597232) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 9076843020541638803512) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 1080959578550435886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513271052884099148) (lf 138554572243056) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 8855504637150434525356) (lf 138005219033168) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87420906365067) (lf 89620801503262) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 864777995108745246) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 140747891376140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 1107963581577822222) (lf 7986896983) (lf 7986896983))) (node (node (lf 12282224791) (lf 1008918473160097859) (lf 12282224791) (lf 12282224791)) (node (lf 1400987) (lf 9298122878036193493036) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 135247849324571) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 1071946878650023972) (lf 3227913) (lf 3227913))) (node (node (lf 10773348927598900822020) (lf 95667175931950) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295801989) (lf 117659958689846) (lf 14295801989) (lf 14295801989)) (node (lf 15906676901) (lf 135248185573424) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 1099008059235991632) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 12886179904) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610181) (lf 137999849668616) (lf 64327403610181) (lf 64327403610181)) (node (lf 1080995317913796782) (lf 1108013062084804712) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1187982) (lf 94568939372588) (lf 1187982) (lf 1187982)) (node (lf 135802102669463) (lf 7896161313535881281566) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843417) (lf 1071934784895041550) (lf 1843417) (lf 1843417)) (node (lf 7852597337) (lf 9076861015148939018260) (lf 7852597337) (lf 7852597337))) (node (node (lf 14496743572) (lf 1080980466318344259) (lf 14496743572) (lf 14496743572)) (node (lf 12685058205) (lf 7896071250339426730030) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738332016672) (lf 1044925283906158628) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277079) (lf 8781695104366632828964) (lf 3277079) (lf 3277079))) (node (node (lf 11745419399) (lf 918839886764146752) (lf 11745419399) (lf 11745419399)) (node (lf 15570878660) (lf 7896161332227578953792) (lf 15570878660) (lf 15570878660)) (node (lf 15638257863) (lf 1130534360702631992) (lf 15638257863) (lf 15638257863)) (node (lf 3227975) (lf 1153055660595642472) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 1080981567977685078) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 8855446073854818779212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1098986071620747332) (lf 15906726091) (lf 15906726091))) (node (node (lf 1207006484530044932) (lf 9664315459) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12148170899) (lf 15033663584) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 134148203438088) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 140753998405750) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516339626131) (lf 918833285130903604) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 98967589650476) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 1130534358286712852) (lf 1728715) (lf 1728715)) (node (lf 141304224719069) (lf 135247849455648) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302559) (lf 10470162510) (lf 1302559) (lf 1302559)) (node (lf 35737953509409) (lf 864790089736650804) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876131) (lf 1062940781927301158) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 1108015258624950320) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 1134993977985957918) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 8855446078252865290324) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639757) (lf 140750777180230) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7526974222789667537028) (lf 116558702215235) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916265447573) (lf 9297942726354516951070) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 85221547048972) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329169461) (lf 6789140486433576091660) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832446984211) (lf 105564055650368) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564861) (lf 8855355984270085161004) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 1071941933532561430) (lf 15101304989) (lf 15101304989)) (node (lf 1157563658807279808) (lf 1108019656671526944) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 158336117375009) (lf 810742500590780460) (lf 158336117375009) (lf 158336117375009)) (node (lf 1630403) (lf 131953475846196) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 118757658394672) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 9076897063737167347768) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 1135006072613863476) (lf 26941189349415) (lf 26941189349415)) (node (lf 5704933395) (lf 127553751703656) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 1062968269717995608) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 1008893184392585246) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772698647) (lf 9298023791147809767454) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 747682759824424974) (lf 6510288983) (lf 6510288983)) (node (lf 135805928259798) (lf 140747018207246) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14429905047) (lf 1135019264605519939) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 123156845821996) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 747687708499165220) (lf 15101321375) (lf 15101321375)) (node (lf 3391755) (lf 828752496758816804) (lf 3391755) (lf 3391755))) (node (node (lf 12148056197) (lf 819754097892048948) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 918839882334961728) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130511270958104632) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1108019656671526992) (lf 3440961) (lf 3440961)))) (node (node (node (lf 145136138895364) (lf 3375485) (lf 145136138895364) (lf 145136138895364)) (node (lf 1071961176664260774) (lf 1080976071224852556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 16844718088) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 1130534364192292972) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 1008900880973979692) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322663) (lf 8855401012569777553438) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007709) (lf 140747891392526) (lf 1007709) (lf 1007709)) (node (lf 1693418338862825528) (lf 140747554947094) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14497022100) (lf 14228676692) (lf 14497022100) (lf 14497022100)) (node (lf 16980091037) (lf 7896125293534955274286) (lf 16980091037) (lf 16980091037)) (node (lf 123709958095064) (lf 1107975678689460260) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473695) (lf 1107976775717486630) (lf 3473695) (lf 3473695))) (node (node (lf 100617059360903) (lf 1080969473349779520) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 8855401031261475225664) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 1130538758749208632) (lf 16040911015) (lf 16040911015)) (node (lf 3375437) (lf 9076897092324469669996) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 15033565280) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 138552156323916) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 140750642962500) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049483) (lf 131952335257712) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308920467) (lf 7084324430306089467934) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 138005219033096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753663525096) (lf 135247849324552) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14295474325) (lf 1008905279020490804) (lf 14295474325) (lf 14295474325)) (node (lf 1515701) (lf 8855256905078282829868) (lf 1515701) (lf 1515701)) (node (lf 1663131) (lf 1130494776001740822) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 1107993268392067104) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572064459407374) (lf 138548935262332) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779502624) (lf 9298023803242437673012) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1892515) (lf 1107976778201088038) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 1108019656671526960) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 918828892453175340) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197523471) (lf 138552693194836) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823917) (lf 129752774836304) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7527046286980976582788) (lf 1277987) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702859460757) (lf 810734799580200990) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653068487) (lf 1130531059214909452) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 972854491231944716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256632915856606773254) (lf 1080971125838446656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056381) (lf 963864884029276204) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 91269867290656) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 747687703466000420) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 94567664304172) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 8855301946572114755638) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 129752774836272) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 1153051260133146692) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060943) (lf 1135007172125491254) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309215443) (lf 85221680726024) (lf 16309215443) (lf 16309215443)) (node (lf 13503521126143666995278) (lf 1130538760896692312) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 711647915559436422) (lf 783720904101576748) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424633258007) (lf 7896125284738862252062) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384981) (lf 882783600545136654) (lf 14564384981) (lf 14564384981)) (node (lf 135805122822326) (lf 9002983963562884136974) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118208171532423) (lf 117660831105102) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 819750794927980590) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018337) (lf 882795697320525860) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244301) (lf 972867685371740196) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 1135006071808557108) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 8855355995265201438784) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 138001057972280) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 9003074076237361938520) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 117658213859406) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974708232082422267924) (lf 138001863180296) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913489) (lf 1108015261108060268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 1135001672419401772) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 9298239963929923944478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 747682760227078164) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 891795194289455126) (lf 1007731) (lf 1007731))) (node (node (lf 221195) (lf 1135030259721961539) (lf 221195) (lf 221195)) (node (lf 4362592287) (lf 963865983540903982) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652184) (lf 828753601303609382) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244321) (lf 1062950674377408560) (lf 3244321) (lf 3244321))) (node (node (lf 12416508069) (lf 954875280852942924) (lf 12416508069) (lf 12416508069)) (node (lf 15772262603) (lf 9298239982621621616704) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 1130512371275055172) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 1153056760509939822) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 90117) (lf 90117)) (node (lf 15570616484) (lf 123154966773838) (lf 15570616484) (lf 15570616484)) (node (lf 59928551710789) (lf 7896161338824648720460) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145189) (lf 1130522266879852612) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624270987) (lf 94567664214060) (lf 13624270987) (lf 13624270987)) (node (lf 1369155863667154990) (lf 1080980469271363668) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 117112149942421) (lf 118757658394632) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722499121) (lf 1108016360619688046) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801122309) (lf 1008901980485607470) (lf 46732801122309) (lf 46732801122309)) (node (lf 3825655861) (lf 6715425585324827770924) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 1130511268542185492) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 9076897045045469675542) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 16107044931) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 9298122879135705120814) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 1130512369261789222) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 972886377069330480) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 783713207050420254) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464460) (lf 1080987063388209230) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930605) (lf 1062958374113345606) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293082253) (lf 1597584) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864357) (lf 9297933719155262193694) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 698140415009931276) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662515) (lf 135247849455624) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670533) (lf 918834384642531382) (lf 117108525670533) (lf 117108525670533)) (node (lf 516147) (lf 7896071249239915102252) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 882787998591647766) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 1098997064119549984) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 999903581552459926) (lf 918821195066474526) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 12080234548) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 138001057775664) (lf 1990819) (lf 1990819)) (node (lf 3522863) (lf 9002983986652628320312) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 11544002604) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 9298240000213807661152) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127393965) (lf 134148673929296) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863667727) (lf 878296495940796446) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002839869819446395028) (lf 7822239229252087496734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 1130537656284774412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 1153052355886694412) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159251) (lf 954875276826345539) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 9298113870836938735660) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 118755510911008) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 972867685371478052) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 11543904300) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295867589) (lf 12214452278) (lf 14295867589) (lf 14295867589)) (node (lf 15638241445) (lf 138005084799024) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 1062968266563715152) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 963875883843240000) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158341) (lf 10402136072) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192058031) (lf 1130534363923857512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731948684) (lf 864785690951942188) (lf 9731948684) (lf 9731948684)) (node (lf 105015777091751) (lf 1080950779504345118) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 1130531059349127182) (lf 15101272277) (lf 15101272277)) (node (lf 7986815065) (lf 738671705970737172) (lf 7986815065) (lf 7986815065))) (node (node (lf 14564139159) (lf 639043) (lf 14564139159) (lf 14564139159)) (node (lf 12953559197) (lf 7527136368864564609070) (lf 12953559197) (lf 12953559197)) (node (lf 106389051217826615441096736) (lf 90168208523300) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195157) (lf 1107975676206120996) (lf 3195157) (lf 3195157))) (node (node (lf 10847144907794593103878) (lf 1008906381753581622) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638143175) (lf 1008911876090347584) (lf 15638143175) (lf 15638143175)) (node (lf 6912794663) (lf 1062950677531951160) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 9076861061328427384936) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (node (lf 3154485291) (lf 1008922874427998292) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 8855401037858544992332) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1130533261996294212) (lf 1925227) (lf 1925227))) (node (node (lf 1207006482449645572) (lf 112159850332195) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3557187603) (lf 14362574934) (lf 3557187603) (lf 3557187603)) (node (lf 134705007206597) (lf 129752774836232) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 1130538762775740532) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312403) (lf 11677491246) (lf 10537312403) (lf 10537312403)) (node (lf 106115288719541) (lf 7896017206044386557996) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1130531059751780372) (lf 1827019) (lf 1827019)) (node (lf 14020088513050138345532) (lf 140748494503968) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990895282651873428) (lf 94568470151212) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 9297978767246163886132) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 1130522264866586662) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 1062968266563715120) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350157) (lf 954849992890810398) (lf 33538393350157) (lf 33538393350157)) (node (lf 61028331806795) (lf 8855401042256591503444) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091627) (lf 1130537660177088582) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112710479093893) (lf 107214061928494) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025196665124454420) (lf 783713201815928862) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 828747552983023628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 140753326931976) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 7822338316140471222316) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 1044920335768289302) (lf 15101305045) (lf 15101305045)) (node (lf 141304157438144) (lf 140753326932000) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 158333969637406) (lf 1134993977180651550) (lf 158333969637406) (lf 158333969637406)) (node (lf 614467) (lf 117659824472116) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 138001997414448) (lf 7852597349) (lf 7852597349)) (node (lf 3309873) (lf 1153049060304551992) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674252) (lf 11678220334) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271053890756684) (lf 90170356359204) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 9298240007368015970476) (lf 17181139024) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96216999387275) (lf 86866653634590) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796967) (lf 7822284265248361283614) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 698139315632504846) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 738668407435853838) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429708439) (lf 1080976071694614604) (lf 14429708439) (lf 14429708439)) (node (lf 2056363) (lf 117659287601196) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 135250333057056) (lf 6376054815) (lf 6376054815)) (node (lf 3260681) (lf 1098968476816900132) (lf 3260681) (lf 3260681))) (node (node (lf 12148121765) (lf 1008901983707070510) (lf 12148121765) (lf 12148121765)) (node (lf 15369543813) (lf 123157516910646) (lf 15369543813) (lf 15369543813)) (node (lf 16443547845) (lf 138005219033136) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 1108015258624950352) (lf 3350935) (lf 3350935)))) (node (node (node (lf 891803995751956615) (lf 3539321) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 131403384938639) (lf 112160655654988) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 3221446664) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436268718) (lf 1130538761970434152) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1187980) (lf 107213927071788) (lf 1187980) (lf 1187980)) (node (lf 100617327796375) (lf 8855392005370522796062) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 1130534357884059662) (lf 778333) (lf 778333)) (node (lf 7852597305) (lf 1153051256911921172) (lf 7852597305) (lf 7852597305))) (node (node (lf 118759605059732) (lf 1135023662652096579) (lf 118759605059732) (lf 118759605059732)) (node (lf 16980091061) (lf 8265006131814288850990) (lf 16980091061) (lf 16980091061)) (node (lf 12986944727638820388896) (lf 1062939682415673380) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359007) (lf 9076861023945032040484) (lf 3359007) (lf 3359007))) (node (node (lf 15503581351) (lf 105562780581952) (lf 15503581351) (lf 15503581351)) (node (lf 127557845958852) (lf 8855392024062220468288) (lf 127557845958852) (lf 127557845958852)) (node (lf 15638257831) (lf 1098979474550980664) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 1153056760107286632) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 14362476630) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 9298167931624653324364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 1130537660042870852) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 116557896908867) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308936883) (lf 16107405424) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 134150821412872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124990184) (lf 140754334695542) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117108525670547) (lf 918841538447507508) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515703) (lf 7084369473998944649260) (lf 1515703) (lf 1515703)) (node (lf 2056403) (lf 140747891441684) (lf 2056403) (lf 2056403)) (node (lf 141304224719037) (lf 17180262432) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18144022421519) (lf 116558702706772) (lf 18144022421519) (lf 18144022421519)) (node (lf 96716463925156082222497824) (lf 7822284277342989189172) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925351) (lf 1071947981182058534) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 140753326932016) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 10604478494) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 61029271347279) (lf 9298167936022699835476) (lf 61029271347279) (lf 61029271347279)) (node (lf 139104127639725) (lf 118757658394704) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046280383705464964) (lf 116561320050772) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 95668115193886) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 137998105182220) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576213) (lf 738667310071709708) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650327047) (lf 954868679756505152) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548467) (lf 9298077842039919706156) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 1130534358420930582) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 140753863868448) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 819749699845537836) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 138550545711156) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 138003205521456) (lf 7315693637) (lf 7315693637)) (node (lf 3522869) (lf 1153055657374416952) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1543626759) (lf 1543626759)) (node (lf 34637904994343) (lf 12080873524) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430150867) (lf 129752774959212) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 1071975468972752984) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911371) (lf 1134993975838007326) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508519) (lf 105563719991326) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 85221681004558) (lf 6510288981) (lf 6510288981)) (node (lf 135805928259766) (lf 7969822180245194080270) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 100615985488019) (lf 13691543628) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 131952938975276) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 90170355744804) (lf 14967038111) (lf 14967038111)) (node (lf 3490059) (lf 8707691955289546227748) (lf 3490059) (lf 3490059))) (node (node (lf 15369412773) (lf 864790094165835828) (lf 15369412773) (lf 15369412773)) (node (lf 12027664488512300269574) (lf 7822338327135587500096) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449944167) (lf 891813891691561016) (lf 7449944167) (lf 7449944167)) (node (lf 3473729) (lf 140753863868496) (lf 3473729) (lf 3473729)))) (node (node (node (lf 145136138895364) (lf 3391869) (lf 145136138895364) (lf 145136138895364)) (node (lf 1071961176664260750) (lf 1135019266753396812) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 101165472088072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 1099008061853302892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570224147) (lf 1080958479508570156) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 9298122870339612098590) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 140747018821646) (lf 761883) (lf 761883)) (node (lf 1693418338862694456) (lf 738672805482364950) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8855355985369596788782) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 140748495478820) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 140748628820006) (lf 3490079) (lf 3490079))) (node (node (lf 127005875364007) (lf 1135012668878323776) (lf 127005875364007) (lf 127005875364007)) (node (lf 7181279307) (lf 9298122889031309770816) (lf 7181279307) (lf 7181279307)) (node (lf 16577781959) (lf 140754334187576) (lf 16577781959) (lf 16577781959)) (node (lf 3391821) (lf 1153055660864077932) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1135039057157390448) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 963886874261880910) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 108862053679174) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093899) (lf 138548129792067) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 7527046288075924013086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 17181138952) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 17180131336) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 1135006070465912884) (lf 12147925125) (lf 12147925125)) (node (lf 1581241) (lf 9297978762848117375020) (lf 1581241) (lf 1581241)) (node (lf 9224371956932425629850) (lf 85222217875478) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 1107994367903711264) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 105014031999119) (lf 1278096) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304824) (lf 105565196386356) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 1130538757541249062) (lf 1990891) (lf 1990891)) (node (lf 3522861) (lf 140753863868464) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 94568469610540) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 123159664394326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091597) (lf 138004547862608) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 1335452) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 8855247890182446678046) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 1062934733606715404) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664330421) (lf 140746883989516) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777031044682629126) (lf 1135012667535679552) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564851) (lf 1080958476085739564) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 107762541953056) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 828752495148138532) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 954857688666898476) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 9298023804341949300790) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 138004547862576) (lf 6778560549) (lf 6778560549)) (node (lf 3506487) (lf 9076861042636729712710) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764917767) (lf 3408241) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 12215091254) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 85222083428360) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 140751985139800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 783705509597364358) (lf 878297596391964716) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34638307581975) (lf 8855355976573503766558) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 891797947900542990) (lf 14564384981) (lf 14564384981)) (node (lf 1112522164304265398) (lf 9076770939857856561166) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782210711) (lf 123156241842254) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 7822239238048180518958) (lf 8389107765) (lf 8389107765)) (node (lf 53332555800657) (lf 891802896575283236) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162383) (lf 1044925280483409956) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113556504708) (lf 12080775220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 9298077853035035983936) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 972878684984377400) (lf 7449927751) (lf 7449927751)) (node (lf 3178821) (lf 9076861052532334362712) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446959) (lf 131951865233486) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726246480931749908) (lf 108862053597192) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913457) (lf 1108015258960576620) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 11544059948) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 131951999451166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007699) (lf 1130494775867523092) (lf 1007699) (lf 1007699)) (node (lf 1007723) (lf 972859988790083606) (lf 1007723) (lf 1007723))) (node (node (lf 1286299) (lf 15033172035) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 1080959575597367342) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1130504672680280102) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 1071957873766367280) (lf 3178789) (lf 3178789))) (node (node (lf 15637733541) (lf 1080976070419546188) (lf 15637733541) (lf 15637733541)) (node (lf 13758980235) (lf 131954281152576) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551800420) (lf 107762542051396) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359055) (lf 1153056760912593012) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 127555698213028) (lf 131951059927118) (lf 127555698213028) (lf 127555698213028)) (node (lf 59928820162629) (lf 8855392030659290234956) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 1044942876092203076) (lf 16175145189) (lf 16175145189))) (node (node (lf 7453250302387237781643) (lf 95668451541038) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667154988) (lf 1135023664799907924) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 134704738771141) (lf 138003205521416) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129454063665) (lf 1130538762373087342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1243022085866012676) (lf 1080959579020197934) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4362543159) (lf 7527082324569524437036) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 891797948303196180) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 1153055655092715542) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 121506572181645) (lf 16912449603) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 117659421818926) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 91269867634726) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 1107994367903711280) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 864778000343236638) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 15033172046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1071965573368102982) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479126669) (lf 89620802142238) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987297813) (lf 94568603549726) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 738675560435449868) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 17180262408) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136348821) (lf 954863182198366262) (lf 117110136348821) (lf 117110136348821)) (node (lf 516139) (lf 8265006130714777223212) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 1130511268676403222) (lf 6241820749) (lf 6241820749)) (node (lf 141303419248833) (lf 1108004263508508704) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 999903581552459918) (lf 86871082909726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906360) (lf 8265096207105371308084) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 107762541953072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 9076770962947600744504) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 864786796436258862) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192783) (lf 131956428636256) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 138005084799056) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961448981879698046982) (lf 810734798842003486) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857884217955877012) (lf 100066161770526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1107970729880502284) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041811574325428) (lf 1153055654421626892) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14429642899) (lf 954875284275494988) (lf 14429642899) (lf 14429642899)) (node (lf 1466523) (lf 116559775957036) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 129752774836256) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 1044925280483147812) (lf 3178761) (lf 3178761))) (node (node (lf 10773132750418740527108) (lf 864786795630952494) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369609413) (lf 116560447045686) (lf 15369609413) (lf 15369609413)) (node (lf 16443613413) (lf 135247849455643) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 1098997064119550032) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 1080969474155085888) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 90170355646472) (lf 46734814781461) (lf 46734814781461)) (node (lf 131957436268774) (lf 1099005862830047336) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 9731948684) (lf 918828892922937388) (lf 9731948684) (lf 9731948684)) (node (lf 101717107859607) (lf 1134993975838097438) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 1062934733740933134) (lf 15101272277) (lf 15101272277)) (node (lf 7986815033) (lf 738671708118220820) (lf 7986815033) (lf 7986815033))) (node (node (lf 14564139157) (lf 1597518) (lf 14564139157) (lf 14564139157)) (node (lf 16980123837) (lf 864786791201767470) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517664) (lf 137999715794980) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277077) (lf 140748494864420) (lf 3277077) (lf 3277077))) (node (node (lf 10847144912192639614982) (lf 1135007171320184886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638143173) (lf 1135012667535769664) (lf 15638143173) (lf 15638143173)) (node (lf 16040927463) (lf 1130533261190987832) (lf 16040927463) (lf 16040927463)) (node (lf 3162439) (lf 1153051262549065832) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 1135023663994601556) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947140) (lf 9298122895628379537484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1071964473856475204) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 112159850332227) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7717953587) (lf 1080987066341130336) (lf 7717953587) (lf 7717953587)) (node (lf 121510330671253) (lf 130852286480392) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363565) (lf 140753863868443) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12147925139) (lf 13087653934) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 8855247897879028072492) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 1062934734143586324) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 1107976775717404704) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282651873420) (lf 105563586428992) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1044926383417786406) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 1108004263508508720) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 963857192145567774) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232238784583) (lf 9298122900026426048596) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057873101) (lf 1107994370387132486) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552966797) (lf 105564056289344) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025331) (lf 7822203200455068467230) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748167) (lf 882790748511567884) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 1108016358136594440) (lf 8389566517) (lf 8389566517))) (node (node (lf 30238650327059) (lf 918839882200645667) (lf 30238650327059) (lf 30238650327059)) (node (lf 1007667) (lf 7896125292435443646508) (lf 1007667) (lf 1007667)) (node (lf 15101305037) (lf 1130531059885998102) (lf 15101305037) (lf 15101305037)) (node (lf 1157563658807279808) (lf 1108016358136594464) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 158336117121054) (lf 10604380190) (lf 158336117121054) (lf 158336117121054)) (node (lf 680003) (lf 9298167918430513791028) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 10402529328) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 9076861034940148318264) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763625100) (lf 819754098697355316) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 10402881584) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 1044953871208480856) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365063) (lf 107212987547678) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772796951) (lf 7896071241543333707806) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 698140415144149006) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 738668409583337486) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 1080976073842098252) (lf 12282159239) (lf 12282159239)) (node (lf 2056347) (lf 8855446056262632734764) (lf 2056347) (lf 2056347)) (node (lf 6375989279) (lf 135248185573408) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 1107975676205858852) (lf 3293449) (lf 3293449))) (node (node (lf 11611185285) (lf 1080959577745129518) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 131953610063926) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 17181138992) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 140753326932048) (lf 3375425) (lf 3375425)))) (node (node (node (lf 145136138895364) (lf 3187075) (lf 145136138895364) (lf 145136138895364)) (node (lf 131404458745999) (lf 954875281658249292) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610133) (lf 10402267144) (lf 64327403610133) (lf 64327403610133)) (node (lf 131957436235950) (lf 140753058881640) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1204243) (lf 954857689941966892) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 9298113863140357341214) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 1098963530759962638) (lf 761939) (lf 761939)) (node (lf 7852466233) (lf 891795194289324054) (lf 7852466233) (lf 7852466233))) (node (node (lf 118759605059732) (lf 1135023667417153620) (lf 118759605059732) (lf 118759605059732)) (node (lf 12684992669) (lf 9298023799943902789678) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490649) (lf 1071946881670430756) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408159) (lf 1153051257985663012) (lf 3408159) (lf 3408159))) (node (node (lf 12282290311) (lf 954868683783176256) (lf 12282290311) (lf 12282290311)) (node (lf 15571026118) (lf 9298113881832055013440) (lf 15571026118) (lf 15571026118)) (node (lf 16577847527) (lf 1130537659237564472) (lf 16577847527) (lf 16577847527)) (node (lf 3293511) (lf 9076870070726705397868) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 1080987065535823968) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 123158993305676) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 1107993270875504708) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 123154966773795) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 16912711804) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 138005084798984) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663541484) (lf 747680004065902600) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537312389) (lf 954862082686738484) (lf 10537312389) (lf 10537312389)) (node (lf 12953526453) (lf 7527091331768779194412) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 738675561106538518) (lf 1728667) (lf 1728667)) (node (lf 141304224653533) (lf 1107986671322202144) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86441664369572614550798358) (lf 123155772473440) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11806208975238779568176) (lf 7896071253637961613364) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1098969578946330662) (lf 1990887) (lf 1990887)) (node (lf 3440941) (lf 1108016358136594480) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 819749700650844204) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028331806735) (lf 123159530176596) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091621) (lf 127553751547984) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7527046286980976582794) (lf 123156242333792) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702591025317) (lf 7084360459103108497438) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 972862741059141644) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 7969732107153134878732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371463) (lf 1008911876090257472) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548459) (lf 112161729380396) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 1107970730551590934) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 140753998102560) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 864785696119324716) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 7527136373262611120182) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 127553751547952) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 1153056756886061112) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 864791194482769974) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309199059) (lf 130852286586990) (lf 16309199059) (lf 16309199059)) (node (lf 61030076637231) (lf 1130537661385048152) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 96217938911367) (lf 10603749406) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508503) (lf 918821190637289502) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549291054346977364) (lf 828747553117241358) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 135805928128694) (lf 9002839848374808018958) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118208171532435) (lf 13690830915) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 138550008840236) (lf 4362575917) (lf 4362575917)) (node (lf 123160269340830) (lf 137999715532836) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522827) (lf 882795692287361060) (lf 3522827) (lf 3522827))) (node (node (lf 15369281669) (lf 918833289694380084) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106338197510) (lf 7896125303430559924288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986815079) (lf 1130512370469748792) (lf 7986815079) (lf 7986815079)) (node (lf 3506497) (lf 9003056061838852423768) (lf 3506497) (lf 3506497)))) (node (node (node (lf 17716813830) (lf 3416479) (lf 17716813830) (lf 17716813830)) (node (lf 8781505959233624260750) (lf 13691486284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762089264516544363790356) (lf 138001057775624) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 1130537662727225452) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 82814444134824463330082835) (lf 1080958476085649452) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7010591510958326464662) (lf 117658348077086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 85222083526676) (lf 778323) (lf 778323)) (node (lf 1693417238545760312) (lf 738672807629848598) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 253979) (lf 14362894422) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 112161863598126) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 91269867372582) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522847) (lf 9076861025044543668262) (lf 3522847) (lf 3522847))) (node (node (lf 127005875298439) (lf 12886081600) (lf 127005875298439) (lf 127005875298439)) (node (lf 5167996939) (lf 117660629778496) (lf 5167996939) (lf 5167996939)) (node (lf 16577781927) (lf 891820488761327684) (lf 16577781927) (lf 16577781927)) (node (lf 3440973) (lf 1153056760375722092) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 16107307120) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 14227767374) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 138001997496390) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 1179683) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 7822194193255813709854) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 17181925384) (lf 65426915254343) (lf 65426915254343)) (node (lf 111830139851395719213236274) (lf 90163174998024) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14295408773) (lf 1135014320561684532) (lf 14295408773) (lf 14295408773)) (node (lf 499755) (lf 100067101294636) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 137998776008726) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 140750776483872) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122606218043535) (lf 774706006990356510) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231151800) (lf 7822338320538517733428) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 140748629696550) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 140753998102576) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 954857689472204844) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 9298239994716249522262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091565) (lf 130852286480464) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 25840603750411) (lf 1278019) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 9297969747952281223198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1071941932861472780) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 8707691942095406694412) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256777044238822162438) (lf 12886237248) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 1135001672419491884) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 107760394469408) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 882795691481890852) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 1008900884195442732) (lf 1466531) (lf 1466531)) (node (lf 11953868503918561476612) (lf 105565330604086) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906709733) (lf 130852286480432) (lf 15906709733) (lf 15906709733)) (node (lf 3522871) (lf 1153051260267364422) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 34637770711055) (lf 918839887569453120) (lf 34637770711055) (lf 34637770711055)) (node (lf 8929188018558074372242) (lf 137998641561608) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13503521126143666798638) (lf 1062977065811017832) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 783713206245908618) (lf 810742495423397932) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633159703) (lf 9298077834343338311710) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 85221681266702) (lf 15101272279) (lf 15101272279)) (node (lf 7986913385) (lf 9076861011850404134926) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026205551422750854) (lf 123151745400899) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 7896026214343152943150) (lf 8389107757) (lf 8389107757)) (node (lf 53332555735073) (lf 1130512369127571492) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244303) (lf 1062939679261327396) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 864791193677463606) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 112163071557696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 1130522266074546232) (lf 7449927719) (lf 7449927719)) (node (lf 3195205) (lf 1153051261475323992) (lf 3195205) (lf 3195205)))) (node (node (node (lf 80396297311661228071944203) (lf 3539325) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62126769446957) (lf 138548935098446) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400518164) (lf 138001997414408) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856716849) (lf 1130538762238869612) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 11543273516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 138549069316126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 85222083657748) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072827) (lf 1107967979624464406) (lf 2072827) (lf 2072827))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 11677581358) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 882796796832153638) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 1107986671322202160) (lf 3195173) (lf 3195173))) (node (node (lf 15637880999) (lf 1135019265948090444) (lf 15637880999) (lf 15637880999)) (node (lf 1053954476615417994) (lf 138551351017536) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145191) (lf 107760394567748) (lf 16175145191) (lf 16175145191)) (lf 3408207))))) (node (node (node (node (node (lf 90119) (lf 3211601) (lf 90119) (lf 90119)) (node (lf 15570763942) (lf 138548129792078) (lf 15570763942) (lf 15570763942)) (node (lf 44535388872717) (lf 9298113888429124780108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908965) (lf 1130531062973005892) (lf 1908965) (lf 1908965))) (node (node (lf 1155085) (lf 98965710725172) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 14228357204) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 127553751547912) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577312605488510992464) (lf 140753461534830) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243039678052057092) (lf 1080971124630487086) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362543157) (lf 810742496161595436) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 85222083919892) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347516) (lf 90165322481696) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 846763051944411276) (lf 16913031292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 123156980039726) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 137999850012710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 135247849717808) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 918821195871780894) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 16107044942) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792233005) (lf 1130534361642156102) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552868493) (lf 94568940011564) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 7084333437505344225310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 747682759690207244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 135247849717768) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 1135007169977540662) (lf 117110136283269) (lf 117110136283269)) (node (lf 516123) (lf 105564659515436) (lf 516123) (lf 516123)) (node (lf 8389369941) (lf 891797948437413910) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569248) (lf 1108013059601661984) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 8191210140077751713934) (lf 954849992085504030) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 9298113875234985246772) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 138001863180336) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 9003056044246666379320) (lf 3211569) (lf 3211569)))) (node (node (node (lf 882795696851353733) (lf 3211625) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1062952877763674276) (lf 95667981238318) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192781) (lf 138553498501216) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 135250333057104) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961593105863866925062) (lf 918821190502998046) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857885867424645268) (lf 7527136360068471586846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 1130538755796418572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1153003977508569102) (lf 2023543) (lf 2023543))) (node (node (lf 10671546503) (lf 963882476215304259) (lf 10671546503) (lf 10671546503)) (node (lf 2056371) (lf 8855401020266358947884) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 130852286480416) (lf 6510338079) (lf 6510338079)) (node (lf 3211529) (lf 1062939679261065252) (lf 3211529) (lf 3211529))) (node (node (lf 10773348923200854310916) (lf 918829991159496750) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758931077) (lf 8855401025763917086774) (lf 13758931077) (lf 13758931077)) (node (lf 15906676933) (lf 135250333057072) (lf 15906676933) (lf 15906676933)) (node (lf 3473723) (lf 1108004263508508752) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 105015105872015) (lf 1135012669683630144) (lf 105015105872015) (lf 105015105872015)) (node (lf 51133264076869) (lf 91269867290632) (lf 51133264076869) (lf 51133264076869)) (node (lf 1080995317913796782) (lf 1130537662458789992) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731948684) (lf 918841537910636588) (lf 9731948684) (lf 9731948684)) (node (lf 135802102669479) (lf 10603839518) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777877) (lf 1071941932995690510) (lf 1777877) (lf 1777877)) (node (lf 7986683961) (lf 1107966880113098772) (lf 7986683961) (lf 7986683961))) (node (node (lf 12349259924) (lf 1008922871206674499) (lf 12349259924) (lf 12349259924)) (node (lf 12685058221) (lf 7822284274044454305838) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600452128) (lf 972867689868099620) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162391) (lf 8707836070477622345764) (lf 3162391) (lf 3162391))) (node (node (lf 12282355879) (lf 12214992950) (lf 12282355879) (lf 12282355879)) (node (lf 14497136836) (lf 12885540928) (lf 14497136836) (lf 14497136836)) (node (lf 16577798375) (lf 1071957876786708536) (lf 16577798375) (lf 16577798375)) (node (lf 3211591) (lf 9076897090125446414440) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 14228258900) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 117661435084876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1130534361507938372) (lf 16040960235) (lf 16040960235))) (node (node (lf 1207006484530044938) (lf 112163273441356) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 12282405043) (lf 1135030261869674592) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206549) (lf 138004682096648) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363561) (lf 140754334679156) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408787) (lf 864790088998453300) (lf 14295408787) (lf 14295408787)) (node (lf 12416639157) (lf 9297969755648862617644) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 1071941933398343700) (lf 1826971) (lf 1826971)) (node (lf 141304224719085) (lf 140748628738080) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414155484147122316) (lf 112160656195660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738221944865) (lf 7527136372163099492404) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876163) (lf 1130531060959739942) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 140751984590896) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 1080950782457413662) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806791) (lf 117661971955796) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873069) (lf 1130538759688732742) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6346382602072256233604) (lf 105563585798208) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134702322573461) (lf 8264925058224903012382) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881991) (lf 891797947766325260) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852433461) (lf 1107962482066194444) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830836371475) (lf 918839882200670272) (lf 47830836371475) (lf 47830836371475)) (node (lf 94905178124558540946620442) (lf 8265060173910305767468) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 1062934734277804054) (lf 16980386013) (lf 16980386013)) (node (lf 141303352131776) (lf 140753461166112) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1297089473536073758) (lf 783720902826508332) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1614019) (lf 123157382692916) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 16844980272) (lf 7047258149) (lf 7047258149)) (node (lf 3391797) (lf 1153051259327840312) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 98966516121652) (lf 1433647) (lf 1433647)) (node (lf 7718215763) (lf 10402881616) (lf 7718215763) (lf 7718215763)) (node (lf 9298240007367613317292) (lf 1130531064315183192) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96216999387271) (lf 954849988058832926) (lf 96216999387271) (lf 96216999387271)) (node (lf 34638441930775) (lf 8855301933377975222302) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973401685) (lf 738675560569667598) (lf 5973401685) (lf 5973401685)) (node (lf 135805995245751) (lf 1153012773601722382) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429642887) (lf 1135019267223158860) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150015983770) (lf 9298167914032467279916) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 138005219033120) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 140748494602276) (lf 3326217) (lf 3326217))) (node (node (lf 15369347237) (lf 11678122030) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 138550679928886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 882806692436803640) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 1108016358136594512) (lf 3408193) (lf 3408193)))) (node (node (node (lf 145136138895364) (lf 3219847) (lf 145136138895364) (lf 145136138895364)) (node (lf 855780147877691534) (lf 963882480913006668) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 8254783496) (lf 51132995510293) (lf 51132995510293)) (node (lf 131407344877742) (lf 1071986464089030764) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675923) (lf 954857684640227372) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 116558836432926) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 1107970730014720014) (lf 761931) (lf 761931)) (node (lf 7047159865) (lf 1107967979624333334) (lf 7047159865) (lf 7047159865))) (node (node (lf 14497022102) (lf 14227767363) (lf 14497022102) (lf 14497022102)) (node (lf 16980091053) (lf 105564793733166) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942040) (lf 1098968479434702884) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440927) (lf 9076870031144286797860) (lf 3440927) (lf 3440927))) (node (node (lf 15503515783) (lf 1008911879311720512) (lf 15503515783) (lf 15503515783)) (node (lf 15571026116) (lf 116561118134336) (lf 15571026116) (lf 15571026116)) (node (lf 16040911047) (lf 1107986673805738040) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 1153052362329145452) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 1135030261064368224) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 131955086458956) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 1130538759554515012) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 123154966773827) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 6715389548831227346974) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 135250333057032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753663541480) (lf 891795194289242120) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12147990677) (lf 954870335466537012) (lf 12147990677) (lf 12147990677)) (node (lf 12953526453) (lf 7822239236948668891180) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 747682760361295894) (lf 2056395) (lf 2056395)) (node (lf 139104664527037) (lf 140749836845088) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614550798350) (lf 131951865495664) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11806208975238779568160) (lf 8855301945472603127860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 1130537658029604902) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 140753461166128) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 864785696924631084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61029271330887) (lf 131955623329876) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057823949) (lf 138004279394384) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7527046286980775231620) (lf 131951865233475) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025301) (lf 7527082316872943042590) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 1044920335097200652) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 828739301008605196) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447049751) (lf 1080969474624847936) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 954857684640317484) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 90170355646496) (lf 14832803997) (lf 14832803997)) (node (lf 3195139) (lf 747687701318516772) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 918828891647868972) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 864791189248278582) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 138004279394352) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 9076861041537218084932) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 954863187030343734) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916691) (lf 85221546491912) (lf 14295916691) (lf 14295916691)) (node (lf 61029808201775) (lf 1108004265991782488) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 6420178585566483398790) (lf 13087522846) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 30239992635415) (lf 7822338308443889827870) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509781) (lf 882790748645785614) (lf 123709622509781) (lf 123709622509781)) (node (lf 1112522164304265398) (lf 9076626824669780443150) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488007) (lf 13691805772) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389140541) (lf 98967723868206) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 828752501791981604) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 891802891542118436) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499013) (lf 954862086713409588) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 8265060184905422045248) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 101165472284728) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 9076843038133824847960) (lf 3522881) (lf 3522881)))) (node (node (node (lf 17716813828) (lf 3441021) (lf 17716813828) (lf 17716813828)) (node (lf 35737416622125) (lf 116558702215246) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632852) (lf 107762541953032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 1108015258624950299) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 1135001675037114412) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 123155906297886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 738675560972320788) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 7305658333195195957270) (lf 1024123) (lf 1024123))) (node (node (lf 221203) (lf 1080987063388209187) (lf 221203) (lf 221203)) (node (lf 4362592303) (lf 954858784151945262) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 137999849750566) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211553) (lf 1153051258119880742) (lf 3211553) (lf 3211553))) (node (node (lf 8486322024707295297670) (lf 112159850348620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214667) (lf 123158187999296) (lf 5302214667) (lf 5302214667)) (node (lf 15503777959) (lf 891820486613844036) (lf 15503777959) (lf 15503777959)) (node (lf 3457357) (lf 1153055660998295662) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 16912613500) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 1135024762163740750) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792478765) (lf 1044943975603830854) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95117487743109) (lf 1335440) (lf 95117487743109) (lf 95117487743109)) (node (lf 29140480991253) (lf 7895981169550786134046) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 698136016963354636) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 90165322481672) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670933) (lf 12080144436) (lf 14295670933) (lf 14295670933)) (node (lf 499739) (lf 864785691690139692) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 1130504671606538262) (lf 6510321749) (lf 6510321749)) (node (lf 141304224686305) (lf 130849266335776) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 855771350710796430) (lf 783713206245113886) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 9298077846437966217268) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 140754334040102) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 1062950674377605176) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 1080958479038808108) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 131955757547606) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 138004682096720) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43432789794827) (lf 1597596) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424759972) (lf 98966650126366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 1130534357749841932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 8707836057283482812428) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10256777044239291965446) (lf 12885450816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564827) (lf 11543363628) (lf 1564827) (lf 1564827)) (node (lf 9298167940976408625308) (lf 108862053597216) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3449251) (lf 891802890870849572) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 1080958478233501740) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 112162400469046) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443580645) (lf 138004682096688) (lf 16443580645) (lf 16443580645)) (node (lf 3277113) (lf 9076870049835984470086) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 105563585888320) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 85222217662472) (lf 1744981) (lf 1744981)) (node (lf 13503521126143398363182) (lf 1130533264412213352) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 783713206245908614) (lf 819749694678155308) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104730989123407855638) (lf 112160789856286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 972862741193359374) (lf 15101272279) (lf 15101272279)) (node (lf 7986913369) (lf 9076897040647423164430) (lf 7986913369) (lf 7986913369))) (node (node (lf 12416376981) (lf 131954482479182) (lf 12416376981) (lf 12416376981)) (node (lf 12953559221) (lf 8855256906177794457646) (lf 12953559221) (lf 12953559221)) (node (lf 53332287299617) (lf 90165322481691) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522835) (lf 1071946878650286116) (lf 3522835) (lf 3522835))) (node (node (lf 30239724199943) (lf 918834389206007862) (lf 30239724199943) (lf 30239724199943)) (node (lf 14564253893) (lf 954868679756595264) (lf 14564253893) (lf 14564253893)) (node (lf 7986798663) (lf 1044936279022436408) (lf 7986798663) (lf 7986798663)) (node (lf 3227973) (lf 9076897081329353392216) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474381430828) (lf 1278030) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 119311307530437) (lf 10402529288) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129722695761) (lf 1099009161364930670) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 864786796906020910) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 6715398563727063498796) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 828747553519894548) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 140747555078166) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 1135039058432458864) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 7896161322331974303790) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 1130511269750145062) (lf 827459) (lf 827459)) (node (lf 3227941) (lf 140749836845104) (lf 3227941) (lf 3227941))) (node (node (lf 15637880997) (lf 13691387980) (lf 15637880997) (lf 15637880997)) (node (lf 1679437) (lf 963882476215320652) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 138001863278660) (lf 16175145191) (lf 16175145191)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p32651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x452624d86d4a28f20c43c651458b36199a8a1c5ed0db645062cd866ea27f42d4422513d84ae078a89dc6472273166c35e5137874e0a0c13f867704363d747b2870f0c8e192c2cd83ff0d7a117c1de4469874e16dc23483c0898f07ac0f384c6a26b0f841f284c79eae3a7c02880750e9e1f2c3f78e9f00a20ea47ac913507ae177c26351359eb21274263cf630da61a7c3768f60898b131428484c6a267136c22984c2a2631a7c2e585a4a25f11ac1e0512d85ba0b1a895c5df094a0f5a894c84900e60bf6418874c85f70bec19d82fca15706cc85542938d7a0a4c32742c7836a0b1a893c78b0ebb218c3ae5125836a078c891d0d900e50b1e2ec805903c90b0e163833305854486295854f0ae1447e0a585530985447608c8537092d446e1ab835306aa2c3a362c3790a8e427a360c52b09c615c2327c6c50b1a1b02325c64f0b16192a88cc52f0e3e15d288bc8790f2f217c3cb51158d5a1abc5f651138e5215da3cdc87d20461f643cd51118416098a887c5cf03b5120e241851aa21b183c333510b8d3e1afa884c69f0b961afa883c52f0e5144161c4838b03ed440e1c382f4a203168c01250ff8f96212a0e3c1b3006208bc0e350fd80fe02ca87dc0f721f301fc01250f7a08e1b0a36cc69f0d851b5636a85950db143d619e82468af30ebc295852d079d15de2bc84ff0aed1ee643487b8831b05ec0c650f38aa215c2878c07f0161036603f80d8a1df06ec1088024a1db0f54864d0c900e943ae02890cca1d30b4c0f250e787060e6a7d8c5e307ab0ea41ea4fa59f621bac3748fa49f633ec43778fdea1cb0ea402e83d6a1c70a3c1a74fa18dc21b7c7d050e1866e0d2412250df837217c42d250dd836a0b7403690db83ca4366335874493b31d1403849d7a1b2276435589d6a1b31ab43578a0ca1af01c43bec77d21ab21bc3a347a990c61ea2869c5fb03c6434633588448f4b21b43d250c7a17e431c03850cfa16a2012866c3a907aa432e03890c98fca431e4368744a18b1b7472450c388e6430643b880f90d2203a344c6f70d111a962d286ff0d4a146a85fc3a9036a1e1c3f281e50d9a0f5a85ec4e30e6142ee1bb839490cf21dc379873f8e7e219a85cc5230e0942de1d383bea16b21b43f250b38a0e146420f50af8366071a383c6f70e0d42b613786688e0b1bdc38242ad83d219a211ec23d0d1a17143878727208e0ab280bc6ff21590ab627186bc847b1a342e2870f0c8e1914394872706c214b48578571047a143428780df208e405c81f86bf055a0d3a858c3a70b5a0efa857c72906c2037c8239017207e083c35f82b5048942b6350851aa1570a842d78035039142a635d8718834f0fc4290840e8173052c2a981a6816b02d400880b88cdb0e24336509fa13e1592853c5330786107a852c17506fe030c0cb508586ee4212851c35d0c4e1c2a850c567213f0e6484ec83910761f520d1c17d0345426e29486210d114266255909790361dba38dc5390e350e9637e87190e361a7c2e285a487470e9419883a28e73003439c8736a12b18541fe509380ce0ec425e85f307b9423e25e908ea12316bc0e3508f85e61e12846c5f321171a7c17486d6a1130a5c1a75087851e0bda842c35707311efe42b87bea1070ebc0db8045004910662e38419079d1d8e437876290a721b44294ceb99d6339c28d47e190621f82840c86f0ef91e1634f86d68e7b1cf43c2408583020212410c857104141e60e680248ed741e43b547718e821dc283fc60f0cc941f60dc81f6a00714c4801507b86da062a3fdc7fb20f321fc41941138246044c012411d821e047401250778b361afa83ac20f04e5062e29b818aa0e714cc24a507187620f72837d0610acd41b61d8906b8bee0f7282dc17b20b541a60dc85f703ed1d664318758a0cf0d941d0505982f64162832c87f0ff51d9642b8764909f218c42747b38d3e1af23a1c7430f65418e37e871a902f21bc3ee47ff90fe205a3a0c7410ffd1e4e43a8792a0c321cc41a505f902e21fc438505d8c120fba40dc73f1035207640e883b0f7541460bd9050a0b714ec82cc3630319415e3f088310f05401629d9004a0a314f482850558fba21bc423505382fa060406c505186e20632827c6ad06b61c22826c60f0c8d412e1078270a093162436950478b2a166c33250458b12162c33250438c3a40e2820c5ed0da521763a0885ca07f0d841cd503d86360e6a81dc1bb037a0d3a81cc20f049540de37e836f0c861c7281ac375203540ce80f8396a063407c1ca502f83960d9c122502d8f9e1ebe43a87aea0570c0c14482a8a053133c2268476a04f11342555025879a0092811c6230469408637b83070d5a0e54383901f90e61f3a80ec369022e3ff280dc28905bd4066189816e907f047c0b8466d82fa05240d1466b90da1e1a06fc66b0b2619b206ec0dd0032037a3ebc7430fad1e8e3a187a28e6b1cd441f85868f3f217c3cf501787061ca23cec87f0f39405607b8024834b05f40d2485b88a6125a344c6890e16216c439c87510e5404e3e6901190fe1daa3b9c83b0ee5403e043824aa01b0ccc17b500b89de10f2804c31506be0e6a803c367048d40160bd80ad20070db40c65001888a15142b34fff8b36162c1b8853d1ffa062c38e81170d85062e0bd811903153ff60bd818a8ad705d42a38379032915a62b584eb0ad1) (ReplayFast.packedGroup 6 0xb240f382f31dea02fc0778ee50912182c7b242859eba16cc7aa83e10af63d5c02882850b6317ac2f38f391ec645548b490c6850b01447ae85b31eaa16c47b083e51eb201dc3a787cb0fde452c7b1869f0afe15ec3a7874d0f9620c43f7878d07ae457424d849f050a3ce232cc86f1082161a30ac70f217a1af225ac13f00dd0ae624882b70d8500167ad80050cb20ae47b184b51ea207f479c81b5009e1784005c00b0e9a20c43c681e30c2a093c2f48f4104ae44347af4eb3836a013c6b1c5e121d112d61f18f5905721b9c7b1407780ea000403b42b987c63d6415c8f39009e002c3a3886f0fba358c7a88009801212d215cc46707c63d647598001009a01dc77a8747097a0bcc43787dd05713ace1f18f5900161d1c43787dd1ac716f43768f651ec2182c22f83e11eaa357e1d3802f07811856345861490b31a2c2f286688d371a2c83f46599eb6196400244c780ea1d3c3e587ef0d36131c0fb469ba2963d8c2f583a905e63bd424f83d70bb63d7c345860f03ce19a232ccf5700a219647a881fd1e7206d42f1885922da078c164869b22d245542f38f650d22454430a469b8bc606d4028885903c6093c1d4807121d61d1c3a7874510de1f2c43688410fde42fc7b185e722ba166c34d85870caa3d7c430c68b0cd1216602891530f0d196602883a922c63d648b480710e8e1d3c3a6874510de1f2c418886d10821fbc3c686591e7206d42f18fb122da078c85f82c91ec6179c8ae869b0b0e19547af868b22a1196602891631eb245a4038874d10621eac3e0874f0f961fbc3a3886f0fba0ea42de81b90bd61964164830503ee093c7a0827f0506086c33883e51eaa0efc1ff86490b36183c7af85db07ae1b348af8f628cb345a41d485bd091e0f947aa83c1077e117c1ff86591ec61b847b08f650e1e1a7689c86448cb33d048b483a90b7a0f947aa83c108be3d943058f610d5e45aa305c69f0e1e1af2247c6911ec90a1636b82f31de900167ad828507c63d640028f39009e123c7a8800b0e8e21bc3ee860b07c23d541d3802f078211ac0048ee51ec60b740af8ef48c2b3d7c12b8f4080130e9c004400b801601c2305c04f036a1d1c3a6886f10621f743c681e50b0a17847b183e11eaa002601783c108d211ac0048f61056e3b92247c3e31eb2013c03a874710de1f743a688310f1a013c3738f651ec6123c16482d1057212f477a448f836a07940f085dd049e3d7c34780de800b0014233c1fd1ea100167ae80051e820f847aa802f00ee1d1c3a6886f10621eac3ee83a722690ae62f486d707c21a7c7aa80f11ec104fe86a87dc81e7060c09440f1805e11a2004c02f078211a422f8f610b7e1b62002c2c907c63d640dc85e907621b9c3768f651ec63d8417982ed05e216fc34f8ef50b4a01347a080750e8e1d3c3a2886f0f9621b442087dd10b21d9c0028585001204f4759800b805e12d2004c69f1aca35840778ee5091e41c425b84b90a3618641a782b90e261afa002c60b1ec63d8434f85bf1eca17a46b28d6120e2126c25b84b9027e04f4004800501de03cc0788ee5091e146c30a8f5f001619dc6b185870d3a2184434882908ce1962247c48f0e221af2233cd631abe15341f08f5507820efc233840309f93ace26783c1096b0f847aa42859eba3d6c7ab83a900a245348b480710e9e1d343e588310fde1e3425a82c922da3ce41428f5105ce0b947b1912b1de90a167ad805122d201c43a688310f1a12d4164916d1e720a142ed8f5f22c23d92142c0511eb645a4038874f0f961fbc1d482851dea44ac3a688310f1a12d4164916d1e721f043a3886f0fba0f5c24d8f631eb617ac16483a91e823acc7b091738d3e1b42759ceb322d745c41844eb38d5e0f048ad428580a245a4038874d10621e3425a82c922da3ce43d587c122d63d8c2ef86e121d63d847b28f410bd60b240a48f0707220c2414e81e722e63d7c33b8439050a3b3411680e100fe3aca8b9c5bf0d1e19a48b7c59b027145b60da85e303c912d6028916900e21d3c3e587ef075212d477a912b1ec645bc79c85e322d912d63a688310f561d1c43787dd0e8a21b425a81631ea11d463a8807c896b0ea425a8f630bbe42fc79c8f41226b45c42f581b91e8207dc127828304fe189489a83bf1ea945c61c88f068273139c36140bf827200340c88079017e0384766516f8bd63d948af916f0bb63d7c3479046a2df0ea48b6d14907ad45ae17984b5896a1b528b4c02f22b5459e2f2866ea2b70f947aa50db836a0b4486d8074a29b3d5c7ae8f5922c63d448a681fd1e7145367ac8f5700a20ea42f1915522b63d048b18f5105d2179c2f181b500a201d43a6914d10621e340f182571ebe1a3c7b2516584aa078a8b1c05107521b9c37680751eca3d8c7b0874f0e9a179c34f87cb10621fbc3c6915d1e72457c1798ef5093e0f5c2ed8f5f22c31a3c0f380dea2bf0ea436b904109363d7c2ed83d6a2bb0ea40da85e303ca0f5c164849b0dad456e77a9159893e432686483d6a2af093c070514d8bc606d41d487470e9e1d3443787cb106221043f7878d07ae078c24d824f229945567ab8f5900a23d8c864914aa2a721b43a28074a2a3178c0da83a920821b542cd849b0cce0f5c127914f8fda451c0f1514d8dae166c34d86690b0e18347af5143849e10e48a18f5ea2970ea42ef849d07ad)) (q (ReplayFast.packedGroup 6 0x1d4643a87508fe721d43f947c790fe1f1a3dac87f0f69202643188088ef3218c3bc475790de1d5a006c86d0019161e421858689fb20bc27e4825905213f23e4c82b09f91f1e41284fc8f8b20b427e475f904e13f2197c7c9065d1d563e3832e8ea71f1419740f58ebe03d203ec75500f91cce3a9807c801b1ccc006473b8e76003289dc70f0b8a44ea8a7c5e300ba448621883d48f8305ec3e04f0780ae3c1a26bc4d72241453602e916ca20b06e4882510f836e443a0e3c5b5038d3ec602e8fb0817305f405c50958766425238dc6fd0e3542962a690a4a07f0e0c81f4419875e1062801c17b200503f60bf80fc843306ec10c43fd87660ff22b5c1a90ad5061e0bd8186831305ec0c4418f82f6063a0edc1b703b50f3e1d783ce8c371c0430d47198dfa1c6214dc1bd053511761da845c834305f40d0419f82fa067a38ec6fd0e3941a60349068a06f14e481b514784d6037a8a2c141004945063388664a11b15f432d424d897a4232124c249066a093289cc4fd065e44e4416513f806e3d6289ec60f0c8944e641d87c88113086c044478f8f961e3a897c5ed2282410286ac5ed0da1434e1649148a19306d412b867b21a541b686885faa0d7008406d4f63a27e17ea7b0c4731ebf20d4406c8751019182e2e5860b0e1e117c884829d02113d661d385ad225d3d461d48f589e8317d417387849d3f01a4836448da28a1b42241c48d09050f061d383c083cb06d40f24717836a176438b448f836a3c1c12f914e800b00147a043bf8b8a182a002cf511d3e0efc7af80050bf2123c1014f5780860092247c0051ec6126c8648f57091e17dc00286e91ac23d82247d06b000900260268f650012123a864c0050752175c02890c88f0f451c3c3506b85ce3d8e3718f629ebf3d7c1d880050bf2080c034906a9ecb00ac0394f5f800a0efc2658f5d8bf20fb27acc49f07ad3d4600283bf0dde3d427aac1b522790efe1df8f589deb1764420484b80c641c23eec5ad0ba619ec2fd42b98b960ae21eec5f50da10efe00285f904120efc0b18ef4877f3a7c02680050bf2080c86a83b100d217dc1ef8f55074e16b401780730e8e1d3c43787cb0fba212c1df83ff1eba3d8c25883dc9ebb00141ef8f550b5a17542fd86dd0ce21a0433d8f651ec23d747af85c521ff183c3878644a1ab3a7c02680050bf208241018f570752175c3f2912b07ae3d8c24d91369eb743fc3a744b98d0217ea005c4b900151d363a6828110621eaa79cc533092d2136437884c8eb721b43ad485590c6215225bc22d0b66102c25b4ecd8f4a0a0242bc0e1049e0a023e1c02101c11da6116840b0119185643f87c3065d00263b488570e9500167ad80050c2a43540318ecd1d3e019c77a80691e7201247a083e31eb23b9403b82dd0e8e1d347b1886f10621f743c688410af6002286ac06700d23a7c02480631d9a3ce47a88ef505a23d04772c1b504aa01dc86c81e08c2b3d6c30a80048c2f185c3344841836a459230acf571d3e185402490d502c6053c0a6815f1eb23b94015806f0e9e1f2c3f7914b108143567ab91391e723a7c30a80491dea435474f8f570bc60ea48ac8f588fcb1f948a3c86d22871d1403b50d5a2d201cc0b28ee522d23bd42f183a90e8e1d3c3a6886f0f9620c43ee87ef0f1a44ac1eb8f630936179c8b682c90f0a3d841f290d51ea944e60fe8614a26f0b9c36a51358b7a43a6307868b0c913c1e2ed843907a918567ab80491e0e019402f814f029a3ce47a88e9f1d9a43a47ac86151ec6178c0da80770e9e1d343e588310fde1e347d8914303c543a62f19169224a09547a04f079e0e3d5a86ac5b708e20f02783cef51d3e3d4402490bd1e72018474f80770e92218c3bc8f411d9a3d447838193217f0e440d550bd8bc6436a6b2c2d122d9358e1648d618d3e1b4a002c0051d3d185602e861490831b547b1475d818e1d743f447c18a6e06223d2c7a50f0d1d9e01b846b01de0f0409e87db0e6f21b43b345818b0215ec38bc2d103c918568a580bf0b6306d46b144b78c1a18a2247c0ef0279119e01d901485e3165c2cc8024850b0ea416e912b22da02fe8a387ec801712dc28d40059eb6002c002407580a2452a005c5810af60a1403a800b017e3d8c03a83e31eb207f43738f5085db1a8c1a740bf8af60a1403a8581017e002e79c804f001502fe1428077091e1d1c43787dd0372169c14280750bd20ec46b28d6107c23d5401785b71ec21a7c2d28613017e1b4c0fbc2ed05e20d3a05fc5a70afe1c5c35f86bd06ce117c32583ff077901d62bd8f5700a216c47ab807522aa0144142916900e202fc79c87371e8102fe8ad8f4100a245a403881fd1ea206e43a688310f561d1c43787dd050a169c2db8f61017e07dc127848f22e244dc83f8f5e817f3d04028916900e21d3441887c10e8e21bc3ee8285091e07f47a89169059216dc7b085a70afe3d9438780bf0b3619141ff83bd08be193c8b8829d061102fe38786bf0c2a0a741c6830880eb3d5c14280bf08ce3ce40288f4100ea1cde2c0857b0e9a20c43c681e3049e095c7af84c78d164432233c46703723d647ab8051098d02fe02882850afe15ec8b490eb00e21d1c3a7874d0e8a21bc3e5883110da1cdc3f7878d0ece0f5c24d80bf1e72457434f8840817f45a405f88419ec216dc8ad40bf8b4e16042bf869f0dae) (ReplayFast.packedGroup 6 0x3aa47db802f0be239f473c81c9053a1abc7f8864f0e220fbc83884ad212b020484a51e183063f8c3478ff4a3bf41c4259918ea3bb1d1485a90cca3b71ea414051d98bae00b4890c5af237d086610c834ea19b44847e54fed805e01ca30dc0df0305162e2cd858b0d85060e7f681831fc6186c76090cd1ed63e448d0c5af0ba619ec8d091aca3a300a48c5c04b00e143368e88fdb23ae0bf4424861b1d823fb40c18fe30ba63aa47e590cd23163eea8e8d1d70e8a19ac7f68ea923a23dd402782671f2147460c191d11fc5475e03b8ea8895f00a42e98679237d12b625784ad0a35042608481c88c373fb40c18fe30ba63aa430d8f6b0b5e3e4433d91cca3ab0ffc85b461b8c363eec7f681831fc6174c7548fcb1f2219e403b82fd1092431c7db91d7009e47528ebcfed03063f8c33c85d31d5201dc17e8849218e3edc3a2866b04ce47567ba91d387be3f6c8e8c6ef03f23eb28e7c3df1fb547362fd91c99092463617e80768c373aa40288fed03063f8c2e9861b004e00fc7db85ad231a46fe89485faa31b060c7f1918d1fd9186e30d8fcaa31b19ec7c847e98922463230dcea900a23fb40c18fe30ba619e42178f630c360f542d385ad0b5600ac3f48fb71fe23ba4404849108920ffc1e7461b9d523fb40c18fe30ba6186a7b1c5d30cf210bc7b151b78b76465a0c1cfed03063eec7c891b71eea3e847e551b79fda060c7dd85db1d5207ec7b5802d21d610bc7e5465d878242dc292844d08cf10443fb87c8830719747548183000201340278f011eea01dc3a383e1102e3edc8828fcb0372018c1d891c1236e3b04774807f08cd060e7f68f911d52060c774802b00da1d1433582671eea1d1c40b83e11f6e44148dbcea9005616ec8cb91b683073aa40c1802f07c23eda0c1cf911fda19747e5806307623aa403887470e8a1d2440b866b0f5220241338f75037246fc760807f0076060c01280f71e0146fe1f08fb7238244160fd8f6a830704ac7f68f9104ce3dd40dc865d00c617a41d8807f0076060c83e8025052a07f417c910501c13d5609e849b20e1099e2ee8f54830700ec7c88fed0cba3f2c33e8e7d1cf2093c140821b2392060c13391be8307060c01d807f00c60ec481d91cb821600928e4c07f1f9602dc1ff844b1e52157c8db465d8cba3b728a1c227011919767548fed0cba00bc7db9143216a3c1c8e1c3e11f75197e15191c28cbb3aa40258f91238e1d147f682592392214c7e5867d0cba160c32f51c99fda10d47e551c780e23aa28e2c5bb216d46ee2ee80292375470e2dc81c8a38316ec895461b885e43aa1fcc3f90c351d9614782f882131d9408451bf9eea17740f151bd8bba013c8ddc25f224946e686c81e2a36f0f8c7ed51b59f960f8c20391731fb546ce2ed90cd80a200a421790cca363012c8658f06a35f1a142fd4f639ec60f528d6c031044e42ba8d5c037054207228d4c05905a207928d3c80f1049469627f84c28843029c210485b823e216a8d1c14501f946368c68fdaa343420442385faa33f14242b8519d807216ec8cb82a123371f8c39e81c883630e440d8519980ba178c7aa519788d60f028cacfad05423ba28c9c6851f951e061b0839b067a092a3b2c7650f01464608b83690a763ff28c7c6ef1fb543462ec90d0a31b1ba47f8518b87be3edc7e58679218d109e3db82de8843108428184269f43178c02e8257085e3e828b9c03722e5462613585f120f9415682a90a8a30f016c7a8518586220e6a8c1c5650ebe20d23aec0571e0e09643ae51818d0a19e47a4517f851e0af28bec265069d433e86783d4a2f712441e7517984b227228bbc4010f8d45d620290b0a2e711ac1de5171866a06328b6c5c7079d426e2f7907080ab015484d516b9e9e3d1c11e8f4aa1a33bd434290d0a2d314b420e51658c1e20ea867d0cf089142a601990a8a2c71a7c86a51618b6e0f028afcf4309423d327ffc2551ffd45761b18ffca2b70e140cf4b5996f204dc5ac51598bce45ca8aac29501f9454e2bd90b6a2a3142c2b851318aa206821fdc3fb010935766ad8d5d0a3544ae20390b6a0ab415486350d1a1a2431a893d0c70b5a00dc4238817078143762eb83d49deb015477a50c98bb2078a863c5ad0bf53da6342867d1ed102fe05f914ca153101c8584fa19f423ec2851c0930049426e8a785e304aa3e82848d04721a9413e2a881a4a06b179483f50238a6206227ffc0c7224e078a7d0c7ef0f1e078a6b2c05d22b921fe2f090c690eb013486e46c583521b12437c6f7213521b62ec90c8897316a425c448d8bda1232247c5db091d08f6307823c90d31c047ff486386ba408a42fc04b1de912de33b84b69087013c420458180b2160241dc3af22610a1602e828490730ea4895483180ba3592417c6dd1f4120b60d9909090571bdc85148298dfa42a20d3c441034d065e0ba81968e1b1bdc38641c5836607120e4c1b303910ef61d383bc904f0c0481a419982ea06620cac175032907860da81e087af0ea41eb41e3836a078a3ecc6f7209d1c2637b870887a70ea41e9470b8dee1c2a07ac7d901e901f63ec807c8f7b1f643de47758fb21dd23e2c83b0f891cce41d8732902720ec41c48019076204a3fcc83b10011f2e41d87f88e9f1f2c3a7473b90621cea3f6c8310fd91fde42f87f68f6321a43d8475f90ea1d7a3a9c8750ea5))) (q (q (ReplayFast.packedGroup 6 0x1d1485a83d70022128c33583d50a920bf442487490ef21d1c3ab83a901e602ec0c186511cee39ec0da914d06f60b5c09b8131001a08347c881ad00fb0fdc03e8733100613f4197843d0aba0e3c0d740119e5203cc7f185d71d520b8c7b591c70e8a42d41eb849b1e0219ac0088f75229a0b24864824f0f7e064402f87470eae1d8c3a4877905fa21241848fad02be3ba47c881ad1d821f0c03f908302c63edc38b8fda8f8719ac86482511e02175c85a914d01e63eb40af8ee906f606d41ea83a9017639dc076800d07ee1ccc3dd82df051204123dfc05f0f8605720d6cfe30bae0b8c7b581ab035a09ec13b85fb218e02442d58fb709a20ffc7f88fdb090a3fd2184c2ff040d0046079805f05c63dac8e3874b0f7e1d243bc87470eae060c8c4826b03f23e447d680110042054c070401185c63dac7f186eb1fe2173416480f300be0f44794839106120a740088ec100fe022684183e880230e440d5819101c2004403c808903b51f262d7802d0e8e1d14840866b105a0724864835904161d523cfc02d21ae4252171cea905c63eec0288fe31f22464c8ec42e3837e03cc0c185ef00c641c43cf8ec100fe0824101918904d61f2417180e10aa6068a3e4d18904d6056c070479f9fc6060c07980631d5200b40df8f91212a0824101878323120bf41728071009a3c023aac5d9009e43240f2828906f6098c3cf87548f5b17642d791ae8f2300bc3a0c4b508d11c5e0158f65027e3d62238c03d01d50bbe238916083631d043e440f383623aa476e804b219a3edc01780710e8a19ac0798f7505de3dac0ff917c85df3aa48668fb7005e3b7402580710e8e205c0d882ef02ca3f6c234879102be3c0417f908101fe03cc7ba8e771cf642bc0e483591f22087477282d705b618543d682a883633eb47548edd009643347db802f00e21d1433580f31eea06c478088310e2e3eec7f183e302dd06c67d68ea91dba012c8668fb7005e01c43a4877905de05847948fdb103a06c47c851c38b361b0a40ec55f1f951e467548edd009643347db802f00e21d1433580f31eea15ec40e425d825a1ce212dc5af005a176402587470e8a4204335882d0392217c86481e505120d6412d825d0c2a1e4411a518f8e9e01da866d1d701e63dd47548edd0e8a19ac866917d9fc6217c7c850cd8e8a42d40798f751dba43347e551058e9e01ba867c02b232d43368a791c2903b21047c8461785420712177cee905de3f8c30b8f908e2712cc8384711903a12aa30bc0f31eea3aa40158edd094f012c1e2d1231de90bbe7c88edd01e63dd4754802b009601b43a38745102e19ac420857b0bc63eec1f18fdb07c2465c7db42658b720a9403681078efa0722079c1071fc63aa476e804b01e63c041328fb707ca0f8403b8fdb1f763f2c3a2849f086242d41e942659d5200bc76e804b00de1d243bc826485d703a405a42659f22041c7f180f31e023b74794819303560e440fe8fac81e7041c7f18ea91dba3e440c185f10372012c73e8e7900ca07f47d682eb20fa07ec127826904ca3dac016806d0e8e1d2440b90810f52197c7f885bf05de0a741508ee901ee3ca41c8827f0386089c76083c51f6e0f0422f80f3069e0fee351829a878b00ec1d78491004a0f3c04d812885d7041c7f18edd05d64414177cea9009600b403687470e8a420485a81c90af616ec7db83e1219a3eea175c2eb05de0f140c185f11cfa39e41fd834f04ca185a1fdc1431d52041c7f18edd0096129c1fd8fb7005e01b43a388171d5200bc1e085bb22090fee19a829d020e3f8c0fe8fad00ca06e41d785c103f63dac15182a11fe23ba4021849107f5129e19a829d0286041c7f181fd1f5a01947548edd1f2206e4025845f094e3edc1d785c103f63dac1508ee900860fee079802507f60f3a253c45f053a050c75481fd1f5a00bc0368747210207ec7b582a10b763ba48d68ec101e700ec0794107820e060c2f887111f7601a42fc9071091713841f744819032129a083c7111f760f147548edd1f22012c8e781831d52433c038874721021bbc3748fad1fe207e47b585af0392425414e8ec1007e45f4774918f08be122c2408107030617c403483b1037239f473c8712a31f172c87b517da08e0ae2867cea9005a474a388cea90bae3b7402591dd23ad0f167548edd009619c48f08711078a3eec8ec8f6b03f23eb48c78ea9009647647b585d722fa0ffc7e58431219d45f67548ff5090e3f2c7748431005643aa1e2c711239e0f1438891e31d8200fc0c185f100d20ebc0dc8ea91cfa39e48eb87470dde1ba47d68ff103f2172c7b583cf005a117c245848109223ba4083871381da03bc0128f010102146c25dc4bb20e1041e3b18106878b060c2f887110bf23aa473e8e790d320f0c1e283df1fb6475c3a390810dde1ba47d68ff103f23dac01685af03920a7432786c30e26166c351866f04d245f28f1c7111f223aa401480710e8e420484a91d3a3a63daa84ac5af23593fd62e78045079d1c463388ea91f6e00bc2d680710e8e0bf440b8763210221241e090b7218e0ffc2eb8fbb1f9612b48548ec0895b060c2f880691fea117c7db85ad1d5200bc2fc91e31ed607e47d686ef0dd63f6c2568ff08a7f0e0480444ad830639f473c907109ba12cc7809095095a1c4429f864f030a0a7477480ef0209478e0c1806908be) (ReplayFast.packedGroup 6 0x14f48f952378a7a48da191c3070645492e1aa8277249549563968ff2a4a717340ed523b8a7a48ea928c1e90401493e18981ed0401493608c87c0a43b0da490e482b8a423ca4415524b841608d2924c44d0f8d491e0f382faa48b405c22e524382321252230c4610f8d49060a7816ea47f170c0ed4fbb860e3eea91ec531203948ee08b9236a4730294828523786e23ff291ac0a5031148ce2a784df0ae148c6356862723ea408443888770c2a1ec410e522f81863b52916c28921f148562979214a4570e0c1385229810e061a913c5230fb1489622d80fca4470e0c81e506386ca418a910c20b0186098a8f3d1e710ed487e39383a2a43b045c0c3521b81861df6131877d087948661c19008a42f1c8c38c9063238717148e18648a42b1c8c83152138a521c2a908c2b70d7d483e0439208a41b104427b8560a4170cac153520981fe061a903c1e704e148161448303054d480e2f68666a4031c841d151ff8a3e134c2b051fd8b9a172438e51fb814a416a8fcc4d308ed47de1058279046947d631385290e1947ce1b89062a3d314a4415432586e2062a191c6af06aa47a43e78395064a0c8c11a82a90f621e528f4c7930f5e47a28f8c31304010876195821d054d47be07f8474a3db0fc420851eb863205c28f4c23506560aa28f3c80f08ed47960f891028c5f18e431785a4a30b0e048c251e385120c0c85f4f5986de3d628f0c06702dd477e2968570a3af027c8eb51dd83960af28ebc0950049474e14782c0a39f029c3218f90a3971f1c4078401880211ca8e3c7c510f546d68188708a3530a2435890bea32b407c38547678ece10328c9c0a701d545f61f8840ca2c314c48018ffd007602648e550bf86b642fa87cc37d0a9604dc366819905be1ee63dc876e9eb314bc7ac50f586da43d222bc45701f93d6638f8f58a1ef1c7c2bb50f58a621c5a866c54d0186066285fc2a90f6221dc3845015822e0b027f8c1cb1fc61c3c1234fe383960afa73bc3611ced3f6e22984c09f97028c8284fbb8d5e1bca7dbc0a3030d3eb61f8843c9f2345442114f75823e0b027b5c06100493d6631e90629e5321ec780c8130ac13bde31f8ee9814e092a772c5270fb13b7615b864e9d8315443364ea989a215a2750d0170d853a5e43987d89d2b43d41cd4e7d8a4e1aac3844e7b901e11ca73bc38307412076298915c8fd3142424947c3851218523d1c31b07451df63d188028ecf1f2c43d473387fa146a38bc0a30319186e12282130c8916062e286bf0b3619122bfc1e704dd1576298818c873f0e04188839e895b12b42ae805d00b63a522aec4ad1d42016474b44ad809a013c0288ef685b7013c25641ad8b7646b20c2d1ab03071df403b413b807604a40bd81850a3503ce02f90148023475c00881ad07c23eec3a2866b05b604ec0798183049e09ac7ba82e38bc6078a16dc0110c12186a106c7c7101611ea0d6cf911f6e06b47dd8ea9005e0044304813b01e6060c73b8e7b041a3dac2dd82e31e0215743a38745102e420433590b5216e0f0485781c90a4a0d6410e8fcb0802451c7ba85e3229a3ec41eb82db0512152422691388abb04ec8e344ad8bc6112e86583d6871f435c8d642e3841a3dac7db81ad07ce16ec754802f027601c43a39081039205840b19194841b3edc0d68fbb1d5200bc008813b01e607ec0ff91c71eea3eb43a287490bc619ac85a87792352078c0f283d71e02093c164849b0f7e064485f8f28835b3aa401780110276060c2f280f30762018c1f191c720e23f6c7e587470e8a126c40b90810cd61cdc2348ff1035a3dac1068f0105c63b0420391b5077a3ba422f8041057603dc327905102510b8e00881fb1eea06dc754802f027603cc01e807f004a03dc0aa8ee901c2465c127857b03c5083600881ff1f5a07ec7ba81b71d5200bc1d3813b01e616041688767216e04f4774840701da010487c8ec0835b3aa40178fdb08d23fc400886090c0e060c2dd81c907820a7422f90f68277060c00885e501e63aa4024804d009e01447808f751f7609ac834815120e100460c18ea91fc60b8c7b580110092013402780511e023dd47dd81f90be2477c7d640119f2200447dd8fe3035a3ba47e58ea90056471c17e88490e8e42043b188170d0a04ec1ef8fb70b5a42dc1e090a9218e0ffc76085d9095a3dd209dcfe300223eec0d68ee91f961a141718f6b030617bc07980631d5200ac8e382fd10921d1439b866b0e8e41c424d8fdb07de1bbc7d681f91eea06d42ec90c90bf6093c2bf820d1e0203bc09d8739032201e4070420d828a052c1069082853703e414d41ad80223eec0c185ef01e6018c83884e107de0b8c7b58fe3071e3fd41ff81ac871f060c07980630bde41c427087e8835b3aa40c180f300c63f8c2f780770e9220247e5907109c23f6c7c88f292326157c22540119d520f440088027005e00ac0148fb71dd23b040d6816507d906b61718f6b01e6060c73e8e79040e018403f85cf075e06dc01280f9021a043c0ed8ff5047e08e4053834f04da036a008cfe305c63dac8e387450e9219ac3d48011025606b48648f7503f23e447d686eb1fe217340b38f2900820aec1c881db043609fa184c061231106b612782e31ed6471c3a4877901e63ca40d68f7500c207e47c88fad072206ac0c880e1041b03740d7c07f01d506b67f185d7238e)) (q (ReplayFast.packedGroup 6 0x32c48ba8907a31e1f8a25bc4b7084a241c65785ef03aa14640bf85070302108c6588683235a420c0208cad2282328483883e324f232d42358cc90d1e30128d6c42519621a0c0ea8027250a32942da91ad0efe1e0c3d482fd0502093c94f918b193d241e21281d5004e01440388747102e42044838ca50b6a46b2483c02702fe06048418906a35b4a148578ca4a31b01440c0817d01c209ac6538b158bc64a624a6c0510d0216a48df4425884a08b40ea8027129a10248a08e35008a1a0400290950efe1e0c3d482fd0502093c94f918b19b9253628c8507084608b419b834904961da2473c04f0bb24a623b4c0eb136d10960ea8027084a16d494680270b6a46b43bf8759045a0e3c003808d081245041f08e1a884b08b419b8349049614640bf850703021da48418425228221360bd8a388ed308b419b834904961464283876908460014341860916611e9e25a90b68ed31024002460d830205f413580e0896f183412781d50ed2323462b8677045a0a043d3884d210212dc0e38c77008a31923b4c60d049e07540138769250a239c2da90af0efe1ea414086770d0638f23b4c349067e183413881d5066e092c28c817f0a0e06048418425030205fc841824f004e1da458a8677030205fc84180710e8e1d2440b87a912992c5665e8e0d045a102c0e881e703f22c1458a83031bcd1da60c0817f2106001c03b87470e92205c3ab87a9231a32f43b48e0ca31b19dc4a6c281045a241e65685b3228242da473d2851ada19dc14087aba31a1eaa46dc54724c518363069285030205f407083370692092c0bd80e31315230e02782669157174c2fd485184b20a023d2c0e119d5183619b8349049614640bf817b0a0e060484184250c1a383465e840b045a28e2306c1d50cee06040bf9083004e1834116885118ee22ac6be82570bba013c14087a503c522ae0c0817f210607ec70285d31153472425c4851881616cc25b8851114f1f8485b460d8cee18340c0817f210632b462b85b3114e329c0fd8cb70ba64a0a453c18102fa095c2ee804f03c61e2c42a865b01c2327c21a8cb083ab0cdc1a4824b0a3205fc19f85070302075445381b7037e420c4a68025084a22a4455822d251232f4653928704e219dc12b8cb70c12241a455c3b1069205ec19f8cbb1cde382471188c304e2364412b88aa9187176c01981fb1916397402880710cf63d6c86348a9866e0d2412588a7030205fc0db802502f622a2453c1d5066e0d24125817f067e060494e88a7250a239c4618271037200941d79141075e32ec9498e0891874a140bf818111b64a8c4618e6f1ad6095c6c881b925220092461c8db030205f4070817f03024a840dc8025075e230a951c8db030205f465e825901c2327a942d2a3250a32ea453d29d03aa0cdc1a4824b0a3205fc19f8507030210941d78025037209c494f92a111b64a8c4538cbaa547089c1168d6aa5434a8412c82551b254a8628c850f0a0e1454668825719d54a7e0c0817d01c14a760ea83370692092c28c817f067e141c0c0817d1b7232a46de8d53253a08bc21283af004a06e41388d7511b6097c0708cd283ab0cdc1a4824b0a32141c0ea8db919522534211929d9aa608bc47384091b5925366548db902fe06040db9083004a36941d8840b0b6600cc6d490b70fc631b43a7928e914f329c64f8ca504aa08a446d41d583aa14640bf85070302229c114822d194a06dc8418025084a0ec48a08cb10d06253494dc60907d14a660c0817d01c2093c89248a783aa0cdc1a4824b0a32141c45384252282239a94ac379072d239e0bf818111ca239c0125141a28210242028caca28332c42058dfa918705f447588e71186030c66b840b193d229e19b8349049605fc0c083af004a05ec45341d5866e0d24125914102fe060465d9295004a06dc6b5822711d20cdc1a4824b0a32141c0ea842311c907562cf85990b4605fc0c081d511e6110c71c529787c2080a94ac3370692092c8a08cbb1b220ec4711805d0bc60ebc7048033030205f464580710e8a19ac420928b83c6455c67251418a3205fc2838181037217c401283af07621674212928b197638247118033252a35ac0fd8c8b1cba01442eb85ad00e20bf442491410bf54a561d78e09044e239c949c4071c714a461d78e090b7600cc1d88e23251a322a947c05100e14a2e2838519075e109494485070a320ebc212822911ce4a2c656840519614a2e1d7928aa51b01441c7528987620ebc944822d11ce4a2e20584091bf54a266568caf194a16cc0fd8c57196e00bc0288681237f175c8df5287997a32ec2d483370692092c654817f067e0604653827104ae236c1148ca5036e00941d88caf00ba21b246dc17f0302236c46c8024a50b08a46525283a39a315a414c53506d620a2940c1e70626081a93fc11f0c6f0c640b641d58c12080c0db802503aa1692316c62d0c6e169293ec52320661c2a93dd051007648da0acc15502b2009293cc45309b2125293bc2bb24a549d610a8272a4e70ebc1d9841ca3db14848f652718d6a1ae42d2415b8712154c0ad81a2a4df16542c486c2a4db0fbc1f385e920e149ae1c48149033d49a62a9814b0341499e2a9814b034549961c48157033d15a63b58568a4c7065c930c76b0ac9497e26d9242a4bb151c569525b83da0bea92cc61107f9495e1b88718a3e7) (ReplayFast.packedGroup 6 0x1c3c0c0817f210649e470a86e51b9e0ad4941c4e70c9d49e627383bea42347243ee90c70ba217547488e82a3b319c481283b1005205fc0c0860f0d1a17bc03b874705fa205c4248d73036e172484191d90b4a386485490c705de1754720869f1c8d47660bf8181036e420c01280411a0e42a468043a58ce232d4658918f076246fc65285af005a01dc3a382fd102e420442481c90f5a329c0dc83a507be32b21d2c671053a329401685af066e141c1e087dd218e117c3578cbd0ba21754660860f0d1a182c1d2864ea37f463c1d8817f030206dc2e49083004a32b40138041194201dc3a382fd102e212417787dd218e330465e85d50bb2183c6628ca70d3e437a8c7c17f030232bc8c785d700a2420c656802f235b44a4863518f994a32bc8a0c05123b1440603d90ff88721d726f5cdeb18ee0f346418c57006231fc34290550ba217542eb8c9718f63a4625890709bd7315c0188007069205fc19b8181210609146328227234232343078deb0d1a326a743c4b11e8137ae2e383af02fe06043248c7f0d0a23cc602c3c700490f360188007069205fc19b8181180a0f3462b8c770b8e420c1228c652342323430786e91926326c387868d0c8d1d8e2f7907e879b00c42658007069205fc19b81810dde1ba43718e872106091430583cd198237ac6b7879f2342013c0258e7f1b2a33b417391888c1733146b8879f2342013c0258e831b32183467743cd830205fc84183af0c160efc6648d730f3e468402783cc8c1706040bf90830c1633248128d728c17124434f818102fe420c2e38337068a1c3c35f82bd1d2219c434690ff00ee174c28c850f0a0e14543a382fd0ec621242fd85af194a001467b80292366182c6ae80ef0be6345425e908aa1ff32f46b6902583064252748c5c7075e05fc0c086470c96167c8124e878a0e14546e78e111c3238542e283bf0d3e1c3c90884949b9b37342f885ed1b31373674185f51b2530161db85f913b3132c1f747df80a20f5a3d3c2bb02511b6636c907f1cfd1b662e283cd1d0643fc74843cd8b8a1a7c1df8e871b3a0f2630790de808f38b471883bf1c5100c60188db5008e0f243778da0879300c402383c9099605fc0c083cd075e0ec41f543cd804a00c43ef43c9808e00c46da8007079a35d43d390e9004e31b403b86d90e8e369484085c7079244021e6c5d921d2132c1a483370a0e14543718dc713b217ec33886e91b8237342e2869f0e1e0efc35f8127056a125412283cd0c95276642482fd00ee31b23d3c6e31b8d1b660fc80771aa61d1c40b908108d20f040e48dc108be0a742e286d8896f0b9c3694047806236d425b90e90f4e009c6d8800718da27640388c05008e3682874c5ad0b5e36940228d52808f1d1c8408817004e43a46e3888f22023694023804119fa0bbc6e0869f056a1b0a023c165008d440601380450086354c67e81c9053a0a9436c8dc0911f420440b802708be0f046d280451aa6223c0e450e985fa21243a38817004e17542fd86710dba37046e690ab08be12141e08da4a1571c3c1a483372276193c0eb8244980b1d1c8408817004e30146d285ad0782117c85586e51b8d42ae3758dc1077e3732602c0450086354c8558cfc93b305fc0be8051009e01346d48d751a3612cc0ae82f305ca371c3728da08f4f12dc0138db11952001c2e385c90b8a36946e080471aa61e9c3c1865f02ca36823d3c7e10f4d254e3878dcc914f05fc0c085a12201223e243848519fa0a946e044b7806206040bf84b7004a1f7e0db81b9040512de01883af038b0ec41f44031995214640bf8507030207140188025075e36946d6841f080e03ac4474031806236c465485190a0e36b41f28da5083e101c4a94031995206dc6a98031066e0d24122859f0372001c2de86090c9242cc94b8da918da014425b89d88f4f47046d644b7837235d402e85e302fe05f433590b5230e0f5c68d849b02ba0b248a642f182fe0604178440b84e203820e2c40b1b6207146d28ca918da36b420384b719fa241c8b944b7804e01046a989072381102e0e2800719520d2419b84b7008231b412287a7081636f23d3c5bd0a32141c345860f0ed3107c32444b7838a001c2de84b70d16183c85980470eb3073432444b7995236f4636840b9b5a46cc1f18da8838b001c6548349066e011412281c483ab05fc19f834502fa05740b182f6838b31b42de83c707c236b46d491b321d236f2003c1d5038a36e465480071b4a31b40228d530306071a003c1c5195236e40ea85b3081631b401390b70fbe1f8c3ac874f00de001c0454425914e1e0a1e5c04d0f4d07162128c8b084a07540e28e091976009c1e58d6b008212dc72e876911ce301473748e7a53e09ac4738d90980b19ec2e990551c711da621281d5038a38240138cbb079635ac02084b71cba33948e88747102e42a471c44b79c120f2c6b580770e8e1d1440b866b0ed2301471184b7030205f42f18843251530161f18d0d1c12394494991728ed3013c25bc1fb1b210f2e0d687830fc2470471c41c5997601149428c8b008a35ac01383cb079201dc3a38745210242d485781c5212a16e414e8e5d1ce60f841f28e231ca201d4361869f1cf1023603d808c884b109462b822d066e0d2412585190a0e108c63f840988121da2212c1d5084a12dc65b91ad004e05fc0c09083195a)))) (q (q (q (ReplayFast.packedGroup 6 0xb94215cd51229e178c94c8cce85cb0ebc0bf818103723012167d1b3102e086c014851902fe143c28385150302420c20f91351c1a42dc2bd90eb086233ac94c81fb1b2508ae113821b0a3205fc28381811ab6420c20f91351c4a099c0fd8d80843f00c41d28009011201440278d8103f6356a093c02900dd02260bf8181196e049c1138088824f32dc6438e351c3e05fc0c08127011302246b44127824e0144014818102fa46cc038838f1cc21d1c2bd8757011a338494c80e104d63632093c051005205fc0c0817d080e38148418d69044e01c41c787490af61ea487584310886215c6704009874a00c40bf818107621d640dc8025004e049c65b8c871c6a11a4730867d043e420c0218d691a12089c1ef8e4d00ee1d1c3a490810f52185c1408ddf049e41a416482e505ce34ac73484a10011087e01883a5024e38d42348e610cfa321c6288cb7030205fc1d887590372009401385f702e6381420390571ad20104684884d0456087c5988d2b009a2c3403787470e92205c40481f9077a11246ef846f08ca10cc21582cf059a44e2598c18102fe0ec40dc8025004e32dc71a90571ad2010468484070bee01dc3a3881722e61c4c7264b0d809a03bc03787450e6e3d52426c031074a1d640938cb71c6a3814203818102fe0ec40dc8025004e415c6b48b0d0a32141c20f884c961b06040bf83b1037241e2234c031074a049c71a8cb7030205fc1d887590372009401380070a32141c586841f1c0a415c6b4860f0b9207342344b0d800e183c1d28127030205fc1d88759037200941a483370b8e420c12283c708d319243468e6c824f1d640038349066e16f4093860f0d1607ec122864907c242ca093c75903fa0f840c0817f07621d640dc80250062001c1f18b0d024e1a446648e5b00ee1d1c8c788171c9638646b98407008245cc689412780622c341f08759024e332403b8747210238640d681fb1ae5049e58683e30a32141c1f0841f030205fc1d887590372009401380070a2a2cc46568cb500ee1d1c40b846919821c3c8558581024e1252598cb0d07c21d640188b311bf601dc3a39081035a07ec0024b31961a0f8c28c850707c2107c0c0817f07621d640dc8025004e001c5988dcf00ee1d1c84081fb06920cdc1228d590c96197c3878e10966300c41a48337080e2dcc729867d03f609146b3822716612dce203802700622dcc33e80770e8e205c8e091731ada01046874b73800e00c41a4833703f60914598864b044e1c3c6ab86ed1add2c361f185190a0e0f8420f80070eb20d2419b8c7319061da464d86ed192607ec38782450c950a8662d8337068a07f463982bd05422c343b4c69119351d668b780070b7a0ec428c817f0a0e06045b9860f0d161da40db9083004a107c3ac4769800e45bc5b9868b0c1e16f428c8349066e141c12283e10ed12dce93c8c6718fe45bc0188349067e09c464682570cfa0f8463f8c570a32141c20f8c77080e18245b95279806245bc00385bd076214641a4817f066e141c0c09291194e013c93c841f139a01c43a2866b04ce4a4c65e529d8086341a948c03122de001c2de83b10a320d240bf83370a0e060493c841f25224a4e307868b0c9209140db9078a52300a41d8817f03024a1c0db802500824a4402780710e8e1d1440b866b04ce38f47068d0f080e45cc1f18e52a5234a1c0c0817f076206dc01280411b0a35f467c840700ee1d1c40b9173251b0f8c6c4528780524a1c6c28d7d1aa2415e0d6905723814a1e014804f00e21d1c3a290810cd6099c6b681ad1c1949e61f0916f874a00c40bf8181196e321c71a8d8d22de38148418202a2df013c014840700e21d1c3a288170cd642dc2bd884303c645bc6705211809e448c13351d9994e364c6c0910119a146fe138929e939b00a40178cac935f26bc4e689b504f227c24e6c27704f626fa4d7c9af237e273283bd0770c8d46fe13e89c4a343176c875518f8e8e42040d68e18a31316ec1c75025805a00a46524e91808249da719c66b108633826f5c051219601d2036c74700d9182e72987dd1c010f36335885e874b00c46f583cd000e0e9465a8cb10d0a463c8df8ca50b5e01dc17e88490bf617442ea8e910c150e9681292790a32141c0c0817f204a420c20f80070b9206dc1d283b1004a38cc3078758a2df093c94f4e33830205fc81290830bf20fbc01883cd1bd640947198685030205fc0db83b1004a14642839083083e0e9400392111c1a47242e985fb0b5638442e481d1039a45bc3244e33830205fc8418e331c7a37ec33d9210a04b00c46f59025006200141e68d671bd646848c480770e8e205c8549286a34300a40c0817d0bae0144875879f000a46cc8d043a5806237ac1e68007030205f433883a50052476493c91890bae01448a090eb000a10bc8d0c4311ada333c94c80e104d635428c4c5f90a32143c28385151aba1e7c8d0804f009601347128d8119b6349c8c4928b85ca0822944cdf52282356293cc5f902fe060404451d99bd6001c01883cd074a17e40bf818123b249e46b3908307dd49e63cf91a1009e012c7298d890c1a337a8ecc00700620f346f583a50ce240948ec92791ada00142e99055250f0f7c6ac52798bf2001c0188deb079a0e948ec86970ce205fc0c09083242238342e991c90bf616ac93c8e10a50b166c3265279800e) (ReplayFast.packedGroup 6 0x9ec1cd8b12838f002463683a518b20184204840b0092322c62b822d08de018c63d8c670bc631940e3877b0cd6078c12780df0e9b1a3c64d446f98ce31b464686770849102e636840b08de323433e8c7e88df102420586712069102e2048009074a31640318c7b00c2319c02f8c5f18ae31b4287833f068a1454237822718ca07fc63982f505a21d34345840b1906130424f8bc68e9b319c6368349067e323413882570ed22d7a237c40900120e9462c805f18be0184633806318f631b4024850f0a2a109464685e50d16183c2058c830982127c50880cf10c1109612b8ecd04cd102e63f840900120e9462c805f18be0184633806318f6315c63685190a0e0a147d08c97191a179c345860f07ca31dc20f840713f6033c334440980120e9462c806318f6018463385e300be317c62b8c6d00920074643840b04ae323463f8685050a415464b8c770bda1024307883b192616ac8d788450cd642d48a690d307ad102663f8c6d18ae14641a483370a0e092c6458423045a1022205cc5900c231b4643820718b20184633804900c631ec2f181e30f161ea42128c8b0f12420484a8c650b92003c205821b08670c640ed440b98b20184633804900c631ec2f181e30f161ea4140868518fd0e9600483a518f6019c62f8c6d00d2319c12a833f01760d24137840a884b08b43408280874b00241d2806518be02ec0be8c7f01ce10c44d2819318c5102e05d817d01c6318c0c9899e874b319c0048c6d0bc6315c03d80491ffe10c463f42e5893e0b6a019c4070066089c2dd8425215d0b3e6fa842f1c190a8628c850f0a0e145465782271ab908ae67082551b19087e3078858811b10c4667408986920cfc8df403188620954480400980620d2419f818102fa00240468e1b043e38f404482711b0a038412b80e719ba10e44e44089811a31fc0048e1b00a2102c0188cb1074a02240bf8181037208ac00281fd1bae0a8401283af231237ea150c051044e01c41c787470b7642046fd8617253908ae01883a5001207ec044421f800e183c01883a50012022434585e50cd2023463f8e1b00a2102c1a4833f043e09bc58a8d84843f001c01883a5001202241a48337043e07ec122421fa26a0b94859408d8542102c0468031074a002404480070456087c2378407195e0b3c219446f9bea014421784311c1a335c307868b0bca19a41358b151af9087e04682a1081608ac221803107fe0e940048089000e14641a4817f066e143c28385150302420c1229135086611bc6ae8e25044e1eac10f446f8a32143c2838515030205f4028842f086235b4675822701c201c4127874c886711bc657440b82fe06048129083139908ae1508009045632bc0188007074a022487585d10bb61a6c65e422b854202341ff8031074a00240448007080e102c6fa822b00620e940048089011a101c2058759054237d400387a50d1610ca3d2c337069209140db817f0302257c83c4759800e00c4338867d206a3832205c2a1005200c404683ff074a00240448007069205fc19b817b0302420c12291350c1229ec33e8d6d1c4a0144875857b071d0a8604683ff00620e940048089000e0d240bf83370302315c63d840718ee420c1228c65226a089c646867d085e1da459d408d800e00c41d28009011205fc0c0808d18ae0a84632908318ee102c215c5e50d35102e63d8033030205f4646867d085e176c880842b18b2201c40280e1102e214c127908d216d0a8619b8349037e09140468c570062089c00383a50012022428c817f02f60a8462d840b226a42cc1728043214e04a418c8200881731ec0bf8181191a10bc59488e911d63d5c85942a1866e0d240df824518ae00c4113800918f60e940448007067e06040be80ff0eb2323433e842f13720a8420580e68eb30cdc1a481bf048a315c0188227000e0e9400480890b7a14640bf81810c1e1a2c89a864721660ebc85383e5078e320c01288ed08da326c3878c92843f06040be867d10a20a048ab8cda811b00c41d280090112023410f8cae88df10bc65e421f80a200c40bf8181043e329484189cd195a01c43a38749102e202485b842b0af632f487582cf8862463464f421f80a2001c0188349066e06fc016824500e21d1c3a28749102e42d440491c5195a10ac65e913505ca329c8a785e32532327a046c031074a002404480070a320d2419b8507005202340df9057048a087c20f8df5045744d4219421f843e023419b8349037e09140bd8a39075e0cdc1a481bf048a05fc0c083c7004a03ac440408d80620e940048089000e14641a483370a1e141c28a808d048a35740288029236601c46b68745226a42d485982e50455023610f80290062001c1d28009011214640bf85070302420c20f82cf03f607fc6c08dd3009e01c43a387450e921d5c33587a9011a099c23742cf8052014486580510a32141c0c0817f2106107c10f802900620e940048089000e0b3c03891b30e8e1d243ab87a9011a11be0fd81b702fe0604234860f0d16179489a8669039a072c127802512260c1c13f42cf80520b3a234c5190692143c19f85070a2a06040be82710f4910ce8d98e0c885719f42178448859f01440fd81ff1af2453c2f1929919a908ae028842a843f01dc3a290b50cd61d1c0188227043600a400383a50012022410f822b23660b3c6b691352166)) (q (ReplayFast.packedGroup 6 0x175c004804900e21d1433590eb086236b42eb90eb08623bd46c241ad801201246da8cb719c200a403887450cd606b469580651b1a0a862f18842835b001c6da8ce1196e00248808e61025a04ac03585f1035a093c73681ef8c1e1a3433341ad809200a403887450eb601ec48980c6811b04b4004804906920cfc81280710e8e42040d6808d03d209ba0d6ce1f1b520a844168d5a811b002410181ef0092409409680710e8a42d40d685d721d602344ca914112b61e7c33d8cbc811b001c30786690ce245040468004835b002410181ef00ca0124812800700e21d1485a8747210200746da8d69196e338469581ad071e440441c8e050b72398473489a5a2ca39924cacccf1e0e35b24adcda919a636d46de85d3079b10e4875412d801201a409682028457177413381e304be334a0f0cd8d1b261f746be412d801201a4103833f00c60d2413780e712b6018c0338069009204b465b8d2b19c2363411581e0825b0124034806700c6031409692a113920f346688ce7193e00a490843cd80ee10d43a283cd1b25031666e8d291962361403b802900f60954062412d803a001c30785c9003e17bc2d2806300ce01a40248685025a33446668c9f0bb200a4038874505fa19ac424912d0bf633bc4c8c5ab0d3e33b2096c0690a1e141c03b87470e8a205c3358ef5194e42a46be8d3907be04b24adc33f0012018c1a4806904de019c00e80071aea334c6da8ca91a3636b42ec8029237a47446de87470e8a0bf430785ef102e19ac42490a9225a36946e3883b1b8216ac2fd86710ccd24c6837870a922710c471a4901a3b235d2476c4910dd235ba475c4e120e123a62f8910c91cf05440b5487596b22aaa42bc3370a0e192c32485c50e311e9e0bf81810b3a167c0124007800e38e21d2c4910f4d04262dc82a50211078601491d100f603160628744815f178443a403184aa0b448c590d903c1001e1d28031000e32ec1a48337048e03a405747c982fe06040dc8069004912be01d80b6884716ec01c840ba1ae42ba1d2cdb90062001c65d8519069205fc19b817b0a0e060412383a51916102c0318423016e009420e81b91b22013c0188d6b005a01c41f082fd1cba21243d644238816018c0188d6b000e32ec645802d007e00ec7048d0d0b7601dc3a382fd102e21248678e5107c6397447387dd1cdd102e0188d6b000e32ec1a48337048e322c1d2817f0302388c2058d9103720184012803f007638241f48d0d0b7606140fe8de28817001c65d834900620cdc1238c8b1ad600b428c817b0a0e060402e85e3253201c4007874505fa02dc33590b51092107442b87ad1cb902be28c817b0a0e060405a80af007e10721d2c17b0a0e060400b9273016d00c60038cbb02fe06040db803d081636441d29083004a38241d88e2300ba178c0188c8b005e4a62018c0071976060401e817f074a36e40db80250762388c2058d9106920cfc672826f00610e961d28d2f0f9236e21d2c423081604ac1d284af19c90e966dc8c8b081636442118e23050a39e403b840b1b22108c7118fa11cde17b41d285e300921d1417e866b216a21240f283d710ae0b2424d8e5d0f0a1a142fd85ab1ce50e962118049081636e43e48c8b074a07fc1f447c98846388c2058d9100be015467244af817601aa211c0490816364403180671916339469784231c1200bc6dc825521a201c472e87450cd6078416881ff1bc5108e0338063191601246728d2f081636440038cbb007a0f8472e85d921b6378c6dc825510be1a143c5878d0f520bf41408071043600ac88782b31a19102e205804900c201a46728c8b1c4610c40fd8e5d0bae43b2205c0071976060401e817f210606dc01283b103f60fa2003c0870816339447484af1916102c672808708463974003804f03ba018c02f81ff0749108e6458029009e01c43a38817095e102c67285190a0e021c211817f030217e48548e0921063fd4031858589ce0fb2257cc8b0052102c62981731ad6161472e85af11d6364402784af00e21e7c3e448eb881633940438061000d16162058ce5010e1614474cd9100c200222c2cd6b0b0a3824645804f0052102c67280710e8a19ac85a885782fa0f841f28e231ca2178c8a68f5107ae078c1648d2f0936093c3df4585991600a482b8db88817322c05d808702f6102c00480e700d2215c711440b80f6012c6c8840b1a5e00a48e88745018a09546dc440b9b2200a402591d10e8e1d1440b90b5229e388c2c2866b03ca0b2420545858af6176472e83e122563822205c745216a012c05d808702fe143c283817d229e388c033815d096612f400885b11bc603946a2812d8ae20c6c20540c5836a1d6c33581e303c203142c2812d001923262ec912090b309544e3485788622642429c063253d21462d485fa909b0184070440b82f605f4205817b1319201e6d68e3d04ce3612402cdad085e36a23e9d013072d1eae0be80eb01b91e962378789886a10c4712477b919224c40d4895a8eb31e5c3e9474d886a32f2237c5190a1e141c28a8cdd19d610bc66d440b931206a44ca44099eb612e21d2cd911a5e388c85e8de2838f00240248c6d18ae0e9462c80610812102c645822d08de1d3400483a518b20184633805f18be10240e381ff18e60b4462b8c6d0816322c11683370692092c1a2833f05ea26cc0678aff1632) (ReplayFast.packedGroup 6 0x19e4105825b0ea910ce6ac8d531aa216b434285d90bf5060e0d9800107620074003817f03021f240c183ff083610cc32d80710e8e1d1440b866b0db242c46ac8d7d036e217c01280630f55196e0bf81810092013c01281b71aa110ce00083b10f9206fc1014183800206cc00e817b030202dc10d8433030620b2219c007030205ec05b824307621f246a98d510d0a013c2ec80710e8a0bf4335884910be43248638432836700041d8801d000e05ec0c08027005e00b401587c90366171c20d83cf016e0f7c1218d6711da33da219c7ab049e214a0d9cd591a02172412181db0566081a000c01d000e0004307865b0366009c017802d005610cc0bd8181016e090c6ac8cf70b8e0f3c24383ec8df3256c4c841b38df61be4043800702f6060470d805100e21d1c40b90810e6a02dc10d8243105a06cc4cb473587fe42c44ad46fb8df21bec84083e9000e14640bd850f0a0e14540c085c708360f3c05b83ed090a086c121882d1aba35bc02885d70b5601c47ad91ae8df3001c307800f007e00f442a86f907fe028439a8817216237d44ad8d59138f1a148a04855807a00fc00780870a32143c28385150436027c39a8817210220b46ae81b31ab11cd6036818102fa0144027804b1b02336c13580d68df300f401d803f010e1be437dc74700ed1be600390810df234049448d590ce216bc0e48649054a171470846f9a102205c00385ad0782117c0d98d051ab60bbc0e48e29053a171403b86c30c920bf434f8671109238b42ea90c6836716b41d3817300a2175c03890eb0e8a0bf485a884907ae284437c86fb189606cc39a465b800e05ec0c08da900a2175c04680710e8e0bf440b90811092196c36c80b7007e00ec8748da519fa17ec1e082ef0ce2117c6e0913b10ad1b661ff841b2162369232dc0070436090c4168d52811b05ec0c0865a8003007404681b90db2000442a8e250ba619ec4e391c90fb9271e003817f030237d41d7803f004a15f4024912090ab021c003817302f6060402885d721d601c43a3874505fa205c84090b510920f5c4e38c55147228447068855083620b457fc21b016d28462a485d70b5a46bc50890b6947331542a485d7010e05cc01f803d1c1a35b42d691c5235e28461f8865c938f001c33d842f0fba45044cb803f007a4a224cbc95b02f606044c8c0b7048600124adc41b1bf500060dc800702fe06040008027000600bc016802b10aa19ec2be90ff0f56018401283af2512340412192771c2216ac7b18dfa8afb14640bd850f0a0e14540c08d5d0afa37d242ac17b030238342be8d6c8f5705ec0c08cd70afa333a36cc08d003a001c0bd81811b5236f42eb82cf12b6196e013865a859f36a40dc8061035a05fc0c08027005e00941d78da4811b0074003817b0302023402785d9059e36a46de848f19a611a440290eb0cb700bc0168da51aa615f620d8243016d11a6027800f004e4a62167c08d009e00740438173059e31542be800f004e00f40388d6d04b611a22bec2cf1c4a001c0bd81811c7a1a148a08d6d048602dc219c41b07d10b3e2ec804f000e05ec0c082570cf6099c43684250f161e342be85ad0436215417e865b00e2009c05b841b059e37ea046c01d000e35d46c08d9300a219ec8a08d510b92090c01e820703b60ad46ca8d850b563d8a00ec08d003a04b20d6c80521d504b60048349067e018413887aa803b0074003860f0012023402f8061025a10cc0d68e1f1b1a34ac14292031cd106b63c3812d011a007421980070c1e002402f8061221a480c0d68d811a4e44b471641ad8012023402f8061009206b436c802900e21d1485a87890d0a361469482851c8d1e2668d88391b8d10ce00480610092093c06784331c3e36043c390c8886700240248433196e363401485e3224910ce004804902f610cc3c390c91aea1a144cb443399623614014912321910076003860f0012023402f8061025a01243c4801d0b1a10ca489c5ab0bf510ce004808d00c204b410183e900120234030812d001e001c1f6820709ce3fd431f8432803b0024096801d003e001c2d285c707d11e2633885ed0db2387c6578d811a4e38b4014912322591b660d680290db2363469582851cd11b662e8914100e21d1417e90b5109217ec86385ab0db2345c43f8d348db3174441c91871ae2366472b8e151d12436c2428def056a49ba0d6cca3194e0a14662408d825a0024024808d1c3e36a466d8caf00f647443a2866b0eb63bd46c081ad018e096436c8e24835b336c6d48caf23a21d143358ef51b0206b436cc009000e17c40f4910d0d1a38c20d6ccdb0f12386a046c08d025a002402481ad0bae244c4e3802900e243ac3a3874505fa205c85a8849142211bc0248065199a20e46778cd30bae001c2e4801f0ca2183c36c90df132246ba508c00900ca10c421c8d290db3175c02483d70936007441c86d903ba37340038dfb1c7a391c307883b1c821bac89b8dd68db307746e685d7000e007c2d690c7216e0f0433883ff08be1b640fc8a108db3373400386eb0db12846338907f1bcd271e2eb8c9f00ee1d1485a83d5086232c2489c913005232a464f8ca700aa32c2489c33f069209bc004806b0092001c28c850f0a0e145403887450cd6244c6698cd104ce33ac4e38cef0bda07bc67849c780e21d143358deb0b62337c0b18cd49227))) (q (q (ReplayFast.packedGroup 6 0x201424d869f1b7a422c30790df040107760ee806319a60cfc1d880150f920d241378d75009e00042f48007045632a48dd84688457077419f83b1002a1f241a4806304de35d402780010bd2001c04680730e8a19ac1158469898e36f20eec3b1002a1f246ba804f0002001c0bf817b03020024012808d07c206dc6d28d53036716ec0d9401d87fe2bfa00ac00f001200ec00a8cfd007a354c01f8da5000200746d481dd03fa36848ce83e31b61077600a801d1b52003c004803f1b4a00f46a985bb007633f401380011aea013c0388747102e0f8c8678db0827317a434d401d801e002401d801519fa00f46a9803f1b4a009c003800100a216046d081fd085635d46de8089091e334a00ac00f001200f401d803f004e000400a801d03ba04e40fe846900a2182c30b86f900e616043a290b513291be670691b119ad185e00780090076009c68791b11995182e6f391b119a9160686b825a88d337d46828d5b030a374a1eac7470e8a420485a83d50af6176c8578d6c8273003c004803f002a0f9c000801d001e002401e803b030205f482980e1013e02843048138879b10bc8d04139800e16f4324864b0b3607f419b8345057a439c09c84e90e5d04e619b850702721c620eec001003a17ac0c1c69b000d007600e8015000e0004215800f1b02009c6c980890bb60f34668401d802a001c000842b03ba009c0078089002e336c66e8fa119cd005e02781dd00e21d1433590b504ce201c8a78e24802b003c0048001003a0f8c02785e9007a00ec01f8027002a003c00b80070b7a060c2348cf700e2108c3a387450436205c33591c504ce0ffc89a8d0e88d3013c01e8027000e01c43a38745102e19ac1338469219e42dc6b38e5307fe108c10d913488d300f4003857b0b76078c6b68283849e131a132c5bd066e0d1434f86c30da60c3415e4183809e001c6808d591eca484413287451c1a3844335860f0b4a1a7c70a85e110864a6466b401d8002003c004803d003a0f8c01f8027030607f414180770e8e205c84084691b9e46dc6ab4469801e002401f803b007a0cdc1a282bd0a2a141c24a8027000e11a46ac82ef22e635bc1ff8d730d221c3c2c04469800e096c30b865f0436384470c83c58d2244ea141ce011ace376c0c2c5bb0309096e2dd91aa830700040078009003a00ec0c181fd19fd060e0078009007a00ec67b803f1a0216ec68380270002001c03b87470e92205c84087a9238a42bc1ff821b226a003c004803b1a1e19f41a4833f030609cc6658259086a18245bd4183830205f4070824f19ea0e44141401d8002003c004803d007600fc0138d7d19f235442dd80770e8e205c8cb928c800300740008db50306381401783c51b1a182c70f825b0bc6013c03884691c661d1212dc001078a3634027801d1b6a060c702802f000e096c0388d690e8e172412181db102e081c15982b51a120bbc732460b80020f146c6804f003a36d40c18e05005e001c0bd81810c16003c031825b19c201c46b487470e8a090c40b866b016e21041ff91528c170ec4000801d02fe06043058d690db306dc01e80248c1700741e280011b1a36d402781831c0a00bc03887450cd6099c73085ef0e8e205c2dd825b007634248cb88eb1c990f16000801d1b6a060c70283c507621f2401d803d1a1235a42dd81850c16377c0268d2b02c601dc7268747102e433a305c001003a36d40c18e05078a0ec43e4803d1ad216ec01d8d09005e001c0bd807108461d1c10d8817210242dc1e082ef03920ffc22f8e65053a02d42e286c30c9e166c387864900d21a5c219c60d01d10f160c183e885d710c4875425b830638140f0c5bb005e05ec0c081b380e2108c3a3821b102e475405b4183800e05fc0bd8181075e171c01f841b079e02dc10d82431ad200b40c18d8d03721f240128e1f00920184032807119c234ac3a38745210242d48578f07107216e47308e691b9a26920c1c02d009e01c43a38745210219ac857857b0b72210c0f18e6519c2093c242885307d9000600e800702f606040c18001004e00bc01686f88003060c000801d0366078412d83b10f9200fc6fd41e1809201a40f041b3830600040d982eb009207860318dad03c23612175c1b30306096e6c2804f1b5a176494c81e1878a33720d9c00107621f2400e803d239201a40c1800702f601dc3a3881721021cd40d9860d000a20b410d82ea836736b43ee8e3c8307000400e81b30306003c01f803b007a078412d86850866183436c85ad23921f748638d6d1a1e17540c28e831bce241c3ee82ef227e39fc743860a8db335642d78e0d0cb7174c8e644338d0a00fc01e803b0762001c32d8d591a02335c2d7804b00e21d1c17e9081109207242fd82a50baa174c7088e150866383232dc685007a00ec1d8800702f6241c85883ff01d202d410d80770e8e0bf48408849105a1f748638cf70baa0bbc6b68d711ade10ce307869f0b8a437a12dc18321d2007401e8d53007e36940d9803b19fa001c1f780770e8e205c840888f05de07246e0829d12a6193a0f0c077003a060c01e803b007e00540d98001010e0bf4424843303c2013c12d41e185fa21243a388170762001c6ba8d7d03c233e4342860f0bde0bbc8638d950baa17146cc869f0b49096e2d7874721020724416835905fa21243a2866b02e61eb446490c9189a) (ReplayFast.packedGroup 6 0x31dc00381fb18ca16f4639801d19361c3c01887e30e7a005c12d821b18b612241e24031807216ec8e283c107fe117c34e401d98e6325c3708c92802f00e42dd90ae802b31ec63f8c8d1f42319a000c017011a0054000817f066e06040be8031003a386c02381b903f6356c01681831c4a19f403d8df503c20124025802519b603840fe8d3f21ce374c1c88609127101ee0dc800702fe05ec0c083af0836009405b804900c2086c0388cdb0e9209648ed4047802e00740188015000e00040bd81811b02013c03d81bf048615f40ff80b7005e374c1ff80710e8e1d1440b866b077a42dc2d8845f0b6e011a03dc01d002e3604027808d000e00046ad802d00e21d14335812c803b00c40468015000205fc0bd850f0a0e06041d887c907c20314012807b026200746fd8d3b07c601f4700401d87621f240c0817f004a06dc00e817b0a1e141c0be802f00e21d1c3a488170f524a6442983e30af6093c2b890b707fe02dc10d842304fe0a040028d37071a110c3bd401d803a35f2098c17b0a1e141c0278d851a720f8c6c4807d8ae2157c45a407b876200543e4807b009e012c668407b867e0ec400a87c9069209bc046818102fe031401281b70f4e00c4000800707c217a4430807a803b05ec0c08d5100fa007421140c58062000400383e1076200543e4808d069205ec19f81810092019c031826f018a4a8403d824303fe02dc1ff8173005e01c43a38745102e19ac1de90b70262117c2bd83c503c636720b9cd211afa38346e785dd21b504c601790b70af616dc0f18d94818b17a4263407b818a01ec6fd8807005e448a062c17b030235b4706802d036501ee0bd81810cfa01ec10d80b707fe01f4133878b0f1a202417e844900e210d40178cd680fb35446be802d096a471203dc4251aa2108c6be4031802e023400a800700020d2419f8009003e031403e807b0f92018c1f0803104de039c870913525424a1c4e4874d193d01ee00a808d002e00240628049000e0004657802900e21d14335807b00c23604096c2670856389203dc349067e336c07381d51c4a1e9413991788063005404680170012031403e8049003e00041a4833f0f92019c03183e104de039c4e680710e8e07fc03d8ca71946327c0188caa80f70d1419f82f502fa04b46be8d1719a20e9c203807b1116268c12e89de825b05cc0968d21026233320b9cdcf19aa04c62038858825b0cfc1a282ff05a200c417a8cd7080e277a062c049003e386c3e4806700c6031203ed0b307fe00240248017011a000400383e1195e00a403887450e9219ac404842b0092389433e82670892360403087a4802f0054000817f02f6005c014802b00fa27348128ca107ca07fc65a8cab026204a415d812c8263000403e8017005200ac65089cd07ca32d481281ff19561244096c6ed198101f60038001002a005c015802d005e000c04685bd00fa00146ac8cf707ca106c6b383cf08be12446b7812d0f560154218875d1aa235b42f5869a825b01440bf817d1a6e157c03b87450e9642d4410914b09aa35c4376849b093e355c68a805f05d2057203ec0070002005400b802b005e01441e8817b0302090c0fd81ff016e106c6808d7d1b9e178c86d8d2102c20f9a00bc183025a01441e8808d002a000400b81fb00fa01c43a290b5132a04c423787a51e0e38f2098c05100e21d1c40b800702f6060487583d50bb6086c05b83ff08364714706407d83f606e4043805102fe06040be8061114e009407083af00e21d1485a8173026243ac1e985db093601f20b9c05100e21d1485a8747102e05cc71e8c4f1bf600142ed91c50b7643ac1eb83f1086e1972098c05100e21d1485a818102fe06e401283af114e0f4421783e709c201f60bf817d00fa3a0c41c8d3103ce057203ec5eb0da1005e0438051075205cc0ee80170176022402f807121d61d1c3a287490cd642d43bc81ad100e0f5c217842d18aa364c69881b505c64534251825304a20b5c098813700fa1ce200bc1dd07a243ac23787a5002e36120c1c0010bca060a115d07f000d04b60038001085604b20eac5e50c1e1a2c1a4833f215a1794345860f055a0022096c05100e21d1485a866b011a000409681d5045615ec2ed8cbd071e07ec4ca422b8a32143c283851521d608ac67584311c7908ae217843919b907762ed85e31b2507561e8890125420b8a0d6cd4704ce34e2046cdad002a07746d48001011a0f946d2802f035a179c11582f0835b000404683e51b4a00bc0ee8da903aa0b3c66980611aea178c0c181ac859f00bc6d6800703ba36a4000843121d6176c34d8dbc83ab000404681d507ca36940178dad000e00540ee8da900a20d2419f88a70f4e01c43a2866b216a35946ba82cf19a63c1c2188dbd07a61a2c334849b0afe1b5a167c1dd1b5218346de85db059d0756000808d07ca369401781dd1b52371c2ef81d5035b06b46de41d583ba36a4003808d1b5a00041f28da5005e08ac0ea8dc70bbe183c34590eb086219a41358cd283ab371c6ba82851a3613840ea422b9b8e177c028807121d61d1421890b519a6017c3c4408d9b5a001c0ee8da9000236c41f3808d195246cc2158dbc811b0ebc003801503ba36a402880010b7a05ec0c0808d083602dc10d82431aa601c46f587470e8a371c84090b50bce42bc2bd85b91ea243ac1eb8dc11a36)) (q (ReplayFast.packedGroup 6 0x54e0ab815300490b663d2888a857b0b64379412186d2048415e488b86aa0e62386c8711cf908d61ae8235222e1c32442c5390c761c72161c11b058508c610582308bd717ac83e4875a03e0e62430c6cd089a133c09b84aa90bf0e1480442658a96099242cc14d23c916762cb859d0cc9215e28580990109215614782f490a7068c02f81a490a3095c79648438bfe1692092c537024921062f386d29073194c6124807850e0b12402c213048d1f863988f128f930d5c38447ad8e5e3c4a3d5c1cb04911ea618788e68f4f187411a47a58eb2492a15ec1d105790b0e0e882c28f1f046c15e471b8c761c6a3c5c03f09291e2602f81688ef7053c1ed84c48ed3147480e46d9828e4512056c0ad0db11d760a084568eab136c229911c8e2f13840b740d581aa1c5a3a8c1bf0579036e0d2807f01b51d363fc87d48223044409080248e7b182428a46178a66185a305c6090c151cd61bb8379155d1c5e069802483a7074c10446fb821a009237cc623165d1b6629d818e8d3b1aa416246639ffa198c0c6469b90e60752331c03b016519860c68ffd007643f20ecc1d90491036e0d181a500be036a32ec03f079d185e1e1841c8c1b075c12442d18a6e0b42305c1e7040d177627392428b6f1f5c1cc45b18f2e492a2c0c12b02d515fe09b854b032904961b38125015a063a2bec621242514663e587988a2b072c104450f841e091a283c6610cc61692263c5d910a112ee1ab927c895f013c03944a38a3e47e210ec3590439123e29791ce8913175c8d7446f809e436a128c54304a1009e2dc802688d3114c92f4439819e03a221bc44123d910d61b4901482ef0d9c7f14037806e465a07ac17701e905e60bc875085c7017417142ef806e0bba219c5ef097510be1ae91f4885b0db438b405b80b620e2215c385209d0fee1ab902087ab3e9436e86e50dc63e8a157c3630315060e2e4818282630abc09840c58b9603121c9c36524290e3e29e9256868b0114887433f870a499a197c521088e159a178d20b04610b5e0c6927b01650b467fe818d00fe044a091c123031d0b3e1b5811f0d760b02156c1e722050a961b691608503028c90e427f814a4932132d099032909761b4818a84b709ec85d4255814603aa129c72120cd0946266902684570e1c2bf41ef87e2149427e41e9a13a159a0f0c3430666072c12341dd84e209cc03f8f6a83ab0d5c73e41c78a7606320d9c6430e3506b61ba827704160e4c19782cb04c1060e01e824303b505ce2e283c8827300bc2d685d700e61d1c3a28817216a0f0426787de826303e41fd412d809e4322062c04322f500e601c85bb078102360bf81810db101f625886d4808f171434e4027854a072200ec05f02b9005602f80e0800f12945e44001800e0d2419f8001003a316463f807d004e31ec2f4804704de005421a84c7191900560008c6d003a31640238c6704aa0cfc1a4826f004e31ec1d8807d002a05fc1a2818102fa023406281b703fe009403383db18be0bd443a40c5800200540138c7b00fa0cfc00e8349008e09bc6368c5918ce095404683b102fa031403383db18be2aac9278b58818b0cfc1a4826f02fe060401280e9110902366368c5918ce095419f834904de071c1f08c771906141c28a803b18b612542358b76808f00540008c8300fa071c0138c7b07c231dc1d88046804f01f40008c7f003a316400a8c8318da071c003817f0a1e14540c0817d07a210c402a8c670372023463b83af007e00940328c5f0982127c570860903da07a40138b58811b0f44044c3b707cd01f600a83ed002a000463f8c8718da1a1400e8c59038e001c0bd8181076201f43e48c6704aa434477a8c770f16106c3d480b704360a0203ec1c700f700fc1f74027849e096412a8c8d11d2319a00ec001003a018c63d80151906017c62f806118ce178c0248c6d000e31fc7d08f51050a32343f78c970f1e17b4171824f03de326a00ec0150002320c0e380070a1e141c63f8c630ae2157c01383e7003a0fba023c7c903f607f401d8c6518e6467462d401d8762320c2af817f02f60604304801d18ee320c63681c70a0e145401d813918b61254646846b0cfa30c2018c31b0401009e0bf817b03020ebc01f801d916a009200ac01507620004003817b038e31b41f183df18fe321c63b86850b5a00c43e48027007600f462d8c65003a324c2e2804700f6211c3ee85fb191a175430790df0d3e325a03dc817210242c400b83ff043602d2023c007000200541ef8c7707c6321c2d683b100621f2401381c70076316c01e8c65003a324c2e28069037231b463f868502fe475c0508047191a174c3ee9127108e117c84081c9053a193c361870f0b361a5c42b4047800200540188069086500c61ef8c7707c6321c6368c7f0d0a319c2ec90d1218e316442280630cd600c42f7885320e2093c25981e300b2317a018c0630111005600a8001000e071c1f485c7007e106c27383ce803b0bbc152919a802b00040038769000231b400e80150bca08aa00ec00107ca31dc63f8c7b18da071c00385bd02f606040dc85eb03f607f400e80310d3e011c646867d085e257c2d284e70d7a09943188633095d011e34f8c9b21aa13641df403198e6319401c85bb069a14640bf83370a1e0d1428a82bf1926197c3c187e107820bbc22f813b18b500760fe800107ca) (q (ReplayFast.packedGroup 6 0x12146504d199ade37ca5aec207036e170c3008da31af61c041a586ff068216945ae82711bd2243612b890c96bb16743478df290830d2c1a0865104ae09c448645138bf2081a264c6e10dce399c72782dd890a1af216ac665191d001e1a3834105ea14342898207108235ac2ff85e50bd213240038d6f1d25001e1a0834705ea0b74003834b068209c46d58d831c4e0b4e169825716c1001e1a5834104e22d7468c82d5000d2d761698b5d1a662d8412b8d1c96bb0b4c00342dd86960d04138834705ea368c6bd8d1f1baa37a416e84a516b935ae0db834706820bd410385c310821c0437f85a5040e0ec41a3834105ea18246b58d6f1b3e3a4c6b8c2d3125535be19c83410dfa35b61cd87289ad735ec68f8dd5050a37c2420c6ff108135a66ea86eb1c552d7612b8b5c9acf1b947174d658dca1b8c6ee4d5d8cf236ac2f78dbe9ab717b43374d598e021bfc0db83af0b9e16926abc6e51c2d354673887dd1c1512e625c8d478dd639d26a2c4891c9134fe2d685ab1c2534561b28d149a7708a48574d3984523ad269bc4470c4224c250dcd371436189c4fd4d378c4a188c4fe4d3586c6061a698c5e50be2080a34ac63f0d2934be1bc8547214134ae2a385231919254e18289529a5315441c281a2878300bc2d983c09a4f00bc2eb91ac9a4300b40384d1b8bc6439268bc0a70491345639187189a270c5c90f4d0f851e0c3c7ba470590ce1f22201c4d30d5614a437b844d0a8647fc4198835101a21cc23987090e0a0c7c20187c69a1b0d848c24d0984fa0e5238dc3650e421c6a318c30107290fe631883f8932f0d4c4cb41b38aae1cbc0d94d078a8613442b24d059dca1ac48f348618a9621822eec5370bb9182e189860a8273014409c4991805a4a3a0ccc37d03311d76189899085870c641614433821e1d72013c035004d0d260338432866f0d24000861d066e092a0d6c7a1035934061ae9230911f14bc90b41dd911e0772178c35905e133fe1b38ff090ff017443f49318a4624c214cc17f053133f61bb837516c122b61ae8708914b22944564cf98032003c05b4291821a0a4267bc5470a862bd267ac5cb079d33c62a389ac99df47a44da476b8ed6159a32ec5f70b490afe20d865c81670cec19882be8027008400980b299c306dc6704ced8a7a1c72675c63d11d1339e0888ffc99cb0ed42d085970da61322670c1bb048d337e290851f17a5337630e80008523116c1484cdb8a42147c4fc485582a2215216bc53d20a201fc16b4cd78a46147c5f6480190021f5266ac9c3139e09dc4fa4a6d8a42147c5364cd389a2134c57449458a42147c4a24cd189a2134c6174ccf86d649c438e441d8a721072666c58d2509332e18c811f16ed29760db8a5c99932a7c579862715b13316050802485230a448d14cc18a4614845394cbd8a4614844fe48a58352229265dc5230a3e2a1237dc03b0df529760dc8200944f29740d48a268cbb171c32e4cb785fe0e5a65ac35506ae29023b5c76b032932c62a39261032932be2a18564995b267c4d04cab89a2134c5f44ca98d220fa2653c14b09c213024c4c98d03522622652c5230a422b72651c5230a422f6a650c5950b121af264fc4d315d921d61ab88750f91071e05281c6846b082c35586270469326e0ea83572065267e4ce8277133d325e75c822f1e85324e2a38379191b159c3b5819699170c1454b4c6f86ee42144458aa298d731bc6358614990f148c290851f180d320e28080fc98ff151c1bc926298f70d541ab89c098ef2c041ae8b6c98e714dc2164c6d8036003c09441998a9604dc0cc4c678b42163c3614c65829a07c417d4c638c9e2cec7cd4c5f83161b0a5d6c5bd20992e962e686be96772e9459d8bac974b1ab45d244698a6e11a206bc34503b6172420e401d81ae007262dc0a9022a061a06bc0210036035a62cc31903a208023dcc37d0f7130ce91b810b186649aa625c53b022a312a4c8c1431321315e1ab83011dca315680f90ba815b0db405641238a6e0db40548122974b1aac5d24c53810e4142383c6230e0d097e12f8f7298a30d4c1544c4f8c460fea626c0410489312e0558188986749ec06a4c1386ae1c2a352c5f30d4930163ff84a8978f0c6c9004b7b84160d643a947078d5a1c1a37cc5c904111b5e36b8c13169e189462146d78dae188437c46d78dae2d320d9c36f03652dde273817096e70dbc1a748438c0a210a5afc2450c1e17243224b598d9a133c3794b3b8d5e30ca598c6a30d7d2cbe14482a69653079c58cc38720950a6637f8299069d2c562cc859f0cc92c36010801301612bfe3938e7695c30d6c2be49cd939a2e1a557c385207928e614a82f887430e141b083a094230dd45e549df8bd216924e6c839188927262678fba84a70e1412949a584560d0c1564997860e0e5a4cac3011795264614a82ac92bf171483b495b852a0d3a4a9c375072d15fe1be857e8f7304dc2a582df0f7206521cec383073924e6442872e92032f2c3668c3a84670d5411948ed84e609c403080d891d7006400780b28f1f07443c748e986d61aec29a871c91cf0d7c87348c98c963caa36bc62718210f661ec83ec844b089438345938b36164c36b48a789b2114c435c3c320e51ef63de886a911f06ec0dc82708f4b3de479d822f1d6d14ce2e486468927114c26c85330786124a0abc5930c8d) (ReplayFast.packedGroup 6 0x15463c800703f632242eb81f918ea1bfc37e80bf0dd6325464e8ba50d7a0aec6b7845f18ba19c489340bf800e07ec0228c8903f231d402dc5cd1a3d015600381fb008a32240fc8c751ab217d468e4045800e07ec02287010dfe01542e885df0bb639ac73186d303ce19ba02ac00703f607e40228de100a201542e685cf1cce381c370802f017d015600381fb03f201146f0805100aa381c017805b1cce1b8405fce6b017e126c225405b805e001c0fd87010dfe1bf45d286bd0396117c0398747102e0f041de8e5f07fe193202ac00703f607e46f086ff0dfa35642fa84c91cd5011600380451ab217d402a86eb0dde1b9472c82dd1d15015600380451ab217d40fc8ca11be101162eb8051000e07e402a8dd100b60114863405b805e44a202ac055000e07e402d813900a2349c3388d6f1d1d04e602886ff0dfa17347f68747102e1af422f859c80b7175c3f2805b0fbd049e15d818280b7126c003805b1a4a355c37f85f505e61b6a02dc49b0dfe016c1ee8e1680ab001c0fc80550dd6374202ac00703f20144017912900a902fe37f83dc80ab175c86386eb008b19c468c4007800e011402a8d77024e35fc05f8d8304ce211c40b813884cf16b42448d86827301540228c69024e35fc00380bf1b0604e46c583411b2e0bbc0b28cfa817f099c6c583411b2e02fc36e8d9a817f1bfc05f426787621c0428b834d0a1a14140db86e31b361a942e68266824f01540038045024e360c28683af036e173c28287010a2e0d343528d9b06821b746cb412780aa31a40038d77024e0112133c6e91b2d049e6c383411b2e16ac8e4848880fb060c0754055824e2114335800700aa31c40228341192a1b743748c99190a01f416482e9058e318203ec6ff00fa410463e9199191d049e003805518e201142ec81270682244c64a41278d0a320205fc5f309621b4202ac00706820114133866b108a015400382b505a60a143c682fd009e049c2ec87010dfa34fc2fd8671017e1b7466182d51ce902fe02282670cd6211402a85d90bf619c40278007056a0b4c43682850f1a0bf409387ed1a36126c05f84250daa17b41868d51030632fa212c7010dfa004466382d5848614ca05fc7010cca02fc74242d3809e0d046e186dd05a602fc6e542b5808a015402780071ab20d0415a82d31b850ad6003804504ce1e3417e866b108a01541a087ed1a36126c0278127050a011415a8045000e0c3421286d50b561b746a242b5856a12242d58cc3030639d215ace3b030632ca02ac2670cd621143c682fd008a176400386ff0dfa015433e82d51ab2173c1d787010a2e0d342868505036e0ad42d58e2b1caa1a943718e8a8cfb0d040278fed1c261ba4701459d8b5a357a02ac2670cd6211402285d9000e06dc1a08055075e173c6ac82b50b560f7c71542b5856a17ec3428d5c856b1c0428b834d0a1a141470e8e450d4a431202ac0070682099c33588450f1a0bf40228d3f0bb217ec02a8da70d0a37fa133c0070dfe1bf416a8007008a0ad42ce867d10920bf402a804f000e011415a859d10920bf4133812d049e21048968d2502be01c40158d029083383c3808d5b1c2d19f669f804f04ce17640f282c9025a093c2fd867110821b7443f802f025a09ec2578747102e19f46af487f8dfe385c8208e0e9083037c740467d8dfa1abc3558bfd062a2eca2cec5d9009e079416486ff0682370c36e86e91b9636cc369807d05a636aa1a0c6ff0dfa0b5215ac045000e1c0428b86ff069a143428286fd036e0ebc2e782b50b3a1a946e586dd068116766ac804f0dfe1bf46d582d306830b546e142d38b561b746e585ed1b7e3d8c6d742b5809e01142ec800704ce0d0471f868505a60ad41598e811a2216ac01584c78bf63d6c25742d3809e099c2e783af0bb2079416487010a2e0d342868505036e0b4c74286a51c4e01dc3a290b52292346a169c04f04ce1bfc37e86dd05a510962e787010dfa0ad40e58e751986106c3264341808a001c2ec804f03ca35642f68341025a093c03b85d90dfe1bf43a282fd216a212468d80df0ce217ec36685ab05aa3a2a1a0cd590bda17bc37f86fd1c5e1b7471582d5856a2e92169cba51d010a1634084c680ab00bc2574045800e07fc6448d8f009e36dc71b80451cc6099c33e878d084a0bf410d8071005e00ac7038d0b05660d12022c00703fe322471b8d8f00aa011403185ef20e235641f784b11c0e12cc735802f015e34b2022c1ff1c4201146ac80bf05a639aa022c1ff1c4232240db85970bda39ac1428d2d05a6011443f805f005200ac65c90fb1a150b4e7108c891c0e00bc43f40559b1e36dc380834b068209bc671866f00aa17bc71040bf8dfe1b44369849b059202fa003c2070c0206dc2e189df05a62d7400387010dfe35642d282d51bf200bc37f859d0da20544369459d9b06013c71791231d650b5616a859d068e0d0417b8d710c1235bc6cf459d86960d046e58d9b0c121674138890d1d090b5637f833906821bf436886d309360b2405f86091ada367a05fc0bf1a350b4e2898b5d036e32242e182d518d231c41a58341068e179c2f282f7193209c41698c8e85ab1c0437f85a518e231a438088410c120b524efc7010dfe0ec44ef4d338dd6391216ec5cf0dfe1bf416e4d1f8dd632521d2c045074934763728c9899431bf436e8d651bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252e3138623129522d6068826e844f3d4c7bc82271d7900c60dc81b70061229645288b498e314b47c846458b3e1644802836d0c8a3382634c17b0dfa0dc481d4c6788863eb2630c1cd0401216e35d885a98bb17a44254a1b83ce421a4dfca1b136e26fc31089c0942b28542208a0498671a340ee4ba58032003c0584b5d826e0c0c366837d20351f4e3e9819492e30064007897085830a3c18782c093bf1bdc293875e842f085c1fc4987871603440cf497d8c4e24824bac277217525c62a886d1019a06824accee520c247fa4a2c5bf0f6524ae20087c68abb0d8c298855d12563ff2168c1a510a60b424a0c5431145130e357847688b7116c0aa84c2925734a446b842a92430d5c8ca8398922f3d7c23b408d841e41d41379039011a09123b7d01121490906407876e847708ec120834e8d4f179c35385a080b700bc02d48d780fe00ec00f48cd834a22fe198818c8c9b14bc2a883711ffa157493d904f034601fc00f417382e6183c359864c9147147c2b24855889a150c25448438286053404b4611807e0afc1e785cb0e3903ce308808107f9007e00f80f28f73007c67346fb803e333a36cc01f0df5044600f811082a7007c0a946d1803e1b6235ec01f1865035600f80d485a3007c16841dd803e07721e4c01f079105ce00f8172854b007c152462f803e18ba283c01f0a0d056600f8158823b007c08e462d803e18b2089c01f0225172600f91d68b4b007c87745a1803e1692012c01f0049165e226858f8a4e3412263c01f14ba210a24ccadd06ba2a6a212c04f1a410f760038d548797013c8dc8d20876b179c36843b3803e092c123807f20f1025e00f809719890ec600f809d2145023600f85c90791002600f808d00110b860b882e102d10ebe08b91dc803f0f744be83b312820ebc1da801f130e22fc29185dd079625648308916803f228c1d883af003e139c1f3401f917e0f744be88551282007c46b8379076648ec49083530796245c1a5c3071089007e45f8499117e007c1b8853d24760f741d883af18ce0e3c38e8ca91255007e1ee87b9003e0ecc2cb858f0b421b4439586bd1e6a3ccc1a584c7051e0c3c21a43b387ba25044be81a911ae1ee44ba88bf09320ecc2668970876722fc24c88a30766251421288cd0ac220d4439880d117e12644a0897112b2113491d9237124203fc35784a292db47bc91b496581a249aa380c80f0fe9126612e858f0b42062c380849884a31b1c128495992e207544c3495786ae1b1242ac945076621524a0c01f128124ae00f872e923b13442b0430b87020c2a12fced104be3e5a3b2c3612445102e051824486170c2c3b240238fb21344794401f88160f743d18727114603a400f802306ca488c55780e0922f10942b2491386c646122cec59d0c892436188903e920f034407448cd92ae11044b24499875e0ed408c849891670d8455744b781a212da2e8c5d111663fac3708faa91671b743758fb48ba33ecc7fd86e51fd1131e2e884c6869724ac36689748673001c1a58339048d21fe1ab857c90db148c1ab8d2e90ab147c4594845a13a0e5a420c4410acd1fb674b88348fbf18ec8f946db838e3f2c36d47b98762154c0a5815b19c9107e357902887670ecc1d7853b014a107a3c6c7210c7a418a3b5c72110511c4e80f92948e030dc435f46db8c9247ca352c371031d126629b84988cfb14ec91a465d85120c0c36687b88beb0c5c1d145ed86ae46d22efc35b20623b920f0c553194d05de0f081768ba31aac2e845d9888220aa2e8c6ad122d16d641a88731dc9169e41a85608b3b401432343bd877a3e0a05cc385017115be2a885310ae514ce297854f0add145e1c592668a1b13fc7fe44c9844e3afa263c96d0d5e247225cc54706fa1daa25bc38b03491296274857689130c1c94a444b861e2152212c5410a8e150c2a283b1076a2334653895888170ec41d7929a87bb13a41d783b107cd0f2e2698970877b3e342528efa869b0134690434180a200b420542ef8b5e17ea174c6bb1a1d0b761ae86230a461c2a16ac5c50e1e442a169c2d31dda128478d42d3893e127477742c78b6a34ea15dc52b0ae10ad61d1839b06ca1c9a142c8130ac9099e2d78488827f14bc68a405b80b642da09cc5d90d0a131a05fc2570259016e09f84ae80af015c21890dc80ab01447b240458bea12da003c045000e015470e4007836e001c09c85cd00aa07e40fd8e371a66376202ac045000e07e40fd81b700aa173409c8dd51c42016c6fc8d590bea359a02dc1b7000e01542e6813903f60edc1f4405580aa001c0fd81b700b602fc13385f7027235642d38285056a19fc8e642b59c0e34b4017840507950a1603485f70e260fba133c0bf0c3a016c02a8045000e07e40fd8dd51c42099c6d541c5805e45d205fc0bf00b6015400381f9038a17246f28dbb04cf472425c41c5817e011400381f9036e35a409cc7010dfe0ec432e40bf808a001c0fd87010dfe06dc7108e5f076217dc09c405b80aa011400381f903f61c0437f81b70ba2356402d80bf1c42397c1d881398b92169205fc00703f607e402a85d11ab206dc02d87010dfe02fc2e48138817f351c6f2405b80b602fa09cc1c50b4902fe6e88e070dd6384a02dc57b005e101448390b680ab011400381f903f61c0437f81b7191231d463e83b10bee016c2d24045808a) (ReplayFast.packedGroup 6 0x1e4041802900ee0b6c3a3874509361d5c335914d059205740ce84831fea0ffc04540c780aa3c240258f2703f63c347888787054101760258f2707ca015478481ff00b704ac0b7405580963c9c2f2804b1e4e0f94792805107a200b402e8f0d00aa3bbc16980730e8e1d1484090b5230e0f4c2ed8f2d00b63b242188f2080b709ac788821f058e004202ac05d1e1a06e4013805100aa0ffc016804301ee0194012899100f21d1c3a287490eae42043ad88091e42016c764843105d6031c224857b1e2209e4857405b8372235c78891431d5d015602b802700963c9c1f08f1b018a3cc402a81fd1e2901562dc802d13220a8c083404b80b63c34790805500b63c340258f1b138e3c4202dc139078601dc3a2866b025a093c02d80270086017478482b3068a3c4480291931dea04a4636906b1d9104e601380c51e621ba479284871fea02fe02e8f0880ab0154784405b8a2601542fc820880ab3c440258f1b004e352c2e781f91e2a0154796805b1d5e00a44a6801107921bac79880c51d221a8c11d863f04d2037a02dcf1b126e175c01383371152004202ac93700a2009c2438f211ec646cc2d48eaf057e0042025cf2100963cb433c85d307be3c9401380770dde1ba417e8f151e623cd442482b70922193c2fd870f0b520042025c3df1e4a009c025849100a9012e1ef8f2500aa012c78a8f111e42009c0218d4b0b9603141ff805b00220f2420d8419082a405c75783491dde01343cf87631e1218fc748405b8b5219fc0fc8f09005a08a4163877f2102213c42386290b0617ea02bc05d1e19009e0138f1080ab1ba4798402788463b8474c802b004e015478d8e991e1a013c7938f21027216a403880110e8a19ac05f812d1e5a093c2f7828280ab3a640138f0d08463c9c770802b1e423e8409c8f2d0b5616a47988011047a3cd2013c0570022108c79380271e123b840fc8f1500aa012c78d40558bae102402a4057804e3c242118f2700ae3cb40fc8f150dd63cd411e8f3080af108c7938ee10056009c7848f21079a2422025c6ef07be3c92013c04b1d92108c7938ee1006a016c2d78f0d1d32015c00885c704ce211c8409095105a009c757821b1e62106c15f81730cb63cb2133cf2705de3c6c1338f2085df016c7868f27094e17dc13582838c1e19ba02bce9900b63c347938035037e1a04163878321020bf442382ef069a174c7778f2d25160c22025ce9900ae3c2402d8f0d08463c9c77080350096462c3cf82830e8e0bf47578011210221242e3841b057e20b4013821b1e6205cc253cf2d0ba619ec177428380ae3c24770803505060b1a02bcee100ae00ac74c40579d32108c79384a71e1a015c484cf1b07be07e44848f2480af462c3a290b500ae3c82211c93d08463c2426581ff02e1108e211893d87ca3c92211c05d1e1a132c0fe817080bb3c4402dce9912b63c9c02e8f190b76013c790893d00b6108c79683ff080a086c89a801092b7017478c85bb12b50176016805d1e4e16bc4a7405d80ba17961f08f1a85071e0c17e918a80bb3a64790802d1302178c02e8fa11e5a10942f287470e8a420433582c703c60a0c00849819e4e16bc74c895b805a253e09c8f20927b109486c88c28cb719ec32d49378dde3c92484c6ef1e2922fe29186ad10ce1f6242dc37119d912260d0819f09fe22fa19bc487057d05fe0bf85c9066d09be3eb8488811b0e1c107826f03e21bf41b7808d0b9205fc4ad408d86de1bf41c3820f066e42240464645860e21121ccc3570eda404443987cd1066304c1cc86830acd0b6613b82d8837706ec3224855899a215211dc00704751a9e26d885a83a7181c0e941bd837a1a9a326c68b1759116e2a9845a882f31a432642e986d60ba2079c41701e506b63ea81ac920b1bdc680488f86ca223a16cc37705b11ee61b487b891f706a464948a5835231fa383c3590e0d1e3e13e8c4e8df316f437c41d38632074a3bec3190f1d16de08c80ac863b0ddc27584ef087a1df4401831d0b6d211642285648edf1dbc419489f86de190c77441bb913e0dbc48281ba913f0dbc4a741bb837606f405788898dfa2dca36dc8fb113e06dc0dd88bb08170db420546678a5e095e2a884e90ae102be44f8331015e071c45d40af913e00c419880af0b3e164445d853d1f96192439789370e39066e13d86531f2d02be484889f06622c5436d88890b3e16643338f970b460e243698f9d03723dcc0db8f4f1d4a00b40578eff0336095a36dc6db006216442d188a50a5e1c6452e83190d8613942bb4909913e00c458a83310db624f444484a51149095e0dc8257121124f649e890904f6260258ac59f0b3206e40db8f0f1e163c4c74d802d24223cbc074826d0cd11b6e44f859f0b221b6a50dc44723fd25fe180828918a1253e31e8ce09297151485049378b22168c91e8c5e920b337467048ff861a286a138c1b90376097c58a827091ef14ac27290f28e0b149c35584cf0e091c4e29181a906ae0c1c38987d891e706a429188e10fd3418468342bb857614ac3f448e18a461f2246cc4d3114522d6291856481cf065c05d80e6911306e40dd838b11691a9629e86a491032224440827d1131097e12f88d911fe09f4482425f84b2238413d88f284b309dc13c893684af194412f825904ae3b3a472c94b11ee23cc31088e49297252c4bf8625129d)) (q (ReplayFast.packedGroup 6 0x216a093c385024e457225ac80d23dd12ce22088ca895f08344bd44ab874e0eb41d584aa83770eb41d481ba89571494207870108e90c261d383ad0611129e157894289230e9c1d585290ece47a2243c52f0e4615ca211c3ad0752108a241c6bb206d120609b857f212e12a2224c52f089111e61d383ad1dca119e35890c288931c7c2b941bb83761202204d1a708e90d3613d835708861122106c20d0aa21b04204834d0cce083222ac4dd2466114688385768893194c437434d874e0eb44c2896f0a4e0ecc0ea86ab0996133c43b8973101e052c1a6847a803f1b5400f4423837620642544409881224fa20dd1e90c4e21e43fb8412841b083446a4409841a102446a44158aa214c42ba440984ce22f21e4c61d10b50836106852f09d205d41d383ad07560f244b188a1117a43dc1b8818b21ea414491c898312de23f4043861112aa110c29286251bfa119a1e0c4e907631c8c2bb433792660c94457419582ea0eb41d584fd0eea065215dc3572529083627483b1041a15dc392893e841b26141d8833709d205d41e091df0a820f2c45e881d01fe0aec4b786f7074e0eb41d585270d56083215dd00523be142c12e83c30c2e257c15d43cb89d2444a1e0c8a107920f0427f854f127e05d445e9059103a43d40438409128e133c1e544098dee0e9c1d683ab0a521f1c3f88871082647a431088f4878313a41e0857087630f241d844058f8e1c321d8c985066e1bdc2748175075a0eac2028973099e0ec43e388710fb222f491e891e876314a41d844058dee0eb41d584d7246625bc28e91c703a90f2e052811912850f164b48119116d0ec645e8955076225ba19bc337078a25ca1e4c54d12c50f1691983c18a6222f21d9c3a7075a1aac29390c303a90ec608c86c10a1221aa19bc54b066e26140ba83ab075a1bdc3e2887b05de1f641d888b1247a24521d8c31d23d222f491e907b11b90d3607f8168866f26140ba82ef0a5225bc18ec8bd12aa09fc45042ef8a4e0bba184c6ab0a4e11ca177c3a7075a0eac37b86ab05db39ec41242eb8aa63f6a16dc47909da11f216bc20f06660a541239039007a00920ddc3ab075a1d7a0b9c3c309ce04642ee817308aa06ec2fe83ee85a714bc38e42d184b245c404242cb82160962152c3551a110a8e2698aee8543052493581670192033408e408d86e20b5a018c031011905fe018817e850700c446b4271806225c2135c031108509a601882d084cf00c42ae425f80620eca12cc0310761025e0188096847b00c43dc423b80621bea10fc0310db10446018811082a700c40a941f980621b420f7c0310d79035601880d4839f00c431741c58062141a0acc03102b10476018811c837700c431641138062044a0dcc0310b9106de01882a4836b00c441d419d80621682012c03100490616176871882e7185c288886a8273061c0c48331024f13fc0d141078e623e4a018c031037206dc057c609040500c645d8031015e1ca42c8859f117606ec0578647020e3e4c4728127025b029407541278b3e16643328f89113219d47cb41078b22167c45d81bb015e191c01885990372168c0db86db04b2097c440827106620e1c0e386d311ca00447b68f771d5617841e540af815e31a207ac5312465007e366801e81e302ec87c40c78aa24462060c369038d02fe31180788117111432980c3063a23ea041c521097101e622285230d1101c62918f291dc9017618385ec80af148c4904055839e143a029c5390e3900e634b860f0d3100de0339070804f03bc029800c803f3c4401c8f0d1d32009c78c802f006e212417e918b1d92018400f83e907de17dc02b404b8a1a068a01bc01f1e4e00dc02e801100963c9401c8f0d003e3c9c0138f190fba3cb42f88e99005e16b42fd85d71e3601a4790805500e21d1c40b90a91d5e01e4074801f1e4e009c78c8f211d3200bc02a80710e8e205c858907109ba28543468f3480f301a42f8826b061201fc838815b01c101760258f2500723c3400f8f27004e3c643ee8f2d0be23a6401785ad0d0217ec2eb8f1b00d23c840e287e30e9e015e0388055809a41c42598eee8097007c01389d88073007c7938e99004e3c6401785ad129d00de3428f2080671c3c02340298b36192200fce9900523c3405f801f03fe3c5200fc0291e1a013c0138f19005e448c0148f0d009e009c78c802f096a00cc78480291e1a013c0138f19005e007c78d83e31e4a03c47908f31006e15ec2d981e30072004201bc0271e3242dc01b8405080e3b8400881271d5d007e0148f0d009e009c78c802f219600a4786914d05960b8c127883100663c2468d8fb1003e004410f8f2d11863c4200fc04f004e3c6401781b50b660f0485b801f0e8e12ba01cc24f00523c3410f88511e21007e1f885491dde06dc0138f19074e35246a6844d07721494412881b095600dc770803900821ce403c80c1003e3b2201cc45101ea07ba019c0570053009c78c8e99005e07f478a8f1103f63c240148747102e420401c82c7002e197c22f8011043600cc798402980963b840138f191d3200bc78881fb1e1206e48c5834d1d923bbc46b80291e41012e0138f191d3207f478a81fb030a3c22019c3c51e6900a60198eae804f3a640258f270bca009c0258f2700aa3c246a5804300ba3bbc0fd8f0d01ee06dc6a780c71d92017c46b801f1d5e) (ReplayFast.packedGroup 6 0xc7a0b5c16b01710c7e1d383ad0d623b94860847a82d705ac0cac4d312dd05ae157893f03160d4408c85230dee132c1d683ab063e05d42a38379032a1f1c09587cd196e05aa18fc18b06620c7c93388d4863f13444b942aba0f6062c926888305562302177c18b249a0aae1998331013a024c15542ed8cfa029429d8c4b021613f2134c1170522487412c814f02d104e609c9269022a042c2cf42418c4e12420ddc36d1f6d04e60a5926724d204e419d8331019a3ff4641825883271fb42b240b9841a25ec0c9852112aa22f40dd80b9066e26120c9c1bb117a02e44c28241117a09a491b80ff20a20e9c19f82af11aa25bc0ba8547081222848fd8193059509a612088bd04d224fc0d488a106e248e417688c70316233c259832685db4144049927b246e154c0ac81a1019a0b2a0c9c4b9029e064c6914269927e22f491d826907520c7a134c307123d09060dd8972817302e44b941558a8a176205cc4af02aa235429188a102b624a42a984b712160dec05c893f07660c144b78c7304ba23f448f82770d5a17b205cd1fb017225520aac1750a8e0bb4177893f055e25ba05cc20d12f60e9c1d68553070a02e413481a310a6258c05d896f02aa096422082411a6a12d43fe43c5a3d209dc62a43a98a8a258a19bd23911410c9e29083a707560c9c629840e864f0e9c1d687f5101e25b2176c5470a460c9a120c3a90756151421d41bb917a12bc28881bb0482223419b923701fe04644498c530955090644d82ed04820f142a1888d066e0e9c1d58561105620d444187f306da48a420743c5841a225a19bc4411121090644d8119022e0bb44498479110d06ee288820d03760abc08c832520f6062c92683330662027404982ab04820bb44a8852112f10bb610685230a522522120c087041a0e9c1d683ab048225e44a488d111e21bdc0ba854b0c4e1f1c3f884128483021c1d683ab0a8609040ba82ed0dee0c9c3e387f10b050bb62a1893b0352120449382ed0643059c185c143029a0962176c2ff063d090612088d2855710cc2cf81f9033d06ee28881bb05560bb4257896f246e03fc1d383ad08ea20443fb9051010e0e9c4b181a712a90bb6106842312ce14944a442ab841a0aac28e84eb09e6321c80e82ed12f10aae4c282ab01fe0e9c1d6896f08ea202c3ff8241022e0834185851312310c2e08b810b022a03fc1d488550256166c184c59f09110aae10683ad07520aac4b3896b119e250c2a18241030e04e41b6812b11de12a482f91e885570834155897912922344185809d01260c240938934861708341d383ad243a061c48c836d0d6223c423990c1085d0c2610683a70756021c04e8093014607e447889870c4e240c209851924950aae4c28543075a0ea4120921d030e0db41558819095204ac09c851311890aae1d383ad101a21cc23986b1122247a446e4241810e028c4aa88fd074e0eac20d412783f2049a0ddc511074e0eb41d481750a9606ec1848423066e09041e284a712a20aac69a8087061612a440c87f3034e2582185c1371226249a155c3a7075a0eac07f811708ea102448d8811102a0c8419687f70e860c2c35784ab081a08bc15544a78612108c1d383ad20a248dc25c80ff059611d4283880a878b0cdc2888309084606ec1d383ab12d6129c82892370972021c16585070fe2103c20984470c3a0f1439091f28a0f152c0ba83ad07520eac3ff87c7032612a2120c1bb048225ac7e588ee84830c2421181bb0a9605d41d383ad075209048289237097203fc16584750812064c602880a84830e9c1d688f90146244c0718d35124e02ec07f8199048211d219bc51106120cdc211c51f0a42250a19bc511061206ec2a58423101620cc19b8951127606a41858562866f0e9c1d6923701fe11d419b81a90ac9108e18481bb0a9605d41d383ad07520eac3ff87c70952141c211892f12a206a425c8d3c8a0f0e9c1d490510a0d108e1d383a9084648dc283c5911275108e04380ff0596064c25c830b095625aa185c44112c1064e1d383a903250c260dd854b02ea08341d383ad07520eac4bc89671292414491b84b90a4a0b2c07f847510161ffc3e384a9032734f46fb819300c633620ddc54b02ea08341d383ad07561bdc184901d243a0a0428e80870f8e06ec21187f110e21b1c09581370616160c19388f10a0e25222c1c3a70756238c283892e864f1bdc193430b8616248c8f488de86131c0c37b854b02ea0eb41d582ed190e160c3e38423101604dc184891312490bb6106896705da2462288c20d0a76228413f91fb014a4074828867d1896042c27e859911a225e42888967123205d4176459981fe16642cd898489fb0634198859f033e23340a384fd03f1167e066859e8b4349ac286859f819200922cdc3ad119e163c46245998a8603fc1d383a902ea160c4b5893b081216460d48d3d1a820f7c6a1458382ea1bdc29183270b0512061d683a90901160e49982ed121d15d63c4819e8abb0e2c06a819e8a27149c23c4511841a15244ae42ed8dee0e9c1d683ab0a4e1ac41764409874e0eb41d5851f081114360669264864f0eb41d581750352460a18fc3ad07561594193883306420c7c3e343298a461fa43ec4327875a0eac42283270652460a283c627082513f628582d084d30d8c1c2826889730dc429e86110d4a010c06283cf0b8e))) (q (q (ReplayFast.packedGroup 6 0x84404244d989b219a217cc34304260be4367819c8cf3080c698907c8cdf147c543461b8c36092201cc697007219ba332c2bf07dd196e01281c3010919661ad8a668cab134c5f5446f818611ba324c4d317dd190646d80c313d518be3b790008c5b14d43534629823e229a30bc5f30bce0fb2307c5570fc117f62698a848bcb134c53b4045808a266a2eec4d3108917662918a948b9f134c54345cd8a46299a2d9c04302d116ae02181288b17162c222844113f5162e502844713ed078643981e08abb0c6439e453787da0f9c2e083ce89b3084c12544a386da3ff2237c54719190dce2c5885a831f134c5b341238396401a088d11517321aac5c94045a0f6155c02284a3200a27fc29089f5009228242a28841107a1f5c09189ad06f2265c4ed84e10221048e5048545009240144ff8521108220f43eb89f5008a48ec93389db06e6265a088c53d0d6a045c2ae800f029e1dec1ed816d02220c3c369406b93f2110450040618a8a2822022c06106da11bc29b812309b211a408c87550b96063c04c844f008a4424598877b244a070a022c12306da14dc08c818f0132113c3aa84d90aba1adc1ed877b00d601140b6446f8b920184802926919e232f4024846e8abb0db408b82910ab9131628091a488df159441a887308b327d450f81d5141d01861b6818b0aae1cac024845900c2018c14881c32439116632785aa83c3269c4d081d5135501861b684e100c2078423485370232048c3aa818f2212026422784c483c34014237855303c219b40a584af08b2131408886d288df11bc2d985ae8b93134c50745b393ea287c38989da8b5f134c4d3446f8c9e155c39589d71fc1018627085570e56012424d921d013202a403082b3889e05a2088c5890bce0f3c1f540618506044478e8ef100c23a6c78785e31a3611bc3f78f170e9e0acc2128f0a8b57275c79945a38a46147c506459b8d5611da2ccc4d31811164618c81cb24a1160e41e87d7132d113e0a7844e8abb063c0e1c099038513de2698bde881b147c206434b86a60d2c2b344f58a46148460c44a3871e216c31e872e8913134c565447b8a3e148456b446189c21dea206c521181107763588ad68093266c024855708f6157473b81dd0e4d0566269815887070fc4230840c83bb243490c8383095e083c0bd923720a2222408581dc88f715742078a1f0092157490c836d0316283c80289ff13b6134c2b18a08889f05140124159888e14843558621217221dc43c887b101e1fdc409856109ee13d4208920f094501262ae8489089e273c2ae82af141e1574244847b246e042c8288099004a012404380ff081e05644d68547200a0abc66d849b113a27fc4ed85830d5e20d440684a309f6069c504458787b60f9a2c1c9ff1436287223dc55d055e283c0ac89ad0a8e401423d857593fe1104504447b943e25644ed444f822e0c5c148921d013200940a78166887b138492080248877151422091fe834f151c0ba80c308820fc48ff8833106a41943e387f3087a10ec22781a70cae19541dc847b0fce0f5a2b1c545088201c22aec15913ea15660d489ac876b11044f542198ff647fa0acc55313360db410c838b041e06940d180d302b202a46268186875f13d42c74219867e086214dc289060242fa120c4d317d908664cd85570482401466d926706e60cf419d815b0aa6283c269829b04320c644ed85590d5e1cac32784e11fc10a6e4e789e713ea1cbc50e827b075e0c644ed83b500ba287a10cc29b0ab21cac327821913ca27744e886ad060e3eca2acd00506da05f431e853d20a2216c4348247013217341fe8ea0876b05f429e905123e60e3c07986411d410ebe10c829b86da0eba10cc2190c9e275c7cd8fb307220c0c4e9421982fa14f482891f3071e03cc37c8ea082630a5c1da402982620a6c42d858d005107760ee9047053503e601080f904311466929818310b505860b0913089c70f0c27183e6882f0e2c20b451381fe25fa288c4d31681141e28f85211805070e0548024838307040e1847889fb194c88844eb8ca6319a06ac387240d012e1c5820f06da12bc025855d01aa07e442b81a480970504085804a81b70cc406d44b58aba1424085915489672eac3588c2e895f0db462d4481a22e218a093c099024d11e623c8480895714ec82d8c4b22ba026c08581f90ab9129e1ae83b2892318843118b2c891304540548d3485b3189416c40b98dfe4222013c0b9004d003605c800c890302e42c3447b8172196223cc0b90e7511d605c8738885f2da48528be0817f0d7405f44238a8a308202ec6ad00b9106e358852723c50b5e0e782d6881f14f43c644098a9a194c06190a50ee2319a1e3d2370216414493d855d013607e21a8c52306a10ece73e906111b10eb613d83772141022e13d808a875740441d343a986fe11140618d2a874f1f344198871072e22d437688e086a347a48308840866f1aa479c4327878e49b218fd09d12a50c761b29184841b194c1bf92208173083405c897a832b312c04d80ab03f215d20b5d02d12fd02e645e816b032a02e2055c09b01560092155c5bf0b7a216a120c18b0662499a0b5c16b064a26120b5c0b902d6090418e81948483157c2ac85230dee0e9c1d683ab04820aac3e387f1063d0aae2af824102ea0aac0ca431f881e021c926921d12de247c47e836d2412) (ReplayFast.packedGroup 6 0xc6404c40a9a322407427f866d0152287a369c277137502a64e189e70da627fa04cc117243a02a404c81f902cd22ee65a8cbb213d20261ab88088e1b3ca438642a7854e0aa40df80ff041205c42fc84cb0de91ef606580e8884f0a241bd8b7b084d16860b3810b022a1682340c37f2199089614483590f9e08943d78b2e8c1b2d743de8b588b0f493408c8320844b1bdc3e687cf0c2a21cc11244c7828628e21a1c52708090be659d8fb28497227c19e836f0735084604f860c83eb0cf41a1831305e9075e270858683470cf418781510522112c17c81f50b49067e0b782b702d105de124824b03ae0cf410881f90346067c28480cd021a1a02091c63d02460c64263817685d71b546b084db0be60baa446c14d111922a60a19018911b050c0dc4839862e402443783a2843f49a4148859e81fb07e428084ff0346068419d80cd0b3e087c07e44218786108212dc88d04b517d639085f48a1b49ac0a4850d061e22a23c5ccf9016e04743c54457852a043c22b4519868a0c4c80c83e50411096e12d8bc70a322fda12dcc4504b620e4443c365244520e6443825b06ca0c6c8c280df10722d445d78b87179609e41818f7a907320e45c3425b84b62fda21fc651087d1d660688987028e050404b80e48a2b139c1e1926c84b72a441b881c704b63052119c20b0df21d64119425b871a0ffc12d41f186e214f48fe81f0898f145410986b5098d226643090970331146628c8a910a7a0dc47fe905108720b2a28ccb870a32226245bc3191ef9221e91d8a908a332d4428c8886916304740b448af8296196a443ca91179614f419283711ffa0c0461a80ff110e226e3d7889a91530324450c10d02cd226e3e786d885430c4c15045198a322266548923b175d1466548829d0a7a0dc47fe90510a32493c16546358c6a1b0a12dc25b1829196e26d81688613028c2cf8309028e196a071c36d095e028c0c380e3021620420c4c11503111b3e04a844f02dd164639786ce8afb0a442c8425b97ee096c44c8c47188a15f444d4819930e03440a081470372038a2bec3570afa21dc3d8888b17962a441ab8c730502206461a8baf037e1ac41808b2e9117079c3ae876f0626222a44dcc47188a2e1c1a68c249133096c32586d7188a1cb45a8889784fa3e4a1c8cf9307223eba449c44322f92246043921c84b7096c446cfcb1521222e06780cb18c200922c8c20f0b2111d606184ea84b7096c62243238eda066212dcb510c4a2a4429e9051246e4074192825a854b0c1c152425b810e03fc5d78c3504fa0c8a02dc4e100b5046e183825a80db11d4036410d821a046c01248878d5e25fa441c53d203a0c94367d1f323860e3a2c8c5910d9d22064ca8bae90df0cf419d831919fd21b637a84a10de1166e226859a880b113420245b18c4e47a42d8887890d70ddc02e48578a924922200c1750a96133c226840090ab1f5c36c4853860e1b623f8c4430a9a1fc23b9c335042a198a30dc52910a506b685280c30ee606b2162c61b06860b12429c27706ee25f2428c6cd117d213e2ba8ea884cb0df436682648f8b21c48e588768c571e5c11b43c98d520f2421b440188021f121cbc441072d0dce2208402847b0854412415386aa0d4c58841138d52238200fca13003e279a07cc6fd20a249ec07c809302a6261a07cd051012648dc1b8853d02f60e242868259022608f407c862b06e5211e34b86930c7a1caa211c5430845210e1aa8353160921062228a6a907718945fc41d183a20822418c1e7040920b667789f2904b0e1c871481b979a09f454b4819841e102a408c0cb019e0092024c007009120261aa8b548ff7111c41540bf8ca609e405f47f582b226ea3ccc625088e1f2c3cc91f688c745f423190b88fe309e4105837f07e2194c90d47cb8a42204c3e5920c8fdf055457347ed88822b923f4c62718911f9e220844714f51f0e10587c28fc7151425347e195b6111456a47dd818630023e9ca1f23d2270a3dccafd23d22a920ecc63903b11e7e53f90a514651e362bd90ea8eff15143bf478780fe21323c1c35506ae2cca32dc5a50cb5022e0d4808a8eff1484420468588821a1228cc03d0a311dee26689408cb30d4c32c4771808a284a3b7c20f04551d9e1c388fe835b0d540d64763860e2412084c3790fa500d601a81088eb706a4436475586de18f438e474f86ee0de4554473d86ee0de4559473b86ee273a39cc045136d1cce291835710891c561ab8a728e1b188460944798a8a2b9a1dcc3bb077211e202bc37700ad1c063eb86f888df2eec8f48b12872f0dfc23741e983d20e5a37dc2771295015e13b862700ad1be61bb827711151b6e1aa89528db30d544ba46d3860a0f161ab83c48da30754830843a8d9f06e481746bd82b22b2a352cb530c422d521dac3b513d107c60ed8041007a1a92024c20f03e101160228765008a012435bc2af13351a8e30482968d13273c4d680c31411012602286890092103c4cd4049808a0cfc0248cf10b46172435146a787aa3f52351c565139e20cc8088a09214a26b2344c689200a266a346c4e102e11a263448049139e287450489ad081227fa344c33f00891a162a28fac858b171416242978636081a0f8c1f1052e00241a742d78e2a18cc3994297852e07cc16b4681868603f42d244d9a21a13622c6c58d209119a62f98d60810b)) (q (ReplayFast.packedGroup 6 0x429453c40a98aae284c0549191232606a433782110b4a11ba314c0e517e90af6291851f187106b62a3837f0e66229442280c306aa2cf2072c7e1013206b407241d986ba082c37b837f02ea134c73e86ab10e221dc80886150e7e1a0416682bc835b0b640d1c1a914d103960d187e100f223742ab80e50e5618a48c881ad03b2047c26d87a883b30764320462986ce233c3b841ad835a1a5431488e3214a1792471ccb506fe151c80887cd0df20e9c45dc4d3168506b60ba84f10a4629f452c81ad14811a5665a88a50d8a030c13b8a3a8c830dfc2a38cbb117622942b28277018620d459e869b166d18fe2d18547114a31ec0618a010766281a072c5570a7202a480e866f01ca048c0ecc1d90b4b429480887cd0df211862698b4481cb229405d899b0422029c07242118a8e159441e87d70df222940618b3e83b3134c60e41a38fc201e446e88e30c52155c39582910c8246443f183670c7e3bdc05382110b4a1a540ec81a3225e1182320cbef19ae134c32048e386fe155c0548bef0a3e134c46d80c317cd21d62e6837f11b6030c52f47e797ca2f7c2538b1e8c830dfc32047e18132464451947ad86ba49741d9475ba47628ca2c0c5810ad5183e3f38a7085b3030416c4569888e1f8219bc5230a3e2bb216cd191131101e646e80990f5a0b6419b81a900f22bc4516825d23220da491d8ae915b205645794079866e06a403c88df145d01e619b85690352237c5188a2906ae09ec0d4834d0ca602fc513807911c628822b4c33724760ea60d48a32866f0cdc5f888df14c90cde19b8a6304ba46441b4923b17d22f540ac8bf2866f0cdc46f83a909a6332c53043a98752237c53385230a8e297c222856110660c64808805b80b61a021d4cad1144a0da412e81c7159605645634337a47629a216cc337187e23743d6809905b2183c19b83a888df134c60d43a994c6022c53c433791ba183c04c87ad05b211bc1d48a930ad209ec045837f099629f42f285230eb621d4229811f066e1bea2b4c27b01161fe453e43a994ca237453383a914bd11be307809911ba1eb416c846f0ad223bc269862d186d23be53d88ef018629c429088a491df29ec85280c3202222943e6851f0df22a0c2418a3e8ad315a446e48e58c5a17922b4c08b14fd11be04c88dd0f5a0b6453288dd0c1e02643d682d90ad2134c237456994be4294222856891c7187405387aa8c1f026446e87ad05b228ca248c09915a50b66140860f0aae237c91d873111c648748c880870c963cac16c8c3d168e015c60542d989222d2416c8c0c91c7151c5918bf306ba0ecc12e8be891bf1384134460fa476183c14088df04f609dc55048df959e09e454c47ad8132155c5098045135e1eb44c4923b2322192c39889bf1f251eb65098045135e155c3d648dd82ee2d5a190c117064248720bbc09902ee273c52588d58a7e0c5c08b88d50f7f059c3df80e8907f136c41f48d5862e045c69a863782ce024c04e844e831f155c689417791aa02640bb818f0352288c12e9191155a2aa43688aaa831f29144e2836904ba071c140818f16c62c040aa8b6482ef026446a8ab302ee2374265854706ae0ecc1bc83a7202215ac5c0811f025618da46ec8d506ae151c1bc83b30a461594399883505fe0c1443988e10d52292c1b4811723a609745ad417781322354522825d0e0605dc14089c491af04ac0b348d5971248ec52548c3826e099245bc68911b505de553854702ed217e5248445148d1fe6291895682ef2d9c5b68c770765026604c817716ae217c5b744fd84f213f20bbc8b702ee1fe446188b31621230e5d18bb1017e2ecc129c365155d05de45b809902ee22cc5cd4177916e1fe419f825311862c445d58ba3176605dc5d048c391861fe445b91fb14a5231e06680e8918722dc4ed47f9916e02645cd47a18ff21e823f1ca6714be28dc3f18a60916f026445b885f118a29a245bc09910be27d2420c6cd13cd1fe640987f9201615823bed1ff14ed11be3168a60861311bc5da40fd8ca62f9a04cc09901fa2d5a04cc30901fa02641c685570e5e21045d1877d14a606ec4414841813203f44204855860a230a184c0fd01322e8c2a2884106121df45298ba1175606ec07c8521088213445888b8d0ac20c1442a883c90830bb4529477d861215145298ba117562ecc0dd8441162220ac1e284cb099a0bfc5d4811902e10c2609c8a52837706ec21684af0216140c18440fd813203f44628a4a81fb03f404c46fb8fce2102379ccc1196a0ddc5398a7d1482110437d463d9672015c5ff417789a2055207ec38d0aae231428680fd0e5e2a4c52d821f15161b5436680df14fe194c7fc40fd8a1a23141c68557118e29d452d8521060a087c54586d50a861344366877d14860d9c53f84410ac220dc39f86f30d5222dc395863d0eaa05dc10880fc916f0c647da477d8a1a231445b821f843e499c19d83310ef9234e26884d31501231e28688c5118e290c46988b7951609dc52d86d5060a1b3445b48d3843e028407548d188821582467c63f0d2a3bdc34c821322cd23362a28a7e81fb025407e423186aa09dc11848cb9852194c62448c7814e0d9c31f8176918b407490e809d012603f204cc9cf0132276a461c6cd0e09026645f80989183147c50748bfa476266a45ec4d1142502a61b586bb127220a204cc99b0152) (q (ReplayFast.packedGroup 6 0x78618c828f03ce1d7442c8c59004a032c10a822a83030da418c8181000e45fa00fcccb003d074e41a887315fa47a456f401f844207840e9822103c2045c33e82cd042e0e340f5801f0aae1cc43258f2b050e0c8418c8f171e26322c36d881a850f045c33e87d51026237c19b8cd3195e33220f0c01f03d6085c16685af03c20cdc24c41e1871a078441a425195462a746458c9a83030c641b4828f0eba060442c81210049085e0f5801f059a48641868ad083d7088410b828703a7487404e81170cfa0c640b8860903a607ac1e780d301d1085e1438251081a085c2d1425184a20de41108319055a045c45e82bd91ae32c2128d219055a284c2a38cab0aca20cc80887ff0afe0c645de825117dd0ab646082bd089614442a38565055a0d5418f89e68a2348644fa44818d4a2cd223ccb1b03aa2c5a143c2bd050d0c861878320857b132c110811723d50a1e22582cd243211e415e828688f3151c66b8565106a21cc5fd82dd17f90a1e1bc83550a8e229465886c5108a02ec095827d050d112e2a382cd24322c9c5a28b5510120eca166d23b04410a8e26885108443290c110801f146508f657584cd15e108862e78a87054608841bc83550a8e147c4528845196202ec09582ff060a269452d4221844229a41b5831704790a8e16682a3150d0a1e182828717990b3690c8a68855b0e1c15642a38a3e134c1bc83550a8e159436288a5108a32c441e827d01760bfc09587d7134a254c5e6422194860884151801f059a112c577869b106a11e4451444ba4320b34110801f06190b36110801f15f908861518cbb089648641ae854704420ecc53042218a8e159441a887306ba1c2c45686f7106640440ba83790d8a2294399856b044202ec0958615050e0b34240444b8a8e159441e87d71066404490c8a6706aa22942b580bb02560a1c4a98a588547112c00f82a28897151c2fe835d07662a1a156c1e708950946147876704a20ab227ec52314811266678856489031aac52b446f9596129c54c439d91ce1caa11ec721073906060c0823c846b08d44f940d389c2212c1f4401f920e007c1478149061e216493580d31141007e1c59267003d0ed628f877b089a3d8219ec4d317a50c3654c87ad159509460958250847703a407580cf012d085e1b5863b110a14e435c86b5038a085c34985ff04750a1e18689a484cb1804303819c83d707ac30082068497287411bc4451411069e223870c81cb15fc09b901110663aa468384ed0ab6099203cc0e500f2026450988d51515063e0cb8133817603a2072c07911ba02640c7828701ca08dc29f835f062e17d41cd824b067a0ed445c8a9514b629fc099883f150d04ce37b85210d5610ec4198835202221cc34090b90266187480781a684970ed4125423786be0c5c02288bf01530dfc0ba899b1386045c90e820b010e02a2072c3170aae487c18b835f08de08dc0728317076a2a4c52187f114fd039611b835f133648ec157921d010e28744cd8045090203943fa4481808a27043f88a0688df0e8c437839a8153287c3e986f706ba189c05442918c120fb20c7c07911ba0a440c7846f14ea0c5c1da89fe88df1c6c8c8831706be120429f9009067a3bdc125c83f150e076653f8a43152a076452d418f831e29d418b923b076a11ba05fca9314fe02fc54a418f831e12048c883170932092c52144998c5a4644248c37f0a8e2a4c5438a7f09a6030c27e84450ca61e82240d191133511be4fd89fd131e1ce444880e4872f26641cb8992876b045c31b921c875718bc5044397894e262a148c079050f026411bc9ad062e138434680eb01d20846141816e835b48ec1578add09320ecc56b412389a62baa072c20b04f2120416e40a990e221e430a8797050e1d4411b407980f2284c05488dd0132048c0d680e5035214841cb821114f20a0431e8c1e842348ec0d48521072e29e2072ca13145a0a0491d921d153e039457941ad80f2048c50981ad17e6298c140825d164632ac0aa8be0835b48ec531412380f2284c054809915b22f542a381a914de0a0412e923b0f06300c1d98c0c81cb021c2d8407981ca0ed446e80a900f211bc0d681230aba06a42908397167e186c3794123824606a4290839711ca08420d6c3ab247609740d48521072e045c0d482910b3209a490e84cb04b212440d6459983522804269863e88df03941da88dd015201e423785990aba1c540d488dd06fe151c2d29011214a29aa2d2c7cd0df20e9c59945998c5a29b42cc81a906fe1f7446d446f8756097408b81a906fe151c148923b0f06321c2378269243a132c12c88450923053c17f816688df27f41d989f8876b0ed412e8a68876b02a45348369022e061c23784910c520da408b81872476237c04389b513da20b431384d310f60ed43e5449191be27a2237d23b11be27ca1d5c2810ee108d64da84a713d9039624880a911ba026423780e504ba28ca072c0e50eb6329411a83ab144d08d61b48117030e169411a86298146011211ac369022e061c0438291046a09640a7831902cd08d665689a7046a26722d2c369022e061c1488ad713460754140825910fa2a6c0a787d702ce0bfc36c446f8132237403c849101ca11bc2ae8057154911be054809915bd0eae51586d1145103963ad8afc815303943f088dd0c5202a48c881a906fe151c54483570756) (ReplayFast.packedGroup 6 0xa1c1498be7185202fc4898bc28527050404c856317fa0a3e1b18aae850f2f7459a8c19180202fc489828683d703e40368141013204e4176923724f6414407f810b0126167c0fc915b0a3e2fd45ee82bd17cd03e6036813905da07ac07c8c39168a30746048cd102a903e603682ed028207ac5c0838d0132007c2ab923720a2164407f808701f22d140c48bc483d701b40a0809902720bb40f582a3051e0a4c59f428f80da04e40f582a30a3e0e340a0809908460bb400f8557246e41442c880ff010e03e458e8b3f051e2cd20f5c2ad00da050404c813905da0b0c2118cd104ee0ddc28f82cf03d6017461441eb8a3e07aa167c05d18310b0e156838d00da050404c813905da007c2ab923720a2164407f808701f206245e4851f17862efc15ec43b056b3d7c20f42ad80da050409c82ed055a0ad45bc8b710da22e0a15acb7d16ea0dcc5c442ad871a01b40a080990272108c176801f0aae48dc828859101fe021c07c8b850a3e13345be8b75051e2d82149cb550ac62cd2147c4410ac220d43d787f3079225fa143cbbf02aa2f3a0c4c20b04ee0d4c180889b0db225fc3e786a90f261e9c42d4141896e261c06884ff0a16051c0a0825905a206240124269867e27d2131c5c91145098600f89da84a70ddc52542518626491a11ac3070bb901b6036899a8467134405f409798122fbc5a28cd1183a05541298c3880db2a1c0368097067e2a2c266823194ea290c53f815504a62a5204bc06d14da241c04b815b151619b42a0801f14a61334104ca75148629a453f8a4b03d711042b0883d0fae214a04bc06d14da241c466801f14a6134c04b40d78a86025e53a8a4314b629a453f8a4b0602110404b86d880db19bc036899a817f0c0c42840a182924062036c06d03d61d6404c833f003e094c05f88d301422a1c0548a42814319b418884ff0a1603ac050860901ae0822054ca8b152a296c35883030d9a02a20f5c7591495077e266859680db29a403687590132292c1bb8a95148606fe13b805c835b13340384097a13a1582036c759003e01b4336926b02b6052428580bb012e18ec28c841c812f29a44668a8714fe290c5498a4b1516082c222827d06ee194c26687a104c501b6534875901320d4c67e8a7f148622e452d8a4b04160a241808277072a1f343e7879d0f2603a407580bb019a31ac043809704c208c407681df005a01b41fb8178834b0c5c87341218df6183a00fc29d003e02644838120803f007c09081a504ba06fc0d641d995f22b443128896837f132c1348cd2835b06b40d291912476007c57e8adf003e1fba0d2c01f146504860df899b2476097414e81d90132464490e901d09fe0e2c0d290fd0632048416181d10c0a0a4a0dfc1bf0aae1cbc4cd923b2322192c2c589bf1f9906fe1af829d062e07ac0df81d924321a8c075878701d1088639387a283d7439c04c41bf837e14fc00f8afb053a48640bb827900f2007c24d86d5158a1b347c3844515cd076600f89ac837f0a740d69219013106b600f8aa4834705545ef40a990ce22b200fc1a3003e06b4054825d03220b640d48bfd164e2f74324815517cd068e0d180a9835a07640c88557037e235414e8557037e05dc8c8831706be02a44ff40bf817e290a0ecc35f035a06442ab8317037e266c8c281d9150e0a7403c849b023e1efa0ecc1ad053a07640bb41bf862e0e741d141ada47606b40d1c1a3003d06b62ab83170bea08d40d6829d243205dc2fa923b092106b691d8a42803f06b412e829d003e0264519829d003e01e426881ad04ba088429181eb037e0a7400f81770b9a13f437c87cd2022429453e4221835a097414e801f00f2150c2b2883d0fae05dc1bf88db018607ac0df8a3b0df221d20f5c29d003e01e4268829d035a0abc0df801f00f2126c0f585230a7e08820f5c29d062e06b400f817706fe047c15e41bf853a007c03c81bf09a20a1a0dfc29d035a097412888e90c3a0ba435d836b003e05dc1bf8175023e01e424d84f103d60a3c10586f904ee0d5411987cd0c2a06fc403428f81ca28d2143c29d035a097412882e9003e05dc1bf80790a861594658883d026e1f5c14386f914a90a1e0d6825d05d228d2128c1ad0aae1dac18b8235859e0cec15a41ad853a007c03c8543093602640bb831f046a334c19b8565107a1f5c14381ad059a0ddc63786f9133e0c8412841ad853a007c04c80790a860c7c11a828723220cdc24d8cd30aca20d443987b903590a1e5158a21094e28c211ac31f053a007c03c844b09a208d4156829d003e05dc1bf831f00f2150c2b28cb1106a20f409b88730fae0a1c08b867d06420c2437c8478850f0a1c37c87e2850f290451e81d5146d08d618f829d003e01e424d85a3117a0a7400f817700f20ab4143830f051e0c7c2a18565107a0e5c11a87d7086a1be435488f313810ab614e801f00f2134414e831f0896007c0bb837f00f2150c2b28cb1106a04ac09b880d055a03fc08b853f14b2166c52b444b8ed232ea143c2870a3e03944f0428786fe150c6588565050e04dc41e870113b90c7e00f923b0cde0a7403c81770936234c2a180990aca20cc808879e861b126c469830d196204dc52d430d89da147c4618a56859b11bc56842ad862e059a143c37f09360a8c65881371365088652c80e51511085e5f980e5177507ae52a80e514c5))))) (q (q (q (ReplayFast.packedGroup 6 0x23744d28b8a821304ac0a88109060a2e2a02bc1dd00ae042c08a88dd102203a204bc0f9050a03cc0148097047a47a443b87b105420ab415e86ad09c240640b4851315850af607982a100520a1404b823d23d221e43fb86270a4203ac04384e1086e40640b7816905fe03fc8d48ac08567192c92a423d812e08dc07c80f302e600a400f82a1055a2bb43278c9f0d5e138411e8fc4855b046432d42a181f203cc0a7c145029e0964075429b88ce47a2143d23720a20b2c19284b903ad0a160b98029003e0a1456f828713fa1c4c4ea428781e603e4049801f005205cc1428adf0352151c1aa8c87050e0a6c10ac3790352085214dc713180d0a1e5cf83b31739024e08c84db08d21f0401f809305650a160b989ff046f03e491b9051059605cc19284b903ae03ca0b5c16b03b107be2a182ac83bb0de40d491e9050e21ec2658813116907661ba863081e705cc00f80f3142607640f7829b109d0766014855881e700a467b817301f203cc11b832503b2077460741d9805205cc07c80f3064a04643e081d919ee007c27a837902320a8415e91e9050e21ec2658284857b0de4192835517660ab6268864485430c9460c871317410a1e8f4862710e212ec80882ff0b0109a63118c18846f03cc07c802902e6007c2ab8237050e141c150872b0c9e3ccc2598c2d09a609a2150c1730a0e03e425c82690996414491b82cb07ce018c0744287803e05cc079840d005203e411b84d104d304cc452423799ee11ec6698565106a08dc406923701fe2bd455f841f15dd07766208351184103ce07c8173005206a40798119064a1f040ecc08715fa2b7c8f4862710f21fdc21b8ae681e707640d4802919ee05cc00f855708f603cc395864f19a608dc2b08adf15fa07744388877101e2bbc37b86ab1d1a24ac2268af4847b1fb456e4237906a21cc57e81dda3d223840ee8ab681e705cc01480f90aae034e8288093246e042c1b884b90a7a1bf40bd855501a61c7443483fd248a146a069d23720a2042c29e86fd02f603cc28d845d0b2a1a841c7869101d2034c1f741d9835203e401481730aae08dc192872d0c96076457d827d0c463e4a0ecc1d915b908de0d4802902e609a423d823710f6204c11e426982e603e400f85570b2108f611e826915dd08f623d8adb047a0504571426999ee15a42b084cd15e9094e189883082e705cc12989f48413007c1044263932e2c1a0b9c0f904c604644538253050e09a450980f904c6007c14d8ea902e6092a131c269050e094c00f829b141e151c131429b907a1f5c1bc899713b50a4e2da877a850f094c14389f484d300a41344287805206a4134c253135909863588ee5218211f2129c12d01f108de57d82dd15f908d61bf8b6e84631d7411d40f981f229a206bc175026e035a104c8d91611050e0a1845681f3082407c81390176151c1bc819720221f3400f899714a508562a38234841303a44cd41ef805226b20f5c12b021106fe1e188a707ce0f6c08e41a380522a920cac3790a8e191204bc029012d05062a288d0827300a451940f980520ea204bc01f157d00a60a08139005249340438325012e270c4ff87d3143e21e431387f701f1063600f8b10828300a409c818b249a046419983310866139c0ca4139812e266a06bc37b0512150c18184d10d9a109c16f84fb0e21025e0c680290282025c04c852305de04e45258a4304a606fa04bc0d70282025c00f89650a86148c5c68bc3177e110401140d781ae0636014817d05de2a2a0a0c02905de05f454585430282025c01482ef003e29d45298a5b027214844b284d1071a08220bed269019a032408e88ae8283035c164809700520bbc0be8a8b152a154c933814b08a649a437e853522660cc428d80c905d6496438e40d781ae04e604b802905de29a4268823081af0e342a182c9012e00a4177801f14ea294c29084d10d9a035c2908987025629fc4138441017f3c043dd409780520a8404b85530296136c22984c1223e19a42494097918e1452036c1a3164100a604b8a0f012e050413480bf012e01b45098543099a00a404c813900da025c05f8a13246e03fc0148099099a06262a1851f0aea054e15a856081f3282421b89fe8053113426685430a3e007c2ba8561106a203401480f9003e2c445d18ba102aa2eca014c38b02fa1bf491b853d24f641440f7837101fe042c3318477042a1aa41a7838f10b630cc0144141817e025c0368153142649a428b815b011a02641c68141143d054e1c680bf0a3e025c0368543099a09842ba8561106a21cc22c84cd0a3e150c2ba8561106a203491b80ff083d05064e78cd518ae279a09cc57501f301c450f40bf812e02fc13480bf00da025c29d8a13084633442268139013203e450f814113e903e609c8099246e03fc28f89f50e36107c50e880d046e169a05fc06d012e14ec28f80bf24ce145c0ad833101323ff40c680ff010e03e450f89e70d620a6a07cc9c3139e06244f340bf871a01b404b851f142602fc04c80f901fe48dc4e78377143e335402e40f98e76007c0a9838d0a3e3354183841f10020e5205fc06d012e33445098c4b078e03e41308a1f017e279a0a0d15d01fe163a09cc4ab13e903e633681490969025e0a080f900da0bb409c8096828307ac07c806d05da04e46688141169631046108155181d05060a0809905da) (ReplayFast.packedGroup 6 0x42607c800d0207155c11040f9801a2f1c00680a9020604240068365244603e2084c00d015204e4081d1fb050d03ce0a887168153003400f80a90a4203cc0a78547031e244c08a819302aa20ac08184b3185e05d408482231781040e8f488710f6a05d40b981028327310461c8209179d04562a38521176647a4415887710f6203c5d581151751063e07980a9029e151c2908a9510562a1c8f48877101e21ec08a8a8a82e71134084414f81e602a429083ff0052074c0a08ae6822b1bdc3558400821347a443886f722ee0a6a079c00d178e00341b280a90052007c079923720a233dc07f8087021204540a78c3f001a30dc10489131799053e1ac85210c4a111c3cc85610f9620d43dd87f3101a104427c814f0986488c5bf414f883e244c081411597621484223856110661ffc5d58ba9122621845c64109a0a2021c91b80ff19ee0d9455f8afb06b2148431284470f32158441a87f3101a104427c84c324462ab2054c00d015247ec0148109022a303c8fd8c0923f608244898bbe822b47ec56f4109803e00348fd8ba081532a1c545801f001a042452980a906222a5453a81df01fe0452054ccbb01510456075826b02cd04260068bc701e5040e5ae8bc481e704e402b800d06ca03cc18890e701f3124452540f3950e2a2c1048a5a80af007c529400d80ae003459340d38d5e148437b92270f8a01c2006c05713ea003402b817301f2007c2ab810301a60c9408480f30126063a079c64b0e6203cc795410989a2024c5ea40d3820603e4006805702e600a4655848901a60a1c2a3824106a21f9a081c0f9022a024c00f802902e6015c00680f9022a0c940a78ca302321f040848565106a21cc8f48ad10206085a0a7cca3158e2e3c5ed8547032504560068057003e045432781111e46138408a800d00ae007c069817319be00a40848565059a20d443991e917da07ac5f9411582e603e414380f9246e4144165817300ae337c0068029003e04242b28833106a40444068bef246e03fc5cd841f159a10e421740d381f2003402b81730052007c5638b8f17a6151c1ac86af076623645ed883503e248dc82887af01fe0b2c927902b176901b62e286be801b015c4fa805702e603e400f855701a61c0c006862700da1384049864f022204542af82b31f923f4c348866501d5045604981110c9e13840ee8fd91fc2053c348810b01d203ac1f6806304b101b602b801f022a063c655806c831f139c304858507de0d1474f929680db007c014805701a61c0c291800d23d221c443b880f021220ac0aa864f0222063c03691e910ee203c43d86f708022f82111c4f902ea47a443c87f710ee1ec4438862706ba1bdc1be8303051246a4902861508ca088c209418f8212148c37b81ab159a2b2c3bc844d0e9224ac03b8c90822b00a402b80d3001a04248f488790fee21c43da86270e0605cc07c801f0c9604542658cab02321f040b48087061610dc5db8ac917222d745f041158e06155c39886270ff63f745cb84e70d5a193c7f9400d81a6148c02b817301f2007c2ab8b8f001a2f54270809317a6134c08a814f01fe09841db905c829f13840a78168801b007c07c817300ae00a45638b8f06ba08cc5da800d17a604643e0810389ce0c2c0b4400d8a46151c01184d1244e21dc39f880f10e21ffc3568175125a1bdc20281df089a03fc081810108e62f441fb8429095204ac09a8167001a0bfc3ed90b110d904565c786ad0e062f6432587310c463f749418ff281a7015c07c801f01a604540c784e10126193c08882411f8a11045f241dd8c961cc40798fdd09b607720c7c0d302e60a1c07c411581a6015c0b980f9050e2f6a069c05702e603e4014801f022a063c0698ad117322fcc0f58bed02321f042738b7702d20bfc1858bbb01e30a2407880e883d705d45cc845f0d5e193c0f58be484131abc181860c83d7148422083f10876390c42b883281a705cc07c80290aae0c94069418f803e00a407c817300ae04542ab818f17e6192c39880f309a23f7427381dd8c9e04447f9418f82e603e400f8557064a164208acac7171e2f6c5ea81f1064a48dc8288cdf17a603fc165841f10161ed45ae924f176904262a18547159903ce313883a80af077408480f30352015c08a818f06f206a42c141158212015c08a41dd8212015c0b989b6831f1dfc4dc4115803e26c2084c0f300ae05cc07c801f031e07740f58109012614841bc81a90a8e045438988ba822b007c88d86448213148400f911b0352151c08487d51026159426581150545042608481eb803e446c1bc81a90a8e2c3c1d983a7161240442b5812b055a2c2c07284d116061ccc17f858683bb2c143898b32831f03e4079805702e60c940c7852103ba0a1c1a983790352151c151864483bb05cc02b80f301f20c940c78521246e414404380ff06f206a42a3801f04122c2441a883d050e1fcc40687d7161640a4354885b0c3a10dc131418f803e210c5828b2b0a3e085208ac11916ee05a417f81ea81e7068c02bc0f30a8e06a4142852102e6015c00f89db02121f5440985750acd04261bc81a9132d03ce01480571359025e0a8901880af0a1407980f9003e08dc04b805706aa0de40d48547060e4a543e69011031d015e29081a90a8e015c1bc81a90a8e0d5408482ad174e134c45286c5108a02ec13b82ff060a)) (q (ReplayFast.packedGroup 6 0x40c5098d07107a276c50e87d70235054e2a181ac8283147c099c77b089a133448b4123a0f60032090d0050019047628f82b511b1045618984c70386053492d4103808a0032011c0231425039e19489aa819719744f340bf8d9a2ef204dc1f9034101c61a980708117083c1c380311112032c067811d05c101c61bb81ee802b07e400a40238a86008a02dc73d132d000e00682550116000c038800d0eca29a2001c00d000603a40388a6900b603ac04a884d0d4501c605f80e90176016c29088fb1465016e00680eb012a03a4066809f03f2028404d852100b629a46868071017f110453f40a189ce22c202dc00d000603ac04f80e90b3e02540fc80cd103202ec2ab838d0c12211c32880bf10660284265805b203244bc22d40bfa0ca1a1453f40a1828229fa02dc4cb1162234a001c05b0206000a045c00d232629d202dc00d1f962a4c07380a1011600340018fcb022a14848c981210a8e34345258a5b14fe02fc23a8a8b10060c6c3ba805a822b00348c98fcb14e9039e00680031f9620e452940a180061d94006408b801a3f2c519800d1166000a038c8cd001a0d8419f838511a60e6c2b082ff106e1cfc5438a5b15161abc5ac400380060954006400394d22a4c00180710142022c2ec800300e2028408a808b8116039c090813311f5039e00683790a8e029c091844514fa0e6407341238a8e0d4c2b3826f1079022e00681230a8e0d4c0458121075a054a045c12306a6190c0ca8153011610842f2415386f2151c42f834a82470de42a38353041e227c183812103d102860508523152a028408ac52102aa29d2050c00300e20d4c05088cd14fe11141d68a4a8143003440c8a3280e32a4c0018071014204542a3832f106a21cc43f8a94822b02840018071001a0454528812311ba022c52741238a8e0de42918399032e02ec1078a4f200220f43eb82bb04560c145264115814201c408a88dd00f209ec0458a7d09a21fe208ac003001a0d9c2a38a7f088a2a5453a83571262029c82140a1800601c4050811511ba102453f411580e20284529800d0a42111c47d80bb0062000c1bc85570e5e20a4186800d0afa2a2a050c00d14ea0dbc05386432072237404587ab149d01c6006809b1465000e00685570006028408a8fcb014610b414080e306da061c83d851d01fe048c0a9815900e22fac5fc86b103be2fc427087310c9e19547f040718a8e05d40068fcb01460a04071907b085a14741b6818702a603fc0ad844700e205cc570887110f64194409847509ee15820b9c4470a8e2f945f6821908e901c62238b6d16ce1bdc3108ae100e221c443c87f707062d920adc55717b62f4c35881df17aa1384398864f067a3f820acc0030142003408a8fcb20f60db40918ad1158e1af45674153971e2ad45cc8b97172623745c886210a8e05d422383f108ea1ff43f9887308c6277a091c115001a028c1b6818701fe41ec07182811f96028400185570352054c0ac8af915d62b6c35881230e62193c0c88071080e3b120acc00d1f960a04071907b06da054c0d4842d0a3a056c0ac8afd04f621aa0accaad02b22ac20adcadd15521d3c13d805c82a706a455b8abb157a23741a68ab8817f151c26880bf16b9045653483a90143028400681bb14d1028600681bb1526003440c81bb119a026c001815302b621fc0c6887d09961f5c050811482b700340dd8a7482a7003440c81bb01be000c090809b0aae05cc397815302b6064c0be8a8a832700340dd88cd10321df40cd8a4a82a7148400681bb119a247400681bb119a206404d883302a6419493580bb14fe13ac525415b82a6056c5454003801a4014534800d200a0ea41ff800d200a000a0c8c52704c1063e26683b4831b14a40d341418a4205020c0c1170301046e1a9811a830b0de411a4079853a01e20bbc29d02ed024637e82d6811f1bfc0c24003801a20640c880a702e61c0c10d85570e5a037c0c68a650356297c52287770ca61d5c76180910006023a0c6ca9302e61c0c2ab872d001a206406f8a4b033629fa0b9ca75152a05560d9800c82a720f43eb811594d20d4c5258a5b04f6076204dc8190131015e1948a12801b003402b809b0d6d035e27383c3037e0f9c62e83ee8137003402b84e70229015e02b8b4502aa054c00680d700ae026c521891323f62c7410480f31695035e06b815580ae270a06bc0d702aa007c327815300ae00348fd85570d5e192c39384811fe5055602b8b5301ae003491b80ff02a647ec02b8b3508c2111c0a782871695054e02b818c81af015c521409b8346015e02b8a0f001a054c00f80570052276c04d86f71dca21c44d6891306b20d8c91180a88137015c04d8a1e815305d44e780a913cd026e0068bc700ae287400f800d00ae054c01489ad13b607c40aa84d320a248dc085831b06b2021c93d89cf0f3227fc04d80ab087a284c06b89e7070207b40a6820505f607d417a82ab037a12341fc4155910e00320a9c057133501c61d78070829f147c2a18152827304e464b822d1a7104e67b384c91f15015e00680570996045618d810981d603a407cc21102e102a61be87c280af02a4006810900ae47ec079c4e101d203ac03f809d089e05a416581d707b60f3c30183ec80af0034054831b01e603e40068057152a0d6418d8cbb0d5a1c2443b87b10e7e296c1818289054d) (ReplayFast.packedGroup 6 0xa4056c0072006126c1c38b2921220452054c54b02ea1bdc1a1409b8006311a04cc00315ed02361ad83950bda13cc112405b80062d42003c029247a001c4ed404b8006285a009c25d000627bc0098a0a8033000c5d74013800621544f1400780b6004c0148007011a04645c0401380b6012c00c8007002600a4760808d01fe046436980a880b7001c014801300b6023629885512046036c7fe4019800e004c01482671d821544381829d036e41ec2578019028e026c031808d0132283a054c35b0d5a05ac5e2409990820c1c382408d89361b543278111017e3c0c7e0849f09d23f7a041c003179501e636a806b1f39004e4e78007005215442988013143e0dc491b800d1eb2112433081608027012c0148013143d012e003802904ce27d2003c9ad00f2001c025873d0a62020c83d838d19aa01e4298800700961cf404184e520f60c1c1ad86f700ba0e544e185290f9a27fc03880a881070c1c1c68a0f00ae177c07f84a319a901e600189a90006001c025873500f205d41ad86f71396225435683071406030c83d924d137a021c10582770db201741fd87cd0f9e13bc30f90110f3a18543c987af02f21a04888828d05160bc409a8657038101e6001829d0e06193c59d89cb14160c1c10489e301ba280c189922e8097001c4fa82af0052012c1b18725073e126c36a829d0e06193c4208a0f01ba1ac43448ede80e3493408c8143015605340b4406b8006240202dc0ff00ad012e4e7804b000e016c40e80ff055e015c507405b8096001c1ad89f100b627b483d924d135e26d4043820b0f361c1a02dc52713e214c43ec805710f203fc3cb90231ffa021c1b689af136a082c4314057889a133c2c7404b800627bc4d482af1416082448989e2804f000c5c34007939e287c014804b000e003438f8f59064a414491b91f3010e03fc30e89ff1386283c9258525004d012e50f89cf000e00a4009ca1d064a283c91b80ff060e046c35784cf0f9e1f44406873f05b61bd41db85f909d20fba006c71f0fbd001e00689f5143e14ec8ae80070e4615dc0b283a2800f000c1578c351226001a006c003001a152406e89f506c60abc0258013188e2bf460c8c390d121c940ba83f10a4a1134679839f0ebe0c8c5e74013855e03742a48afd171230646248c390d12037c0ba88cb0025012e1e08028808b000c5fb4013889a14941f884eb19d206c2006c00d008a2f9c614836309364144390808d002623ac1cf815d0d122b9c5e181371d8d0116022840f185101165f280031eb22fda006c00d17ce30a4157829d111e00a60018a18804f1e54407841e8047000c5f1400d801a41ec60e400d97ce244c57382091785001e0018bcb04122bda001c029004e001c0118003001a06a402589ac804f015c0138099000600340228a13133641ec8028a0f0aea054a02bc0270132000c00680451426287c4cd923720f6401407f85c90312283a013c0070046000c2ac40238052009c0018057001a0114509907b095e4014038805b013201e407f81df00d6148c001800d008a008a03cc1271a6901c60069005000601c4041807913fd020e006900520f6000c0354079800e01c403c855f0006015c0068045142611342a189ad02ea034c2ae89da80f3003480280030b1501c60069005000627fc006907b0006283c02b800d000601142018a1280c31bdc77286b10f89016e025800c80af000c02b8a1f133627d4207800c80af015c0018a1f133627d4125923701fe126c157923b19a2283c0a789da800f000c003899a809309f44e1401f841e0e1c05c81c5041e0e1c05c904b03e601240e78246800f000c030801f00b6001c90c89da800f007c006804b041e0db402b817b13b6287c4fa89ad00e2045c4798347000e1a7202dc01f001a012c02b806101ce016c48680ca80c3000c03083710dfa05ec00f800d00ae083c0258071803e276c4d6882501ca279a030c00300b601840ac805680b7048c00f8a0f13ea003428f8353009608544d64057801a000c3b8401f8006273c00f80298006266a00fc029003e0264001810300ad00a60918121003e02640018103081a284c0388003004e287c00181031426007c91b80ff00b6103c014405b800615d42a1801f0132037c78f811d186e194c60e4027800627d200fc003135a266c02d800d004e0abc013801f06da287c4fa815b11e603943548d0f13cd016e0818a12803f266c4e78027003e00340b982af0ee233ac4ff89f513b6148403840279336009c0818a130b46283c4e78a1f001a0a4c3bd84cd06fe0db44ed88351962045c439813713ce244c160811313e9009e4cd8027003e18ec42d86a9001a1dc405680ff0282283a013c99b0a7a007c006840f0eaa1aa42a3840d020633442b2883d0fae284c0c28cb1025e236c50789ff13ea22744e7818f0266016c05e83bb004e1d84082401f935a28740aa817700f2007c2a38083143e0634092899a831b27fc69b835713360abc4fa4083803e0ba424189e713fe162c09b808282ef283c0bb8121133505de03c851f02ee0dfc2668cb1026e279c2a389ff117e287c0c689f51226266a0aac155139d05ce2db800c82ab055450e800d0756147c4cd85b7141d056e19489da82ab273c0aa815b13360abc66d415b86fe040c50984d1116d0566157853d22ba283c07f811c82ab27d44ff8521139e))) (q (q (ReplayFast.packedGroup 6 0x44c0908394818f149c29480e7007a029485340bd8236026a05cc11b0136241c33887030e4e0e8402d867101be047401382791f2d02a60548bfa815b125c8b682d2815714048cf404b809630aa035c11b0e62143436a811d01be01ac7fc40a981fa2dba046c50322a1015e262923280972a4c02a84e9009601541c68afb0ade1ca4828808d246d012e0ba854b0096015c91e9239246e2ec407f8c17186e0c1c1a9844d0d5e1494613902907e2202c40a87c70e860cb4154405780960e341e5404b8a9605d4056811b020a1bdc1ab804b203a464412e851d017a02ac20283f1018d012e08d810506ae0e34398811117620c1c35680cb0156012c327844d099e015c382852703aa040405480b91fc21b2436588770cfa058c40780bd1e0a11cc1fa83f3026a0ee2065c11b020a0d5c1bc817504fe31cc08c924d017a045432580cb1dd6021c8f4876310f20cac14f862a8287153c26f848682833e5c061c05b04f209f406140bf817e2fd209bc577220e15c206ccf950d063f3a01fc03f01d5034e069811b01b104ce2c4815682631204098862504d104c63f48c16825f26fc1c98028824f00a40f083070031049608d8730824700b421285b91bd60d043a38745210219ac0e482e3084e453201ac46d0069000e00187348243000c440411d8006273208dc00304b5045e0018b3a822b000c36b411380062842088c00312ed04160018c428207000c54740f180061352073c003186903960018c3a81b7000c5eb40d9800626f2069c003169d033e0018b248197000c5a640c78006308a061c00316d502f60018c10815b000c54640ab800630c202ac003188900f60018c14803f007c594860b01564a04040824903fe0e1c0f3833305ee440c823815121a9007e00f80a30025007e0f3801f047e47c200fc76f00fe2ca41078387015a007c1238055007a071405882991021007e30e86390002007a056cb290ede079c1078387015a033c0bf81b9052a0d3c822913d067102b65d28b0d21e2097c0e6913d0b7a080a055c20f16be40e2047c4dd0a9e477a046c10b04e20962040c5bd227901261138229045a3ac2018c04500372a2c030801b006219c4274845104ad00c676088f7152602040638a94803700c400d8a5304fa0c1c51983790f1e0a9454a87cd0fa21e743da873f16ba296c0248a87099e1abc37a85f9062613a40b883ef115216aa024c14314fe0834525823b0436023a00dc01b1526012454a401b8062294c519835506f202345258a7f00362a1c04080a907e208c453a401b89ca14ac3608509015608ec00d85148157086c07587bd0f150236356830704ee0f1404683fb0bbe29d452d861d150e1394638826b2031022e031909a80c3000c5484031951601840188a9480c3294c01880031522018476088f701032a1c42a8a5a80c302043278a431466152c0ba86ad150e464c293844d099e29d403084e91f8902062728a431466464c53a85290fb221c43da8b5d14b603ac4469018806302045218a5301562a2c001825b09ca123c0458307152629fc5198a750a9202b4525803101e2296a056c11b0e9a11d2018c00304b6139401840ab81162a4c54580ab149628cc54382091116296a055c00304b629fc2a480ab09d2123a055c11b0f9a419453f8a3308ea29d2045c0030cce096a018c031019e05fc045408f8006096c272852f0ae2142407480eb00fe1e2a040c0030092096a038c0710d4e0f547d386e71fcd01c6354882f07aa3f5c3768fa88097000c32782f8802700a429880072466284a006c00318c5001e0068369000e0694006923d00e2012c0038181002501c691d800c80931c7c252400d93b60034003836324450036006802913ea01240388307108226b438285510d82283a038c029000e287c20b89ac809327d40068049143e1ab437b837902ea0c1c1a989e701560a245ae907b0f6e270c3d78753043a0232024c0ad001b27d4003802900923b04006907b0316493419a808109ca01c2040c8eb01b208aa006c029001a0c1c00383870a62283c02b870501fe1b1c7fe833303ce0c4c17b400d800e00a41c38a1f0a6205ec1b883251eb2003438f8773011e0e3c31a91f2809300a405e87030e521054065804901861b345628bcd0a620de4040878f178a41ec58e40cb809202fc061c0290936012436a80bd0e061ca43568ffb0c9e139488940bd809200a450f8007082e26b4056c3250157279c1048a0e81030de4183885500ae177c5e680ff04fa3ff41b689b2809302ac003802901020124381864f0e520c1c35683131f6502ae003802901020124381864f0e5204440038bfb0a6202b43818b2717de188c02b8ff301fe192c3ae831320463ff4055833310b102b61b68ffd01fe015c5f74081870e3b042988325023213940c5924d0e520cd42b98509092a44742e586bf208e23b2024c04900523b040568afd01024142024ca1d01860c1c014804920464144394864f187202e635784cf1fc205947d94049941e030c05e8379060e0d4c35784cf00920e543e8873f13921bd436385f901721ca432783130ba1030e061832517f9030e05e8bfd20a202e6014808183e2001c24d875d06260204055885918ca04c41294081800e079c3ae83710dfa0e1c298849b02f619843b986630972220c13a80b90102435422e851b04a20d242b683e6817b) (ReplayFast.packedGroup 6 0x1061008207008248fa05ccff50492171c89e408981be0222009c013133502868f4803c813b0e240a4926700c2001c18985a080eb03ac04e80e902d20b2c0318074812302843258010808f0d7c18a9009039602cc0238e9480d7024403540a99db61b8476c409b805a435c1634089823a3e5a03fc31900350026274800880eb0f9c1f685c100fd01ce8f5831923c20432037cb950d5e2fa202cc055022a192c0618f9280a3014437386df1da9014676f86ed1dad013600c86ad0135001e0038a128057052c26f816e8017002c74e80a91e86013402780511de63cdc79f802b1e7607f47a286e3017100ae74e804f1e6e014479f85f7009a3bcc0548f430dda1b9c7a5908f1e99002e039802900563d1474e80751e7e0f8479e802f00e602a47a1800b1e9a1b7c7a586e71e76016408d806f0e962084078808908be3b74771407380563d14005805901e63cfc2f483e11e7a01cc02b8a13109603a2039ce9d005e02a47a1800b1e9a1b9c79d805902be3b8c23580ee80173a7407c802b1e8a179c02c8e9d01523d0c1ee8d5307c23cf4017879100e63d2c3a585bf0d3e20840ce80f108be11ac4a280d90d863b8c297836b056e45646b0800b040218640fb40f980ea3cfa077c0f1220a208a015c0a91e861ba47a586e31e9a1bbc79d80f9049a3bcc2f9869f0bf2016474e83ef05723b8c01580ef00e61d1439b8d63027903e60548f5c8173424c7a6408988d603c202cc0591d3a02a424d80751e7e17a4044915f006e3bca044c0591d3a126c044405981523d0c7a286e31e9a02a47a180b91de6127c79f85f31e8a126c3748f4f0dde3d2c8b18f3b0f0a3d047a482c9061e3cdc2e982d500b23d1c0f285a90ce641b205cc0b90be63cfc079c0751d3902e624d8f4501523d0c37486ef1e96422c79d408980ea3cfc04483e11e7902260448ef3009a02a47a1802f22b21d047a5408980ea424c79f407581523d0c03a8ef3093e03e402883d1015200141f685770fca03f203ac0a91e8601d40af8f3b00ee02243768f4a80eb01d402880a91e863b8c01580730e8a1d2c335882101e602e40448f4b08da452407840f39dc600ac1e880a91e863bcc0b682e501e5022603a80a90c2e022479e81b507a20fb43a290b50cd6001402880b90b26126c07c80fd0aed02e616482f3017103e603a80891e7a014407c8f3b1e9e0f440548f43000a0fb42e080fd0fd6208407886ed08be03647a540fd87ae0f4c2ed85e308623d2479b8ecb0d1e451a07ccf4f00ea022479e805101fa3d2c07c80290236045c18b809481f30f4405480f91e8503f61e880a91e86172c06c80f988be03c440f90b507ae178c079c1211e6d036608287b280eb3d340548f430fca01d2044c3d10152022205cd14d1e6d02a62748e9d239205040798f3f01723d1406c8f3d0b5a00140548f4d0962022c8c088ab1e9102a605c8f4501b23cf42d680050baa17ec36e80a90cfe45aa079c0d901720f441f440d99d3a0f7c79f805101723d142eb800509c2139c06c81651dc600ac014806f01d60bf415f88491e8e16a433f85fa81b300147a28f3b0dca1bac7a78f4d1e96458c1df9181028d02e674e800509d23d3c1f18f3f07ca3cf401783cd00523d2408d80b8818b046c3988f4e815b045446440a99ed203f202bc4df00ad028630e812e80370e3400d40818d160202049c09301e5027e04f86ce801f003c1934095820a1caa048c3bd093e127477e406b9df20ef42508f8480d315e491940158bee01a42a79070801331741f34001800200241f7801500d63174074406b80d648cc08d401580020f9c004c4e9023500060048001090a0052004c00901d10056075806b06de029c3084009801203e4075400981d601ac004903706de184404f8001023603a405580ad002a043c408401581d200241b78001206e027c035811b015602b4141871d2466090c308809521e604fc87a8f590436037c0708063023e006c5fd80a920321b5405f8bdd1ede3f3c7df8ead0886054a000c06b06de1c7430e80010e3240dc08d856d01d60254308847f01210026035836f001212148c9861101d5002617f811b21ea3d64035836f21e603ac04a80a7013e184406286bb0d660554919801b02d215dc074888d026a005438780bb0f121b5405f80a10022002413680d917622fc4567922d177105561d8811a801305541f6820300ce08e4004888882ab0dbc0ff82650c662012025c04b17d5054e1a0802d0f190546035852f005101fe09683ce80f72104509402580ca07f409a814502a203ac074807f00f600920a8c135029f266c07a8028829b1f244cc41478d2601520a0c0e9005104d674f812183fa0fb208cc11900c103ee07580e9012a2132050c095037203ec050411984aa004a089c71f0a65044639284a48213137c0b44107820a026a068c0eb0c1203a434b869901a203340c18678820b046c01441018022036606c86770cea3e1a07ed1811e8902f6274810881731a3c393406b8a5e046a024c0490f4900c605c80bd0062046c03540cb8236041a035c6710e5a047406f8140806302e40dd806b006201ac05c8671017a046c396817d023a037c08b864f1fed01ae10f80b90ce202f403540c786ce09241628244817b02f440c805a817b02e402284b70a1602f4311835d01a209f403080c70e1621f43eb926b118a)) (q (ReplayFast.packedGroup 6 0xc448c2817102de0d84179853f008100762f48017063600dc0b7401780aa005c18d8086802f0c6c001808f002e05c4028816f028a0074041804d00fa01ec0138021097a007c0988f9f005a3f0a00fc04702761e0200ec50500b9005601e8087002a007401c838500da0e6c1b08019805e00c400f4015810e001c01e806102e203dc0ae806700ca0f9c10083a50d1200aa001c05901d600f405080e90006182402b807307de022c34982bf0032005402740598006001c4cd4057807a0a42019c2490065010e18c8344806704e44e14003807a0154047800302e205bc01084bd0c120fbc0218cf500e100861f683e7008600ca001c08f00aa00f4034805700060164304858d07de16cc1e74003829e03ac01e806900060c6407f807d009a13041ed83d100ae0174282808f00f60154044808d012a04ec0408021161a03a405d80e1146629d45298a7f152a2a1c32c841b07e2153473e8a5b10e20b9c58c9065087d020605a803b014202da034c03d004a023c02a860907de3fd4057405193fe28242218a1c8097012c5dc8bf111322b3a024c21b0c9602d4024403f802e0134304807880671704034402b80a202a47694027802e00a401f80a3002e00a402e8151004e026402a803f013a1a441f380970066192c040850500fa01ec046804d02de027c015903f00f100ae075801707ce05bc0a2802b012e01ec83480dd010a318421e409f828a005c0268283013e00ec09d824301620804059927520d1026602e8055007e0274245403f802e05a40b88025013200fc02e802700aa3fd4101403f8132015402e8419007e0afc0138ff5002e05c417f802902a2147403e808d009a17e41f08691097e192c36380c7063626344eb86f110ca21cc0a64099802e05c404c80288147017402a8017013a026604c83ee813b010c20c40998d220c6c03b40038212000a004c009000502560888002805700ac0014015802a000a047c08f0005024e8b48002811b03d400140898226000a043c0bd0005015e02b80028107050c001406980d2000a03ec0ab000501ee046800280f304dc001407788aa000a036d1df00050186215800280bb48cc001405ba226000a02ccec10005015626b8002809f1b04001404d8a9e000a022c52b000500f627480028073154400140318e4a000a017c723000500a62bb8002804f14b4001401f80f6024200bc4dd00050036271800380c200a4096801f002e000c02a8029020a009c00681150c9604947c98fef0cf63f92006c02700c2007c014828118e6005c00180550052041409281170c9e00347f4867b1fed009e0308017000600a4082802701c60db40518c7309b2061c05c85f10bde0fac0b28206804f0414001864b022a007c01480cb0006007c02a80c3003e005c9408038803f000c0828220802f007c01381e7004e005c4898060805b1b9c00840178006007c02a8017018600a401880fa802f007c0fe8003005204940fd80c51d4a3dfc01680770e8e205c840865f1f36005c7c083e51f1e00bc3738f9c805f181c013801f020a0bcc4a2927f2215005e00181050b7642dc00b83ff04360162013c0450f4600e2011c381201a461200fc04f003e000c0828095004600bc02c4023804600f403085bd03fe009a01ec02900c2028c0ff8248803f008c0148105007a07fc0268d170a1e007c1b08038809b008c0ff803d000601540148105009a034c0278bfd04fa002c04a8f93022a08bc08180a51d75013e18d8022809b016c01181ff0c0e00f400180550c4601147b68eab1eee093c016804f020a34843a38745210219ac17181e31f7a15ec2f083e107c607240088fb91fba0a7488587911fe5011600181050e4d00f62de8003020a011432686470c2648ac01e40458006041457f8088807b035401c4023804600a4100803d048603aa01ec00300460414325802f805203ac0528060804f000c08280290b3a084c2054023840200a401191930052008c01380c100c1009e2e1802908e2076a011c003020a487c01385f90006041408a8029024a02b47bb8f931d560e445fe80db019e14a48f488790fee2174011800300aa224c221802f24221a1a013c04d007a000c014812500aa041401c8107003e18840138f9304f60112026c003020a487a00cc07d0405000e0308003007200a48fd8107006202640418119055e027407388710ffe2184072802923f6024a001c0611226011401480cd0032000c083838d020a00a401c872b00b600f4093862703c20c4c7d7804d199a01b47d9401980060e3401482310071000e083838d020a00e4395805b004e09dc00180610052041419080c88007016c01382770062000c01e85290b6201740438061243a006201cc0790072041c06880830052018407181410176039401481990eda21cc096809c81a300a404480eb00c2029404940798062026201cc0d101120414395807909c2182401c40d1808a00a4013827700b6033612a80608113011408280550e5a0224082872d020e03340148055020a0184071805b0c463e4c32581331896071c33e907f06620cd4085881104e5033602a8045005209f402d80e300c1032613f800c8113022413d8026814306bc074409d8142016a01cc3d9007100c6014809d0062015406480d9012a0342064c0e9019a03244838319021a059c0fc8c590bd6074206cc28f00c1) (q (ReplayFast.packedGroup 4 0x16c01e800507da0fbc0438151000201740218e9f0405001601e80a100fa03a407580070006001402280d700b60c94000878a800b00f405080e9010e03ac0038003001605a401d8005033e0434158806307ce14dc15f805300b50016075800d002a03a4004803d001605a403a80eb002a006c04381ff000e03a405d807b0006005c040809318ba170400c804b0daa02fc0fe800f002212b482386c3003a0014035806e800b1a0c002809b1d4d00767cc86831fa1006601e9018802f005401e800b02d203ac01d80e9014e317429b4015800e000c03b400b800e00fc005400f81d202ec0038003009602fc0804009857e0022005c03d010e07fc303860106320c4c074805f004a03ac141812b00520bfc003800300f21ca436a8039246e00240ae907100fe0afc0768bfb017e004408090470d86003c341800b1f1a3e646e28dc91d463dc40918f84801f00f40028ee71f8e00d47e8400d8072001c001803d00f1001e01e8007052e005c0038e9f07d9001e00b8003003a007c00a838106220c74263808702e2001c8c2853f00460d840fd800d0c9602d44e1809100661b9c024400d801a003c0944015803a007c00b80290636021c0b7802100321d9400a4021803e00a418d817102de03dc00b8087000e00340078015243204a200fc0170daa) (ReplayFast.packedGroup 0 0x4c01e80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32651 : (runProg 6 (evenMask 217) (s32651,get4 s32651 0) p32651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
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
  intro h8 h14 h20 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R Z4876 u8 8) u103 103),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1925,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1925,Z1925⟩,⟨(R u100 (R u84 Z2664 84) 100),Z6542,(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3990 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5172 u14 14),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2170,(R (R Z6000 u68 68) u104 104),Z2170,Z2170⟩,⟨Z2853,Z6692,Z2853,Z2853⟩⟩,⟨⟨Z469,(R Z4392 u103 103),Z469,Z469⟩,⟨Z1414,Z5420,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6194,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7390,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4718 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),Z6414,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3493,(R (R Z7651 u64 64) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1099,(R Z5058 u14 14),Z1099,Z1099⟩,⟨(R Z1973 u104 104),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2748,Z6580,Z2748,Z2748⟩⟩,⟨⟨Z286,(R (R (R Z4047 u8 8) u63 63) u127 127),Z286,Z286⟩,⟨Z1321,Z5218,Z1321,Z1321⟩,⟨Z2199,Z6034,Z2199,Z2199⟩,⟨(R u113 Z2927 113),(R Z6809 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z502,(R (R Z4468 u63 63) u127 127),Z502,Z502⟩,⟨(R u29 Z1472 29),Z5457,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z6254,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3305,(R (R Z7466 u80 80) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R Z772 u80 80),(R Z4773 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5624 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6450 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3542,Z7712,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,(R Z5100 u14 14),Z1139,Z1139⟩,⟨Z2032,(R (R Z5862 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2778,(R Z6618 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z316,Z4195,Z316,Z316⟩,⟨Z1356,(R Z5250 u103 103),Z1356,Z1356⟩,⟨Z2237,Z6090,Z2237,Z2237⟩,⟨(R Z2995 u124 124),Z7029,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4552 u63 63) u127 127),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1492 93),Z5488,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R Z6315 u80 80),Z2382,Z2382⟩,⟨Z3335,(R (R Z7504 u88 88) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z900,(R Z4811 u8 8),Z900,Z900⟩,⟨(R Z1736 u36 36),(R Z5681 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2551 113),(R Z6482 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3586,Z7794,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1169,(R Z5141 u14 14),Z1169,Z1169⟩,⟨Z2138,(R Z5968 u68 68),Z2138,Z2138⟩,⟨Z2817,Z6658,Z2817,Z2817⟩⟩,⟨⟨(R Z352 u103 103),Z4326,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1389,(R Z5286 u103 103),Z1389,Z1389⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6146,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u60 Z3056 60),(R Z7200 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4643 u103 103),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1528 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2456 u64 64),(R Z6370 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3412,(R Z7543 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z957 u20 20),(R Z4842 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u100 Z1847 100),(R Z5726 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2590 49),Z6512,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3639,(R Z7831 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1940,(R (R Z5801 u63 63) u127 127),Z1940,Z1940⟩,⟨(R u100 (R u84 Z2673 84) 100),Z6550,(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4006 u8 8),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1255 29),(R Z5181 u14 14),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,(R Z6008 u68 68),Z2178,Z2178⟩,⟨(R Z2864 u64 64),Z6702,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4418 u63 63) u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5436,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2318 109),Z6210,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3181 u64 64),(R Z7409 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4751 u8 8) u14 14),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z6422,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R (R Z5065 u14 14) u103 103),Z1108,Z1108⟩,⟨Z1978,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1978,Z1978⟩,⟨Z2757,Z6590,Z2757,Z2757⟩⟩,⟨⟨Z290,(R Z4132 u14 14),Z290,Z290⟩,⟨Z1330,Z5226,Z1330,Z1330⟩,⟨Z2211,(R Z6054 u88 88),Z2211,Z2211⟩,⟨Z2946,(R Z6876 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z510,(R (R Z4511 u63 63) u127 127),Z510,Z510⟩,⟨(R u29 Z1476 29),(R Z5473 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2337 45),(R Z6262 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7481 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z787,(R Z4779 u8 8),Z787,Z787⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5637 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6458 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3547,Z7721,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R Z1144 u88 88),(R Z5111 u14 14),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2053 u8 8) u36 36),(R (R Z5871 u63 63) u127 127),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2783,(R Z6624 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z328,(R Z4222 u103 103),Z328,Z328⟩,⟨Z1360,(R Z5260 u103 103),Z1360,Z1360⟩,⟨Z2241,(R Z6098 u64 64),Z2241,Z2241⟩,⟨(R u60 Z3002 60),(R Z7080 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u76 Z544 76),Z4603,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1496 93),Z5497,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),(R Z6341 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3353,(R Z7508 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4818 u8 8) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u100 Z1753 100),(R (R Z5697 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2555 113),(R Z6487 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3595,(R Z7809 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,(R (R (R Z5147 u14 14) u63 63) u127 127),Z1192,Z1192⟩,⟨Z2150,(R Z5980 u68 68),Z2150,Z2150⟩,⟨(R Z2836 u103 103),Z6666,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R Z4338 u103 103),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1396,Z5292,Z1396,Z1396⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6155,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u60 Z3066 60),Z7285,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),Z4659,(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u93 Z1532 93),Z5536,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2460 u64 64),Z6378,(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3427,Z7553,Z3427,Z3427⟩⟩,⟨⟨(R u84 Z968 84),(R Z4850 u8 8),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),Z5732,(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨(R u113 Z2604 113),Z6520,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3645,(R Z7841 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R Z4890 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,Z5807,Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z6558,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4019 u8 8) u103 103),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1286 93),(R (R (R Z5186 u14 14) u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,(R Z6017 u68 68),Z2182,Z2182⟩,⟨Z2877,(R Z6710 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z491,Z4435,Z491,Z491⟩,⟨(R u76 Z1445 76),(R (R Z5442 u63 63) u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2322 109),Z6220,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3196,(R (R Z7432 u80 80) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z724,(R (R (R Z4760 u8 8) u14 14) u103 103),Z724,Z724⟩,⟨Z1623,(R Z5600 u103 103),Z1623,Z1623⟩,⟨(R u113 Z2510 113),Z6430,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3527,(R Z7680 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,(R Z5071 u14 14),Z1116,Z1116⟩,⟨Z1984,Z5843,Z1984,Z1984⟩,⟨Z2768,(R Z6598 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z295,(R Z4163 u14 14),Z295,Z295⟩,⟨Z1345,Z5233,Z1345,Z1345⟩,⟨Z2223,(R Z6070 u104 104),Z2223,Z2223⟩,⟨Z2965,Z6948,Z2965,Z2965⟩⟩,⟨⟨Z528,(R Z4522 u103 103),Z528,Z528⟩,⟨(R u93 Z1484 93),Z5477,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z6278,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3316 u124 124),(R Z7486 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R (R (R Z803 u8 8) u12 12) u14 14),(R Z4800 u8 8),(R (R (R Z803 u8 8) u12 12) u14 14),(R (R (R Z803 u8 8) u12 12) u14 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5649 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6466 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3566,Z7730,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1149,(R Z5125 u14 14),Z1149,Z1149⟩,⟨(R u45 Z2090 45),Z5931,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2787,Z6634,Z2787,Z2787⟩⟩,⟨⟨Z334,Z4235,Z334,Z334⟩,⟨Z1368,Z5266,Z1368,Z1368⟩,⟨(R u60 Z2248 60),Z6118,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7117 u64 64) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z548 76),Z4615,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1500,(R (R Z5502 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z6350,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3363,(R Z7514 u104 104),Z3363,Z3363⟩⟩,⟨⟨(R u84 Z923 84),(R Z4826 u8 8),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,(R Z5717 u103 103),Z1765,Z1765⟩,⟨Z2575,Z6496,Z2575,Z2575⟩,⟨Z3616,(R Z7815 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3873,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R Z1196 u88 88),(R Z5161 u14 14),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,(R (R Z5984 u68 68) u88 88),Z2156,Z2156⟩,⟨Z2840,Z6676,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z420 1),Z4351,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,Z5299,Z1404,Z1404⟩,⟨(R u45 Z2300 45),(R Z6166 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7306 u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R Z4672 u63 63) u127 127),(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R u93 Z1536 93),Z5553,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6394,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3464,(R Z7576 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z979,(R Z4855 u8 8),Z979,Z979⟩,⟨(R u45 Z1873 45),Z5739,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),Z6528,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3671,Z7846,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1091,Z1091⟩,⟨Z1967,(R (R Z5816 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z6566 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z281,(R Z4034 u8 8),Z281,Z281⟩,⟨(R u93 Z1299 93),Z5211,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2187,(R Z6024 u68 68),Z2187,Z2187⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6791 u68 68) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z498 76),Z4451,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5450,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2326 109),Z6244,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,(R Z7451 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z750,(R (R Z4766 u8 8) u14 14),Z750,Z750⟩,⟨(R Z1630 u64 64),Z5606,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2514 113),Z6442,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3533,(R Z7685 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R Z5093 u14 14),Z1127,Z1127⟩,⟨Z1996,(R (R Z5852 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2773,(R Z6610 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z299,(R (R (R Z4185 u14 14) u63 63) u127 127),Z299,Z299⟩,⟨Z1352,(R Z5239 u103 103),Z1352,Z1352⟩,⟨Z2232,Z6080,Z2232,Z2232⟩,⟨Z2990,(R Z6975 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z533 u12 12),Z4540,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),(R Z5482 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R Z6298 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,(R Z7493 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4805 u8 8) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,Z5659,Z1729,Z1729⟩,⟨(R u49 Z2531 49),(R Z6474 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3575,(R Z7762 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1158,(R Z5136 u14 14),Z1158,Z1158⟩,⟨(R u109 Z2121 109),(R Z5958 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2808 u63 63),Z6648,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R Z348 u103 103),Z4314,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1376,Z5279,Z1376,Z1376⟩,⟨(R u100 Z2270 100),Z6131,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7155,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z556,(R Z4628 u103 103),Z556,Z556⟩,⟨(R u29 Z1505 29),(R Z5524 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2442,Z6362,Z2442,Z2442⟩,⟨Z3375,(R Z7539 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z927,(R Z4836 u8 8),Z927,Z927⟩,⟨(R u100 Z1799 100),Z5721,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2579 49),(R Z6504 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3620,Z7824,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3877,Z194,Z194⟩,⟨Z1205,(R (R Z5166 u14 14) u103 103),Z1205,Z1205⟩,⟨Z2160,(R Z5992 u68 68),Z2160,Z2160⟩,⟨Z2846,Z6682,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),Z4363,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z5308,Z1409,Z1409⟩,⟨(R u45 Z2306 45),Z6182,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7334 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4703,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1556 29),(R Z5560 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6406,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3471,(R Z7638 u88 88),Z3471,Z3471⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4869 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u109 Z1905 109),Z5748,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z6536,Z2628,Z2628⟩,⟨Z3677,(R Z7851 u64 64),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R Z4878 u8 8) u103 103),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1930,Z5796,Z1930,Z1930⟩,⟨(R u100 Z2666 100),Z6544,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3991 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5174 u14 14),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2171,(R Z6002 u68 68),Z2171,Z2171⟩,⟨Z2856,Z6694,Z2856,Z2856⟩⟩,⟨⟨Z479,Z4403,Z479,Z479⟩,⟨(R u60 Z1417 60),Z5431,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2315 109),Z6196,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,Z7395,Z3158,Z3158⟩⟩,⟨⟨Z714,(R (R Z4719 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1581 93),Z5575,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2495 49),Z6416,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,(R Z7653 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R Z5059 u14 14),Z1101,Z1101⟩,⟨(R Z1974 u104 104),(R Z5828 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2749,Z6582,Z2749,Z2749⟩⟩,⟨⟨Z287,(R (R (R Z4048 u8 8) u63 63) u127 127),Z287,Z287⟩,⟨Z1322,Z5220,Z1322,Z1322⟩,⟨Z2204,Z6038,Z2204,Z2204⟩,⟨(R u113 Z2928 113),(R (R Z6827 u68 68) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z503,Z4479,Z503,Z503⟩,⟨(R u29 Z1473 29),Z5458,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6255,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,(R Z7471 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R Z773 u80 80),(R Z4775 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5631 u63 63) u103 103) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R Z6452 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3543,Z7715,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R (R (R Z5101 u14 14) u63 63) u127 127),Z1140,Z1140⟩,⟨Z2033,Z5864,Z2033,Z2033⟩,⟨Z2780,(R Z6619 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z320,Z4196,Z320,Z320⟩,⟨Z1357,Z5251,Z1357,Z1357⟩,⟨Z2238,Z6092,Z2238,Z2238⟩,⟨(R Z2996 u124 124),(R Z7033 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4595,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1493 93),Z5492,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R Z6323 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R Z7505 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z901,(R (R (R Z4812 u8 8) u63 63) u127 127),Z901,Z901⟩,⟨(R u100 Z1749 100),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2552 113),(R Z6484 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3589,(R Z7798 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,(R Z5142 u14 14),Z1172,Z1172⟩,⟨Z2144,(R (R Z5970 u68 68) u80 80),Z2144,Z2144⟩,⟨Z2820,Z6660,Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4327,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1391,(R Z5288 u103 103),Z1391,Z1391⟩,⟨(R u100 Z2279 100),Z6148,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u60 Z3060 60),(R Z7203 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1529 93),Z5533,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2457,(R Z6371 u104 104),Z2457,Z2457⟩,⟨Z3413,(R Z7544 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z959 u20 20),(R Z4844 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u100 Z1852 100),(R Z5727 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2591 49),Z6514,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3641,Z7835,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1044 29),(R Z4884 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z5803,Z1943,Z1943⟩,⟨Z2681,Z6552,Z2681,Z2681⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4013 u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1260 29),(R (R (R Z5182 u14 14) u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2179,(R Z6010 u68 68),Z2179,Z2179⟩,⟨Z2867,Z6704,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4419 u63 63) u127 127),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1440,Z5437,Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6212,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3182 u64 64),(R (R Z7410 u64 64) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4753 u8 8) u14 14),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),Z5596,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z6424,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,(R Z7668 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1109,(R Z5066 u14 14),Z1109,Z1109⟩,⟨Z1980,Z5839,Z1980,Z1980⟩,⟨Z2762,Z6592,Z2762,Z2762⟩⟩,⟨⟨Z291,(R Z4136 u14 14),Z291,Z291⟩,⟨Z1332,(R Z5227 u103 103),Z1332,Z1332⟩,⟨Z2212,Z6058,Z2212,Z2212⟩,⟨(R u60 Z2958 60),(R (R Z6877 u64 64) u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z512,(R (R Z4512 u63 63) u127 127),Z512,Z512⟩,⟨(R u29 Z1477 29),Z5474,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z6270,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7482 u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z798 u8 8) u12 12) u14 14),(R Z4782 u8 8),(R (R (R Z798 u8 8) u12 12) u14 14),(R (R (R Z798 u8 8) u12 12) u14 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5642 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6460 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3550,(R Z7722 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z5114 u14 14) u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2056 u8 8) u36 36),Z5899,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2784,(R (R Z6626 u64 64) u104 104),Z2784,Z2784⟩⟩,⟨⟨Z329,(R Z4223 u103 103),Z329,Z329⟩,⟨Z1362,Z5261,Z1362,Z1362⟩,⟨Z2242,Z6102,Z2242,Z2242⟩,⟨(R u60 Z3007 60),(R Z7083 u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u76 Z545 76),Z4606,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1497 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z6342 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3355,(R Z7509 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u84 Z920 84),(R Z4821 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u100 Z1754 100),(R (R Z5701 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2556 113),(R Z6488 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,(R Z7810 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3864,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1193,(R (R Z5157 u14 14) u103 103),Z1193,Z1193⟩,⟨Z2151,(R (R Z5981 u68 68) u88 88),Z2151,Z2151⟩,⟨(R (R Z2837 u103 103) u127 127),Z6668,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z4340 u103 103),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1400,Z5294,Z1400,Z1400⟩,⟨(R u45 Z2297 45),Z6156,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3067 60),(R Z7286 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4667,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1533 93),Z5537,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2461 u64 64),Z6382,(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3460,Z7559,Z3460,Z3460⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4851 u8 8) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u100 (R Z1868 u68 68) 100),Z5734,(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩,⟨(R u113 Z2605 113),Z6522,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,(R Z7842 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,Z5809,Z1949,Z1949⟩,⟨(R u113 Z2714 113),Z6560,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z275,(R Z4023 u8 8),Z275,Z275⟩,⟨(R u93 Z1287 93),(R (R (R Z5189 u14 14) u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2183,(R Z6018 u68 68),Z2183,Z2183⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6712 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z492,Z4436,Z492,Z492⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5443,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2323 109),(R Z6230 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3197,(R (R (R Z7433 u64 64) u80 80) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z729,(R (R Z4761 u8 8) u14 14),Z729,Z729⟩,⟨Z1627,Z5601,Z1627,Z1627⟩,⟨(R u113 Z2511 113),Z6434,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,(R (R Z7681 u64 64) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1117,(R (R (R Z5072 u14 14) u63 63) u127 127),Z1117,Z1117⟩,⟨Z1985,Z5845,Z1985,Z1985⟩,⟨Z2769,(R Z6602 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z296,(R Z4164 u14 14),Z296,Z296⟩,⟨Z1347,(R (R Z5234 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2224,(R Z6072 u104 104),Z2224,Z2224⟩,⟨Z2978,(R Z6951 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z529,Z4527,Z529,Z529⟩,⟨(R u93 Z1485 93),Z5479,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z6280,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3317,(R (R Z7487 u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4801 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5652 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6468 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3570,(R Z7731 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1153,(R (R (R Z5126 u14 14) u63 63) u127 127),Z1153,Z1153⟩,⟨(R u109 Z2110 109),Z5935,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,Z6638,Z2797,Z2797⟩⟩,⟨⟨Z340,Z4247,Z340,Z340⟩,⟨Z1369,(R (R Z5267 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u60 Z2254 60),(R Z6122 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7121,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z550,(R (R Z4618 u63 63) u127 127),Z550,Z550⟩,⟨(R u29 Z1501 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R Z6354 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3368,Z7517,Z3368,Z3368⟩⟩,⟨⟨(R u84 Z924 84),(R Z4827 u8 8),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1787 u36 36),Z5718,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2576 49),Z6498,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3617,(R (R Z7816 u64 64) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3874,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1198 u88 88),(R Z5163 u14 14),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2157,(R Z5986 u68 68),Z2157,Z2157⟩,⟨Z2841,Z6678,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z421 1),Z4354,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1406,Z5301,Z1406,Z1406⟩,⟨(R u45 Z2301 45),(R Z6167 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7308 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4691 u63 63) u127 127),Z618,Z618⟩,⟨Z1553,Z5555,Z1553,Z1553⟩,⟨(R Z2484 u80 80),(R Z6398 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3465,(R (R Z7577 u64 64) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z980,(R Z4857 u8 8),Z980,Z980⟩,⟨(R u45 Z1879 45),Z5741,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2615 113),(R Z6532 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3672,(R Z7847 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z4899 u8 8),Z1095,Z1095⟩,⟨Z1969,(R Z5817 u103 103),Z1969,Z1969⟩,⟨Z2731,(R Z6570 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z282,(R Z4043 u8 8),Z282,Z282⟩,⟨Z1304,Z5213,Z1304,Z1304⟩,⟨Z2189,(R (R Z6026 u64 64) u68 68),Z2189,Z2189⟩,⟨Z2893,(R (R (R Z6792 u64 64) u68 68) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z499 76),Z4463,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5452,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2328 109),(R Z6246 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,(R Z7459 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z767,(R (R (R (R Z4767 u8 8) u14 14) u63 63) u127 127),Z767,Z767⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5607 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3534,(R (R Z7686 u64 64) u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z5094 u14 14) u103 103),Z1128,Z1128⟩,⟨Z1999,(R (R Z5856 u63 63) u127 127),Z1999,Z1999⟩,⟨Z2774,(R Z6612 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z300,(R (R (R Z4186 u14 14) u63 63) u127 127),Z300,Z300⟩,⟨Z1353,Z5243,Z1353,Z1353⟩,⟨Z2233,Z6082,Z2233,Z2233⟩,⟨Z2991,(R (R Z6981 u64 64) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z534 u12 12),Z4547,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1489 93),(R Z5484 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),(R Z6310 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3325,(R Z7501 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4806 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,Z5661,Z1730,Z1730⟩,⟨(R u49 Z2532 49),(R Z6476 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3578,Z7789,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3827,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1160,(R (R (R Z5137 u14 14) u63 63) u127 127),Z1160,Z1160⟩,⟨(R u109 Z2122 109),(R Z5962 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2810,(R Z6650 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R Z349 u103 103),Z4316,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1377,Z5281,Z1377,Z1377⟩,⟨(R u76 Z2272 76),Z6134,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3051 u127 127),Z7156,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z557,(R Z4630 u103 103),Z557,Z557⟩,⟨(R u29 Z1507 29),Z5525,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2446,Z6366,Z2446,Z2446⟩,⟨Z3382,(R Z7540 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z934,(R (R (R Z4837 u8 8) u63 63) u127 127),Z934,Z934⟩,⟨(R u100 Z1800 100),Z5723,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2587 49),Z6506,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3632,Z7825,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1210,(R (R Z5168 u14 14) u103 103),Z1210,Z1210⟩,⟨Z2161,(R Z5994 u68 68),Z2161,Z2161⟩,⟨Z2847,Z6683,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4366 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R (R Z5309 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2307 45),Z6184,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7336 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4707 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5562 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6408,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,(R Z7639 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4872 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1906 109),(R (R Z5749 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z6538 u104 104),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,⟨Z3680,(R Z7852 u64 64),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R (R Z4879 u8 8) u103 103),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1936,Z5798,Z1936,Z1936⟩,⟨(R u84 Z2667 84),Z6546,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z244,(R Z3994 u8 8),Z244,Z244⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5176 u14 14),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2176,(R Z6004 u68 68),Z2176,Z2176⟩,⟨Z2859,Z6696,Z2859,Z2859⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4406,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u60 Z1420 60),Z5434,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2316 109),Z6198,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3179 u64 64),(R Z7396 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z715,(R (R Z4731 u63 63) u127 127),Z715,Z715⟩,⟨(R u93 Z1582 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),(R Z6418 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3496,(R Z7658 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,(R Z5062 u14 14),Z1102,Z1102⟩,⟨Z1975,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1975,Z1975⟩,⟨Z2750,Z6586,Z2750,Z2750⟩⟩,⟨⟨Z288,(R Z4122 u14 14),Z288,Z288⟩,⟨Z1327,(R (R Z5221 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2209,Z6046,Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z504,Z4487,Z504,Z504⟩,⟨(R u29 Z1474 29),Z5459,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),Z6256,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3310,(R Z7472 u80 80),Z3310,Z3310⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4776 u8 8) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5633,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6454 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,Z7716,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),(R Z5104 u14 14),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2038,(R (R Z5865 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2781,(R Z6620 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z321 u8 8),Z4203,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1358,(R (R Z5257 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2239,Z6094,Z2239,Z2239⟩,⟨(R Z2998 u124 124),(R Z7035 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4596,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1494 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),(R Z6330 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,(R Z7506 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z904 u20 20),(R Z4815 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u100 Z1750 100),(R (R Z5692 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2553 113),(R Z6485 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,(R Z7800 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,(R Z5144 u14 14),Z1187,Z1187⟩,⟨Z2145,(R Z5974 u68 68),Z2145,Z2145⟩,⟨(R (R Z2834 u103 103) u127 127),Z6662,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4334,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1394,(R Z5290 u103 103),Z1394,Z1394⟩,⟨(R u76 Z2281 76),Z6150,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u60 Z3061 60),(R Z7207 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z607 76),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1530 93),(R Z5534 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2458 u64 64),(R Z6372 u104 104),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3417,(R (R Z7545 u64 64) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z960 u20 20),(R Z4847 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u100 Z1858 100),(R Z5730 u103 103),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2602 113),Z6516,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3642,(R Z7836 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1056 29),(R Z4887 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1945,Z5805,Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6554,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4015 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1261 29),(R Z5183 u14 14),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2180,(R Z6014 u68 68),Z2180,Z2180⟩,⟨Z2868,(R Z6705 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4420 u63 63) u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u84 Z1441 84),Z5439,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2320 109),Z6214,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,(R Z7421 u80 80),Z3183,Z3183⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4757 u8 8) u14 14),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,(R (R Z5597 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6426,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,(R Z7671 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1111,(R Z5067 u14 14),Z1111,Z1111⟩,⟨Z1982,Z5841,Z1982,Z1982⟩,⟨Z2763,Z6594,Z2763,Z2763⟩⟩,⟨⟨Z293,(R Z4146 u14 14),Z293,Z293⟩,⟨Z1337,Z5228,Z1337,Z1337⟩,⟨Z2217,Z6062,Z2217,Z2217⟩,⟨(R u60 Z2959 60),(R Z6879 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z524,Z4517,Z524,Z524⟩,⟨(R u29 Z1479 29),Z5475,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2357 109),Z6272,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3314 u127 127),(R Z7484 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R (R (R Z799 u8 8) u12 12) u14 14),(R (R (R Z4783 u8 8) u63 63) u127 127),(R (R (R Z799 u8 8) u12 12) u14 14),(R (R (R Z799 u8 8) u12 12) u14 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5645,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3563,Z7725,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),(R Z5115 u14 14),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5907 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2785,Z6630,Z2785,Z2785⟩⟩,⟨⟨Z331,(R Z4224 u103 103),Z331,Z331⟩,⟨Z1363,Z5262,Z1363,Z1363⟩,⟨Z2243,Z6106,Z2243,Z2243⟩,⟨(R u60 Z3009 60),(R Z7087 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4608,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1498 93),Z5499,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2397 45),(R Z6343 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3357,(R Z7510 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u84 Z921 84),(R Z4822 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1756,(R (R Z5704 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,(R (R Z7811 u64 64) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3866,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1194,(R Z5158 u14 14),Z1194,Z1194⟩,⟨Z2152,(R (R Z5982 u68 68) u88 88),Z2152,Z2152⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6670 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z406,Z4342,Z406,Z406⟩,⟨Z1401,Z5296,Z1401,Z1401⟩,⟨(R u45 Z2298 45),Z6158,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3068 60),(R Z7298 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4668,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u93 Z1534 93),Z5540,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2467,Z6386,Z2467,Z2467⟩,⟨Z3462,(R Z7560 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z970 84),(R Z4852 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u104 104),Z5736,(R (R u100 (R Z1869 u68 68) 100) u104 104),(R (R u100 (R Z1869 u68 68) 100) u104 104)⟩,⟨(R u113 Z2612 113),Z6524,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3649,Z7844,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R Z4894 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,(R (R Z5810 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u113 Z2719 113),Z6562,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,(R Z4029 u8 8),Z276,Z276⟩,⟨(R u93 Z1292 93),(R (R (R Z5192 u14 14) u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2184,(R Z6020 u68 68),Z2184,Z2184⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6766 u68 68),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z496 76),Z4443,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u84 Z1450 84),Z5445,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2324 109),Z6238,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3198,(R Z7442 u80 80),Z3198,Z3198⟩⟩,⟨⟨Z747,(R (R Z4763 u8 8) u14 14),Z747,Z747⟩,⟨(R Z1628 u64 64),Z5602,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),Z6438,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3530,(R Z7683 u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,(R Z5090 u14 14),Z1119,Z1119⟩,⟨Z1987,(R (R Z5846 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2771,(R Z6606 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z297,(R Z4170 u14 14),Z297,Z297⟩,⟨Z1348,Z5236,Z1348,Z1348⟩,⟨Z2225,Z6074,Z2225,Z2225⟩,⟨Z2979,Z6952,Z2979,Z2979⟩⟩,⟨⟨Z530,Z4535,Z530,Z530⟩,⟨(R u93 Z1486 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),Z6286,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3318,(R (R Z7488 u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4802 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5654,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6470 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,(R Z7732 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,(R Z5127 u14 14),Z1154,Z1154⟩,⟨(R u109 Z2115 109),Z5939,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2803,Z6644,Z2803,Z2803⟩⟩,⟨⟨Z343,(R (R Z4251 u63 63) u127 127),Z343,Z343⟩,⟨Z1370,(R Z5277 u103 103),Z1370,Z1370⟩,⟨(R (R Z2264 u12 12) u36 36),Z6126,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7125,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z551,(R (R Z4619 u63 63) u127 127),Z551,Z551⟩,⟨(R u29 Z1502 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6356 u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3370,(R Z7523 u104 104),Z3370,Z3370⟩⟩,⟨⟨(R u84 Z925 84),(R Z4829 u8 8),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1788 u36 36),Z5719,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2577 49),Z6500,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3618,Z7820,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3875,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1200,(R (R (R Z5164 u14 14) u63 63) u127 127),Z1200,Z1200⟩,⟨Z2158,(R Z5988 u68 68),Z2158,Z2158⟩,⟨Z2843,Z6680,Z2843,Z2843⟩⟩,⟨⟨Z429,Z4355,Z429,Z429⟩,⟨Z1407,(R (R Z5302 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R Z6174 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7312 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4692 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6402 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3467,Z7625,Z3467,Z3467⟩⟩,⟨⟨Z982,(R (R (R Z4858 u8 8) u63 63) u127 127),Z982,Z982⟩,⟨(R u45 Z1880 45),(R (R Z5742 u63 63) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2616 113),Z6534,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3674,(R Z7848 u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,(R (R (R Z4900 u8 8) u63 63) u127 127),Z1096,Z1096⟩,⟨(R Z1971 u104 104),(R (R (R Z5822 u63 63) u103 103) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2734,(R Z6572 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z284,(R (R (R Z4045 u8 8) u63 63) u127 127),Z284,Z284⟩,⟨Z1307,Z5215,Z1307,Z1307⟩,⟨Z2197,(R (R Z6028 u64 64) u68 68),Z2197,Z2197⟩,⟨Z2916,(R (R Z6794 u68 68) u88 88),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z500 76),Z4464,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1470 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R Z6248 u88 88),Z2329,Z2329⟩,⟨Z3209,(R (R Z7460 u64 64) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z768,(R Z4769 u8 8),Z768,Z768⟩,⟨(R Z1654 u88 88),Z5618,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),(R Z6446 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3536,(R (R Z7687 u64 64) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R Z5095 u14 14),Z1131,Z1131⟩,⟨Z2001,Z5858,Z2001,Z2001⟩,⟨Z2775,(R Z6614 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z314,(R (R (R Z4187 u14 14) u63 63) u127 127),Z314,Z314⟩,⟨Z1354,Z5245,Z1354,Z1354⟩,⟨Z2235,Z6086,Z2235,Z2235⟩,⟨(R Z2993 u124 124),Z6987,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4550 u63 63) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R Z5486 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),(R Z6311 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3328,(R Z7502 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4808 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1734 u36 36),(R (R Z5662 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2549 113),(R Z6478 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3579,(R Z7790 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1165,(R Z5139 u14 14),Z1165,Z1165⟩,⟨Z2133,(R Z5964 u68 68),Z2133,Z2133⟩,⟨(R Z2811 u63 63),Z6654,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R Z350 u103 103),Z4319,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1380,Z5283,Z1380,Z1380⟩,⟨(R u100 Z2273 100),(R Z6138 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u60 Z3054 60),Z7165,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z564,(R Z4631 u103 103),Z564,Z564⟩,⟨(R u29 Z1509 29),Z5526,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2450,Z6368,Z2450,Z2450⟩,⟨Z3385,(R Z7541 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z936,(R Z4838 u8 8),Z936,Z936⟩,⟨(R Z1817 u103 103),(R (R Z5724 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z6508,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3633,(R Z7826 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z218,Z3879,Z218,Z218⟩,⟨Z1216,(R (R Z5170 u14 14) u103 103),Z1216,Z1216⟩,⟨Z2162,(R Z5996 u68 68),Z2162,Z2162⟩,⟨Z2850,Z6684,Z2850,Z2850⟩⟩,⟨⟨Z455,(R (R Z4367 u63 63) u127 127),Z455,Z455⟩,⟨Z1411,(R (R Z5312 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R Z6186 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7341 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4708 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),Z6410,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R Z7641 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4874 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1920 u103 103),(R (R Z5752 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u100 Z2660 100),(R Z6539 u104 104),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R Z4881 u8 8) u103 103),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1937,Z5800,Z1937,Z1937⟩,⟨(R u100 (R u84 Z2670 84) 100),Z6548,(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩⟩,⟨⟨Z247,(R Z3999 u8 8),Z247,Z247⟩,⟨Z1254,(R (R (R Z5177 u14 14) u63 63) u127 127),Z1254,Z1254⟩,⟨Z2177,(R Z6006 u68 68),Z2177,Z2177⟩,⟨(R Z2861 u64 64),(R Z6698 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4408,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u60 Z1426 60),(R Z5435 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),(R Z6202 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3180 u64 64),(R (R Z7403 u80 80) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4732 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R Z6420 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R (R Z7665 u88 88) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z1107,(R Z5064 u14 14),Z1107,Z1107⟩,⟨(R Z1976 u104 104),(R (R (R Z5834 u63 63) u103 103) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2754,Z6588,Z2754,Z2754⟩⟩,⟨⟨Z289,(R Z4130 u14 14),Z289,Z289⟩,⟨Z1329,Z5224,Z1329,Z1329⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨(R u113 Z2934 113),(R (R Z6861 u68 68) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,Z4507,Z505,Z505⟩,⟨(R u29 Z1475 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),Z6258,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7477 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z776,(R Z4777 u8 8),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5636,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R Z6456 u88 88),Z2522,Z2522⟩,⟨Z3546,Z7720,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3794,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1143 u88 88),(R (R Z5107 u14 14) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2044,(R (R Z5868 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2782,(R Z6622 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z323 u8 8),Z4219,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1359,Z5259,Z1359,Z1359⟩,⟨Z2240,Z6096,Z2240,Z2240⟩,⟨Z2999,(R Z7067 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z543 76),Z4599,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1495 93),Z5495,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z6334 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3352,(R Z7507 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z906 u20 20),(R Z4817 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u100 Z1751 100),Z5694,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2554 113),(R Z6486 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3594,(R Z7801 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1191,(R Z5146 u14 14),Z1191,Z1191⟩,⟨Z2147,(R Z5978 u68 68),Z2147,Z2147⟩,⟨(R Z2835 u127 127),Z6664,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4336,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1395,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1395,Z1395⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6154,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u60 Z3062 60),(R Z7270 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z4655,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u93 Z1531 93),Z5535,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2459 u64 64),Z6374,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3422,Z7547,Z3422,Z3422⟩⟩,⟨⟨(R u84 Z967 84),(R (R (R Z4848 u8 8) u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R (R Z5731 u63 63) u103 103) u127 127),(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,⟨(R u113 Z2603 113),Z6518,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3644,Z7840,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,(R (R Z5806 u63 63) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2708 113),Z6556,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4016 u8 8),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u93 Z1281 93),(R Z5185 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2181,(R Z6016 u68 68),Z2181,Z2181⟩,⟨Z2871,(R Z6708 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z489 76),Z4427,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1442 76),Z5441,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2321 109),Z6218,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3195,(R (R Z7422 u64 64) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z722,(R (R Z4759 u8 8) u14 14),Z722,Z722⟩,⟨Z1620,Z5599,Z1620,Z1620⟩,⟨(R u113 Z2509 113),Z6428,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,(R (R Z7672 u64 64) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R Z5069 u14 14),Z1114,Z1114⟩,⟨Z1983,(R (R Z5842 u63 63) u127 127),Z1983,Z1983⟩,⟨Z2764,Z6596,Z2764,Z2764⟩⟩,⟨⟨Z294,(R Z4147 u14 14),Z294,Z294⟩,⟨Z1343,Z5230,Z1343,Z1343⟩,⟨Z2220,Z6066,Z2220,Z2220⟩,⟨(R u60 Z2962 60),(R Z6944 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z525,Z4519,Z525,Z525⟩,⟨(R u29 Z1483 29),Z5476,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),Z6274,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7485 u64 64) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),(R Z4799 u8 8),(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5646 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3564,(R Z7726 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z5119 u14 14) u103 103),Z1148,Z1148⟩,⟨(R u45 Z2089 45),(R Z5923 u104 104),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2786,Z6632,Z2786,Z2786⟩⟩,⟨⟨Z332,Z4227,Z332,Z332⟩,⟨Z1366,Z5264,Z1366,Z1366⟩,⟨(R u60 Z2245 60),Z6114,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3041,(R Z7106 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z547 76),Z4614,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1499 93),Z5501,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R Z6344 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3359,(R (R Z7511 u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4825 u8 8) u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1763,(R (R Z5707 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6494,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,(R Z7813 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3868,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R Z1195 u88 88),(R Z5159 u14 14),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2154,(R (R Z5983 u68 68) u88 88),Z2154,Z2154⟩,⟨(R (R Z2839 u103 103) u127 127),Z6674,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4343,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R (R Z5297 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u45 Z2299 45),Z6162,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3072 60),(R Z7305 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R Z4671 u63 63) u127 127),(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2482 u104 104),Z6390,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3463,Z7562,Z3463,Z3463⟩⟩,⟨⟨(R u84 Z972 84),(R Z4854 u8 8),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u104 104),(R (R Z5737 u63 63) u127 127),(R (R u100 (R Z1870 u68 68) 100) u104 104),(R (R u100 (R Z1870 u68 68) 100) u104 104)⟩,⟨(R u113 Z2613 113),Z6526,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3651,(R Z7845 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R Z4896 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,(R (R Z5813 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u113 Z2720 113),Z6564,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z277,(R Z4031 u8 8),Z277,Z277⟩,⟨(R u93 Z1293 93),Z5210,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2185,(R Z6022 u68 68),Z2185,Z2185⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6770 u68 68),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z497 76),Z4444,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1451 76),Z5447,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2325 109),Z6242,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3202,(R (R Z7443 u64 64) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z748,(R (R Z4764 u8 8) u14 14),Z748,Z748⟩,⟨(R Z1629 u64 64),Z5604,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2513 113),Z6440,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R (R Z7684 u64 64) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1120,(R Z5091 u14 14),Z1120,Z1120⟩,⟨Z1994,(R (R Z5849 u63 63) u127 127),Z1994,Z1994⟩,⟨Z2772,(R Z6608 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z298,(R Z4175 u14 14),Z298,Z298⟩,⟨Z1349,Z5238,Z1349,Z1349⟩,⟨Z2229,Z6078,Z2229,Z2229⟩,⟨Z2982,(R Z6971 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z531,Z4538,Z531,Z531⟩,⟨(R u93 Z1487 93),(R Z5481 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R Z6294 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3319,(R Z7489 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4804 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R Z5655 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z6472 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3574,Z7761,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,(R Z5131 u14 14),Z1155,Z1155⟩,⟨(R u109 Z2116 109),(R Z5954 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2806,Z6646,Z2806,Z2806⟩⟩,⟨⟨Z347,(R (R Z4252 u63 63) u127 127),Z347,Z347⟩,⟨Z1374,Z5278,Z1374,Z1374⟩,⟨Z2269,Z6130,Z2269,Z2269⟩,⟨(R Z3049 u124 124),Z7126,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z555,(R (R Z4620 u63 63) u127 127),Z555,Z555⟩,⟨(R u29 Z1504 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z6358,Z2435,Z2435⟩,⟨Z3373,(R Z7531 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z926,(R Z4831 u8 8),Z926,Z926⟩,⟨(R Z1789 u36 36),Z5720,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2578 49),(R Z6502 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3619,Z7821,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3876,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1203,(R (R Z5165 u14 14) u103 103),Z1203,Z1203⟩,⟨Z2159,(R Z5990 u68 68),Z2159,Z2159⟩,⟨Z2844,Z6681,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z434 65),Z4362,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R (R Z5306 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2303 45),Z6178,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7323,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4693,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5559 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6404 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3470,(R Z7626 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z988,(R (R Z4868 u8 8) u103 103),Z988,Z988⟩,⟨(R u45 Z1886 45),(R (R Z5746 u63 63) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2617 113),Z6535,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3675,(R Z7850 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1098,Z1098⟩,⟨(R Z1972 u104 104),(R Z5826 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2743,Z6578,Z2743,Z2743⟩⟩,⟨⟨Z285,(R (R (R Z4046 u8 8) u63 63) u127 127),Z285,Z285⟩,⟨Z1315,Z5216,Z1315,Z1315⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨(R u113 Z2921 113),(R (R Z6798 u68 68) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4467 u63 63) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1471 29),(R Z5456 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z6252,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3304,(R (R Z7464 u80 80) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z771 u80 80),(R Z4770 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),Z5623,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),(R Z6448 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,(R Z7707 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,(R Z5098 u14 14),Z1138,Z1138⟩,⟨Z2003,(R (R Z5859 u63 63) u127 127),Z2003,Z2003⟩,⟨Z2776,(R Z6616 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z315,(R (R (R Z4188 u14 14) u63 63) u127 127),Z315,Z315⟩,⟨Z1355,(R (R Z5246 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2236,Z6088,Z2236,Z2236⟩,⟨(R Z2994 u124 124),Z7017,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4551 u63 63) u127 127),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1491 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2381,(R Z6314 u80 80),Z2381,Z2381⟩,⟨Z3333,(R Z7503 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z883,(R Z4809 u8 8),Z883,Z883⟩,⟨(R Z1735 u36 36),(R (R Z5679 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2550 113),(R Z6480 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3585,Z7792,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z5140 u14 14) u103 103),Z1167,Z1167⟩,⟨Z2136,(R Z5966 u68 68),Z2136,Z2136⟩,⟨(R Z2812 u63 63),Z6656,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R Z351 u103 103),Z4323,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1383,(R (R Z5284 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u76 Z2275 76),Z6142,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u60 Z3055 60),Z7170,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4636 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1527 93),Z5528,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2453,(R Z6369 u104 104),Z2453,Z2453⟩,⟨Z3410,(R Z7542 u104 104),Z3410,Z3410⟩⟩,⟨⟨Z953,(R Z4840 u8 8),Z953,Z953⟩,⟨(R u100 Z1846 100),(R Z5725 u103 103),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2589 49),Z6510,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3635,Z7830,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R (R Z5171 u14 14) u63 63) u103 103) u127 127),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2164,(R (R Z5998 u68 68) u104 104),Z2164,Z2164⟩,⟨Z2852,Z6690,Z2852,Z2852⟩⟩,⟨⟨Z459,Z4378,Z459,Z459⟩,⟨Z1413,Z5419,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6190,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7342 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4714,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5566,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z6412,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3491,(R (R Z7642 u64 64) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4875 u8 8) u63 63) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1924,(R Z5790 u103 103),Z1924,Z1924⟩,⟨(R u84 Z2661 84),(R Z6540 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32651 ok32651)
